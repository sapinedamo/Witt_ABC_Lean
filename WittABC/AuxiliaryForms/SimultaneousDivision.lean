import WittABC.AuxiliaryForms.SimultaneousExpansion

/-!
Transport, thm:span-affine, Step 3. Reduction modulo x - a y is
implemented by substitution x ↦ a y. For a nonzero component of a
base polynomial we obtain a quotient inside the base algebra itself.
-/
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Effective.Line MvPolynomial
noncomputable section
variable {K : Type*} [Field K] {s p : ℕ} [NeZero s]

def reduceLine (s : ℕ) [NeZero s] (a : K) :
    WP (Fin 2) s K →ₐ[K] WP (Fin 2) s K :=
  aeval (fun i => if i = (0, 0) then C a * baseY s K else X i)

theorem reduceLine_Y (a : K) : reduceLine s a (baseY s K) = baseY s K := by
  simp [reduceLine, baseY]

theorem reduceLine_line (a : K) : reduceLine s a (line s a) = 0 := by
  rw [line, map_sub, map_mul, reduceLine_Y]
  simp [reduceLine, baseX]

theorem lineDifference (a : K) (h : WP (Fin 2) s K) :
    line s a ∣ h - reduceLine s a h := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [reduceLine]
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f i hf =>
    have hi : line s a ∣ X i - reduceLine s a (X i) := by
      rw [reduceLine, aeval_X]
      split
      · subst i
        exact dvd_refl _
      · rw [sub_self]
        exact dvd_zero _
    rw [map_mul]
    have h := dvd_add (dvd_mul_of_dvd_right hf (X i))
      (dvd_mul_of_dvd_right hi (reduceLine s a f))
    convert h using 1
    ring

theorem lineDivides (a : K) (h : WP (Fin 2) s K) :
    line s a ∣ h ↔ reduceLine s a h = 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [map_mul, reduceLine_line, zero_mul]
  · intro e
    simpa only [e, sub_zero] using lineDifference a h

theorem lineCancelY (a : K) (j : ℕ) (v : WP (Fin 2) s K)
    (h : line s a ∣ baseY s K ^ j * v) : line s a ∣ v := by
  rw [lineDivides, map_mul, map_pow, reduceLine_Y] at h
  exact (lineDivides a v).mpr ((mul_eq_zero.mp h).resolve_left
    (pow_ne_zero _ (X_ne_zero (1, (0 : Fin s)))))

/-- The K-space of constant polynomials. Its base span is precisely B. -/
def constants (s : ℕ) (K : Type*) [Field K] : Submodule K (WP (Fin 2) s K) :=
  LinearMap.range (Algebra.linearMap K (WP (Fin 2) s K))

theorem constantsOverBase (h : WP (Fin 2) s K) :
    h ∈ overBase (constants s K) ↔ h ∈ Span.base (Fin 2) s K := by
  constructor
  · intro hh
    unfold overBase at hh
    induction hh using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨c, hc⟩ := hv
      rw [← hc]
      exact baseC_mem c
    | zero => exact (Span.base (Fin 2) s K).zero_mem
    | add _ _ _ _ hx hy => exact (Span.base (Fin 2) s K).add_mem hx hy
    | smul b _ _ hx => exact (Span.base (Fin 2) s K).mul_mem b.property hx
  · intro hh
    have h1 : (1 : WP (Fin 2) s K) ∈ constants s K := ⟨1, C_1⟩
    simpa only [mul_one] using overBaseMul hh (overBaseMem h1)

/-- A nonzero weight component of a binary base form vanishing at the
prescribed point is divisible by L inside B, including the quotient. -/
theorem baseDivision (a : K) (ρ : WP (Fin 2) s K →ₐ[K] K)
    (hy : ρ (baseY s K) ≠ 0) (hl : ρ (line s a) = 0)
    {d : ℝ} {h : WP (Fin 2) s K} (hb : h ∈ Span.base (Fin 2) s K)
    (hn : part p d h ≠ 0) (he : ρ (part p d h) = 0) :
    ∃ q ∈ Span.base (Fin 2) s K, part p d h = line s a * q := by
  have hV : ∀ v ∈ constants s K, Homog (wt p) 0 v := by
    rintro v ⟨c, rfl⟩
    exact Homog.C rfl
  obtain ⟨j, _, v, hv, q, hq, hpart⟩ :=
    resolveSpan p a 0 hV ((constantsOverBase h).mpr hb) d hn
  obtain ⟨c, hc⟩ := hv
  change C c = v at hc
  rw [← hc] at hpart
  rw [hpart, map_add, map_mul, map_pow, map_mul, hl, zero_mul, add_zero] at he
  have hρ : ρ (C c) = c := ρ.commutes c
  rw [hρ] at he
  have hc₀ := (mul_eq_zero.mp he).resolve_left (pow_ne_zero j hy)
  rw [hc₀, map_zero, mul_zero, zero_add] at hpart
  exact ⟨q, (constantsOverBase q).mp hq, hpart⟩

variable {V : Submodule K (WP (Fin 2) s K)}

/-- The quotient multiplied by y remains in the span. Only V itself
needs the replacement property. -/
theorem divideInSpan (a : K)
    (replace : ∀ g, line s a * g ∈ V → baseY s K * g ∈ V)
    {v u q : WP (Fin 2) s K} (hv : v ∈ V) (hu : u ∈ overBase V) (j : ℕ)
    (he : line s a * q = baseY s K ^ j * v + line s a * u) :
    baseY s K * q ∈ overBase V := by
  have hd : line s a ∣ baseY s K ^ j * v := by
    refine ⟨q-u, ?_⟩
    rw [mul_sub, he, add_sub_cancel_right]
  obtain ⟨g, hg⟩ := lineCancelY a j v hd
  rw [hg] at he hv
  have hq : q = baseY s K ^ j * g + u := by
    apply mul_left_cancel₀ (line_ne (s := s) a)
    rw [he]
    ring
  rw [hq, mul_add, mul_left_comm (baseY s K) (baseY s K ^ j)]
  exact (overBase V).add_mem (overBaseY (replace g hv) j) (overBaseMul baseY_mem hu)

/-- Transport A.3, Step 3. The nonzero base-span witness may be
inhomogeneous. Project at any nonzero monomial of a witness with minimal
degree in x. -/
theorem evaluateOne (p : ℕ) (a : K) (D : ℝ) (ρ : WP (Fin 2) s K →ₐ[K] K)
    (hy : ρ (baseY s K) ≠ 0) (hl : ρ (line s a) = 0)
    (hV : ∀ v ∈ V, Homog (wt p) D v)
    (replace : ∀ g, line s a * g ∈ V → baseY s K * g ∈ V)
    (inter : ∃ h : WP (Fin 2) s K, h ≠ 0 ∧ h ∈ Span.base (Fin 2) s K ∧
      h ∈ overBase V) : ∃ v ∈ V, ρ v ≠ 0 := by
  classical
  let R (k : ℕ) := ∃ h : WP (Fin 2) s K, h ≠ 0 ∧ h ∈ Span.base (Fin 2) s K ∧
    h ∈ overBase V ∧ h.degreeOf (0, 0) = k
  have hR : ∃ k, R k := by
    obtain ⟨h, hn, hb, hv⟩ := inter
    exact ⟨_, h, hn, hb, hv, rfl⟩
  obtain ⟨h, hn, hb, hv, hk⟩ := Nat.find_spec hR
  obtain ⟨m, hm⟩ := support_nonempty.mpr hn
  let d := Finsupp.weight (wt p) m
  have hd : part p d h ≠ 0 := support_nonempty.mp ⟨m, mem_support_keep.mpr ⟨hm, rfl⟩⟩
  obtain ⟨j, _, v, hv', u, hu, hpart⟩ := resolveSpan p a D hV hv d hd
  refine ⟨v, hv', ?_⟩
  intro hz
  have he : ρ (part p d h) = 0 := by
    rw [hpart, map_add, map_mul, map_mul, hz, hl, mul_zero, zero_mul, add_zero]
  obtain ⟨q, hq, heq⟩ := baseDivision a ρ hy hl hb hd he
  have hq₀ : q ≠ 0 := fun h0 => hd (by rw [heq, h0, mul_zero])
  have hmin : Nat.find hR ≤ (baseY s K * q).degreeOf (0, 0) :=
    Nat.find_min' hR ⟨_, mul_ne_zero (X_ne_zero (1, (0 : Fin s))) hq₀,
      (Span.base (Fin 2) s K).mul_mem baseY_mem hq,
      divideInSpan a replace hv' hu j (heq.symm.trans hpart), rfl⟩
  have hle : (part p d h).degreeOf (0, 0) ≤ h.degreeOf (0, 0) :=
    degreeOf_le_iff.mpr fun _ h₁ => le_degreeOf_of_mem_support _ (mem_support_keep.mp h₁).1
  rw [heq, hk] at hle
  exact (not_lt_of_ge (hle.trans hmin)) (lineDegree a q hq₀)

#print axioms reduceLine_Y
#print axioms reduceLine_line
#print axioms lineDifference
#print axioms lineDivides
#print axioms lineCancelY
#print axioms constantsOverBase
#print axioms baseDivision
#print axioms divideInSpan
#print axioms evaluateOne
end
end WittABC.Generic
