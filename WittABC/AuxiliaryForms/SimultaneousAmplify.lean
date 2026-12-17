import WittABC.AuxiliaryForms.SimultaneousPack

/-!
Transport, thm:span-affine, Step 2. Common weight, energy ceiling
and simultaneous orders from the actual nonempty-product span.
-/
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Effective.Line MvPolynomial
noncomputable section
variable {K ι : Type*} [Field K] {s p : ℕ}
variable {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]

theorem wordData {G : Set (WP (Fin 2) s K)} {w : ℕ} {e : ℝ}
    {ψ : ∀ i, WP (Fin 2) s K →ₐ[K] R i} {τ : ∀ i, R i} {c : ι → ℕ}
    (gen : ∀ g ∈ G, Homog (wt p) w g ∧ Deg (energy p) e g ∧ ∀ i, τ i ^ c i ∣ ψ i g)
    (l : List (WP (Fin 2) s K)) (hl : ∀ g ∈ l, g ∈ G) :
    Homog (wt p) ((l.length*w : ℕ) : ℝ) l.prod ∧
      Deg (energy p) (l.length * e) l.prod ∧ ∀ i, τ i ^ (l.length*c i) ∣ ψ i l.prod := by
  induction l with
  | nil =>
    simp only [List.length_nil, zero_mul, Nat.cast_zero, List.prod_nil, pow_zero]
    exact ⟨Homog.one rfl, Deg.one le_rfl, fun i => one_dvd _⟩
  | cons g l ih =>
    obtain ⟨hw, he, ht⟩ := gen g (hl g List.mem_cons_self)
    obtain ⟨hw', he', ht'⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.length_cons, List.prod_cons, Nat.succ_mul, Nat.cast_add, Nat.cast_succ,
      add_mul, one_mul, add_comm _ (w : ℝ), add_comm _ e]
    refine ⟨hw.mul hw', he.mul he', fun i => ?_⟩
    rw [Nat.succ_mul, Nat.add_comm, pow_add, map_mul]
    exact mul_dvd_mul (ht i) (ht' i)

variable [NeZero s]

theorem liftWord {ψ : ∀ i, WP (Fin 2) s K →ₐ[K] R i} {τ : ∀ i, R i} {c : ι → ℕ}
    {f : WP (Fin 2) s K} {w N l m : ℕ} {e E : ℝ}
    (hw : Homog (wt p) w f) (he : Deg (energy p) e f) (ht : ∀ i, τ i ^ (l*c i) ∣ ψ i f)
    (hn : w ≤ N) (hen : e ≤ E) (hm : m ≤ l) :
    baseY s K ^ N * f ∈ overBase (amplified p N E ψ τ (fun i => m*c i)) := by
  have hy : Homog (wt p) 1 (baseY s K) := Homog.X (by simp [wt])
  have hy' : Homog (energy p) 0 (baseY s K) := Homog.X (by simp [energy])
  have h : baseY s K ^ (N-w) * f ∈ amplified p N E ψ τ (fun i => m*c i) := by
    rw [amplified_mem]
    refine ⟨?_, ?_, fun i => ?_⟩
    · have hh := (hy.pow (N-w)).mul hw
      rwa [mul_one, ← Nat.cast_add, Nat.sub_add_cancel hn] at hh
    · have hh := (hy'.pow (N-w)).deg.mul (he.mono hen)
      rwa [mul_zero, zero_add] at hh
    · rw [map_mul]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.mul_le_mul_right _ hm)).trans (ht i)) _
  have h' := overBaseY h w
  rwa [← mul_assoc, ← pow_add, Nat.add_sub_of_le hn] at h'

/-- The representation, hence its finite window and the scale ν, may
depend on the field and the form. No such dependence enters the prime
threshold used by prescribedSpan. -/
theorem amplify (hp : 1 < p) (G : Set (WP (Fin 2) s K)) (A w D : ℕ) (e E : ℝ)
    (ha : 0 < A) (hd : w < A * D) (he : e < A * E)
    (ψ : ∀ i, WP (Fin 2) s K →ₐ[K] R i) (τ : ∀ i, R i) (c : ι → ℕ)
    (gen : ∀ g ∈ G, Homog (wt p) w g ∧ Deg (energy p) e g ∧ ∀ i, τ i ^ c i ∣ ψ i g)
    (inter : ∃ h : WP (Fin 2) s K, h ≠ 0 ∧ h ∈ Span.base (Fin 2) s K ∧
      h ∈ Submodule.span (Span.base (Fin 2) s K) (nonemptyProducts G)) :
    ∃ ν m : ℕ, p^ν ≤ m*A ∧ ∃ h : WP (Fin 2) s K, h ≠ 0 ∧ h ∈ Span.base (Fin 2) s K ∧
      h ∈ overBase (amplified p ((p:ℝ)^ν*D) ((p:ℝ)^ν*E) ψ τ (fun i => m*c i)) := by
  obtain ⟨h, hn, hb, hh⟩ := inter
  have he₀ : 0 ≤ e := by
    obtain ⟨g, hg, hg₀⟩ := existsGenerator hn hh
    obtain ⟨k, hk⟩ := support_nonempty.mpr hg₀
    have hlow : Low (energy p) 0 g := Low.any (by intro i; unfold energy wt; positivity)
    exact (hlow k hk).trans ((gen g hg).2.1 k hk)
  obtain ⟨q, hq, hs⟩ := finiteWindow hh
  obtain ⟨ν, m, hm, hw, hen⟩ := chooseScale hp ha (Nat.cast_nonneg (α := ℝ) w) he₀
    (by exact_mod_cast hd : (w : ℝ) < (A : ℝ) * D) he q
  let N := p^ν * D
  have hy : baseY s K ≠ 0 := X_ne_zero _
  refine ⟨ν, m, hm, baseY s K ^ N * h ^ m,
    mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hn),
    (Span.base (Fin 2) s K).mul_mem ((Span.base (Fin 2) s K).pow_mem baseY_mem N)
      ((Span.base (Fin 2) s K).pow_mem hb m), ?_⟩
  have hN : (p : ℝ)^ν*D = (N : ℝ) := by simp [N]
  rw [mul_comm (baseY s K ^ N), hN]
  refine mulWords (packWindow hq hb hs m) fun l hl hlo hhi => ?_
  rw [mul_comm l.prod]
  obtain ⟨hw', he', ht'⟩ := wordData gen l hl
  have hw₀ : (m+q-1)*w ≤ N := by unfold N; exact_mod_cast hw
  exact liftWord hw' he' ht' ((Nat.mul_le_mul_right w hhi).trans hw₀)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hhi) he₀).trans hen) hlo

#print axioms wordData
#print axioms liftWord
#print axioms amplify
end
end WittABC.Generic
