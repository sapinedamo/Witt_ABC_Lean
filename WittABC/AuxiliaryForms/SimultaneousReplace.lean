import WittABC.AuxiliaryForms.Simultaneous
import OAI.NumberTheory.ABC.Effective.Line.GenericSpan
import Mathlib.Algebra.Prime.Lemmas

/-!
Transport, Appendix A, thm:span-affine, Step 3.
Multiplication by a nonzero homogeneous factor translates the grading
exactly, even if the cofactor is inhomogeneous. This suffices to replace
x - a y by y in a form constrained by weight, energy and test orders.
-/
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Effective.Line MvPolynomial
noncomputable section
variable {K σ : Type*} [Field K] {w : σ → ℝ} {d : ℝ}

/-- Extracting a prescribed set of weights from a product with a homogeneous
factor can be performed on the other factor after translating the weights. -/
theorem keepHomogMul {f : MvPolynomial σ K} (hf : Homog w d f) (P : ℝ → Prop)
    (g : MvPolynomial σ K) :
    keep (fun m => P (Finsupp.weight w m)) (f*g) =
      f * keep (fun m => P (d + Finsupp.weight w m)) g := by
  classical
  let R (m : σ →₀ ℕ) := P (Finsupp.weight w m)
  let S (m : σ →₀ ℕ) := P (d + Finsupp.weight w m)
  have hgood : OnSupp R (f * keep S g) := by
    refine OnSupp.mul hf (onSupp_keep S g) fun m n hm hn => ?_
    unfold R
    rw [map_add, hm]
    exact hn
  have hbad : OnSupp (fun m => ¬R m) (f * (g - keep S g)) := by
    refine OnSupp.mul hf (onSupp_sub_keep S g) fun m n hm hn => ?_
    unfold R
    rw [map_add, hm]
    exact hn
  have h₁ : keep R (f * keep S g) = f * keep S g := by
    ext m
    rw [coeff_keep]
    split
    · rfl
    · exact (hgood.coeff_eq_zero ‹¬ R m›).symm
  have h₂ : keep R (f * (g - keep S g)) = 0 := by
    ext m
    rw [coeff_keep]
    split
    · exact hbad.coeff_eq_zero (not_not.mpr ‹R m›)
    · rfl
  rw [mul_sub, map_sub, h₁, sub_eq_zero] at h₂
  exact h₂

theorem cancelSupport {f g : MvPolynomial σ K} (hf : Homog w d f) (hn : f ≠ 0)
    (P : ℝ → Prop) (h : OnSupp (fun m => P (Finsupp.weight w m)) (f*g)) :
    OnSupp (fun m => P (d + Finsupp.weight w m)) g := by
  classical
  have hkeep : keep (fun m => P (Finsupp.weight w m)) (f*g) = f*g := by
    ext m
    rw [coeff_keep]
    split
    · rfl
    · exact (h.coeff_eq_zero ‹¬ P (Finsupp.weight w m)›).symm
  rw [keepHomogMul hf P] at hkeep
  have he := mul_left_cancel₀ hn hkeep
  exact he ▸ onSupp_keep (fun m => P (d + Finsupp.weight w m)) g

variable {s : ℕ} [NeZero s]

/-- First and second base slots of two length-s Witt variables. -/
def baseX (s : ℕ) [NeZero s] (K : Type*) [Field K] : WP (Fin 2) s K := X (0, 0)
def baseY (s : ℕ) [NeZero s] (K : Type*) [Field K] : WP (Fin 2) s K := X (1, 0)
def line (s : ℕ) [NeZero s] (a : K) : WP (Fin 2) s K := baseX s K - C a * baseY s K

theorem baseX_mem : baseX s K ∈ Span.base (Fin 2) s K :=
  ⟨X 0, rename_X (R := K) (fun i : Fin 2 => (i, (0 : Fin s))) 0⟩

theorem baseY_mem : baseY s K ∈ Span.base (Fin 2) s K :=
  ⟨X 1, rename_X (R := K) (fun i : Fin 2 => (i, (0 : Fin s))) 1⟩

theorem baseC_mem (a : K) : (C a : WP (Fin 2) s K) ∈ Span.base (Fin 2) s K :=
  ⟨C a, rename_C (fun i : Fin 2 => (i, (0 : Fin s))) a⟩

theorem line_mem (a : K) : line s a ∈ Span.base (Fin 2) s K :=
  (Span.base (Fin 2) s K).sub_mem baseX_mem
    ((Span.base (Fin 2) s K).mul_mem (baseC_mem a) baseY_mem)

/-- Replacing a nonzero multiple of the linear form decreases its degree in x. -/
theorem lineDegree (a : K) (g : WP (Fin 2) s K) (hg : g ≠ 0) :
    (baseY s K * g).degreeOf (0, 0) < (line s a * g).degreeOf (0, 0) := by
  have hi : ((0, 0) : Fin 2 × Fin s) ≠ (1, 0) := fun e =>
    zero_ne_one (congrArg Prod.fst e)
  have hy : (baseY s K * g).degreeOf (0, 0) = g.degreeOf (0, 0) := by
    rw [baseY, mul_comm, degreeOf_mul_X_of_ne g hi]
  have hx : (baseX s K * g).degreeOf (0, 0) = g.degreeOf (0, 0) + 1 := by
    rw [baseX, mul_comm, (degreeOf_mul_X_eq_degreeOf_add_one_iff _ g).mpr hg]
  have hc := degreeOf_C_mul_le (baseY s K * g) (0, 0) a
  have hlt : (-(C a * (baseY s K * g))).degreeOf (0, 0) <
      (baseX s K * g).degreeOf (0, 0) := by
    rw [degreeOf_neg, hx, ← hy]
    exact Nat.lt_succ_of_le hc
  rw [line, sub_mul, mul_assoc, sub_eq_add_neg, degreeOf_add_eq_of_degreeOf_lt hlt, hx, hy]
  exact Nat.lt_succ_self _

theorem line_ne (a : K) : line s a ≠ 0 := by
  intro hz
  have h := lineDegree a (1 : WP (Fin 2) s K) one_ne_zero
  rw [hz, zero_mul, degreeOf_zero] at h
  exact Nat.not_lt_zero _ h

theorem lineHomog {w : Fin 2 × Fin s → ℝ} (hx : w (0, 0) = d)
    (hy : w (1, 0) = d) (a : K) : Homog w d (line s a) :=
  (Homog.X hx).sub ((Homog.X hy).C_mul a)

variable {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]

/-- The space V in the amplified stage has a single weight and a bound
on energy. Test orders use exact powers of the individual divisors. -/
def amplified (p : ℕ) (D E : ℝ) (ψ : ∀ i, WP (Fin 2) s K →ₐ[K] A i)
    (τ : ∀ i, A i) (n : ι → ℕ) : Submodule K (WP (Fin 2) s K) :=
  constrained (fun m => Finsupp.weight (wt p) m = D ∧
    Finsupp.weight (energy p) m ≤ E) ψ (fun i => τ i ^ n i)

omit [NeZero s] in
theorem amplified_mem (p : ℕ) (D E : ℝ) (ψ : ∀ i, WP (Fin 2) s K →ₐ[K] A i)
    (τ : ∀ i, A i) (n : ι → ℕ) (f : WP (Fin 2) s K) :
    f ∈ amplified p D E ψ τ n ↔
      Homog (wt p) D f ∧ Deg (energy p) E f ∧ ∀ i, τ i ^ n i ∣ ψ i f := by
  constructor
  · intro h
    exact ⟨fun m hm => (h.1 m hm).1, fun m hm => (h.1 m hm).2, h.2⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨fun m hm => ⟨h₁ m hm, h₂ m hm⟩, h₃⟩

/-- Admissibility consists of nondivisibility of the substituted line at
every prime test. The test spaces need not respect the weight grading. -/
theorem replaceLine [∀ i, IsDomain (A i)] (p : ℕ) (D E : ℝ)
    (ψ : ∀ i, WP (Fin 2) s K →ₐ[K] A i) (τ : ∀ i, A i) (n : ι → ℕ)
    (prime : ∀ i, Prime (τ i)) (a : K) (adm : ∀ i, ¬ τ i ∣ ψ i (line s a))
    (g : WP (Fin 2) s K) (h : line s a * g ∈ amplified p D E ψ τ n) :
    baseY s K * g ∈ amplified p D E ψ τ n := by
  rw [amplified_mem] at h ⊢
  have hw : Homog (wt p) 1 (line s a) := lineHomog (by simp [wt]) (by simp [wt]) a
  have he : Homog (energy p) 0 (line s a) :=
    lineHomog (by simp [energy]) (by simp [energy]) a
  have hy : Homog (wt p) 1 (baseY s K) := Homog.X (by simp [wt])
  have hz : Homog (energy p) 0 (baseY s K) := Homog.X (by simp [energy])
  refine ⟨?_, ?_, ?_⟩
  · have h' := cancelSupport hw (line_ne a) (fun x => x = D) h.1
    exact OnSupp.mul hy h' fun m k hm hk => by rw [map_add, hm]; exact hk
  · have h' := cancelSupport he (line_ne a) (fun x => x ≤ E) h.2.1
    exact OnSupp.mul hz h' fun m k hm hk => by rw [map_add, hm]; exact hk
  · intro i
    have hi := h.2.2 i
    rw [map_mul] at hi ⊢
    exact dvd_mul_of_dvd_right ((prime i).pow_dvd_of_dvd_mul_left _ (adm i) hi) _

#print axioms keepHomogMul
#print axioms cancelSupport
#print axioms baseX_mem
#print axioms baseY_mem
#print axioms baseC_mem
#print axioms line_mem
#print axioms lineDegree
#print axioms line_ne
#print axioms lineHomog
#print axioms amplified_mem
#print axioms replaceLine
end
end WittABC.Generic
