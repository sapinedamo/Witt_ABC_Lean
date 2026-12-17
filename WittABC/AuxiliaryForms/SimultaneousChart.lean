import WittABC.AuxiliaryForms.Affine
import WittABC.Powers.Multiplier
import WittABC.AuxiliaryForms.SimultaneousReplace
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Division

/-! Transport, Appendix A. Directional and power tests on a common
polynomial parameter space. The directional test only uses parameter 0. -/
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial
noncomputable section
variable {s p : ℕ} [Fact p.Prime] {K : Type} [Field K]

abbrev Parameters (s : ℕ) (K : Type) [Field K] := MvPolynomial (Fin s) K

def chart (Γ : MatW p s K) (g : W p s (Parameters s K)) : MatW p s (Parameters s K) :=
  Γ.map (W.map C) * Matrix.diagonal ![g,1]

theorem chartEval (Γ : MatW p s K) (g : W p s (Parameters s K))
    (f : WP (Fin 2) s K) :
    affine (chart Γ g) 0 f =
    (waeval ![W.map C g * wx 0, wx 1] (pull Γ f) : WP (Fin 2) s (Parameters s K)) := by
  have hd : ((Matrix.diagonal ![g,1]).map (W.map C)).mulVec wx =
      (![W.map C g * wx 0, wx 1] : Fin 2 → W p s (WP (Fin 2) s (Parameters s K))) := by
    funext i
    revert i
    rw [Fin.forall_fin_two]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal]
  rw [affine_eq, shift_zero, chart, ← pull_pull]
  change pull (Matrix.diagonal ![g,1])
    (pull (Γ.map (W.map (algebraMap K (Parameters s K)))) (map (algebraMap K _) f)) = _
  rw [← map_pull, pull, hd, waeval, aeval_map_algebraMap]
  rfl

variable [NeZero s]

theorem chartPrime (s : ℕ) [NeZero s] (K : Type) [Field K] :
    Prime (C (X (0 : Fin s) : Parameters s K) : WP (Fin 2) s (Parameters s K)) :=
  (MvPolynomial.prime_C_iff _).mpr X_prime

theorem chartDet (Γ : MatW p s K) (g : W p s (Parameters s K)) :
    detBase (chart Γ g) = C (detBase Γ) * W.base g := by
  rw [chart, detBase, Matrix.det_mul, map_mul]
  simp [Matrix.det_fin_two, detBase, Matrix.diagonal]

theorem chartOrder (Γ : MatW p s K) (hΓ : detBase Γ ≠ 0) (g : W p s (Parameters s K))
    (e : ℕ) (hg : W.base g = X 0 ^ e) :
    (C (X 0) : WP (Fin 2) s (Parameters s K)) ^ e ∣ C (detBase (chart Γ g)) ∧
    ¬ (C (X 0) : WP (Fin 2) s (Parameters s K)) ^ (e+1) ∣ C (detBase (chart Γ g)) := by
  let t : WP (Fin 2) s (Parameters s K) := C (X 0)
  have ht : Prime t := chartPrime s K
  have hu : IsUnit (C (C (detBase Γ)) : WP (Fin 2) s (Parameters s K)) :=
    ((isUnit_iff_ne_zero.mpr hΓ).map C).map C
  rw [chartDet, hg, map_mul, map_pow]
  refine ⟨dvd_mul_left _ _, fun h => ?_⟩
  have hn : ¬ t ∣ C (C (detBase Γ)) := fun hu' => ht.not_isUnit (isUnit_of_dvd_unit hu' hu)
  have hh := ht.pow_dvd_of_dvd_mul_left _ hn h
  exact (Nat.not_succ_le_self e) ((pow_dvd_pow_iff ht.ne_zero ht.not_isUnit).mp hh)

theorem chartLine (Γ : MatW p s K) (g : W p s (Parameters s K)) (a : K) :
    affine (chart Γ g) 0 (line s a) =
      C (C (W.base (Γ 0 0) - a * W.base (Γ 1 0))) * C (W.base g) * X (0,0)
      + C (C (W.base (Γ 0 1) - a * W.base (Γ 1 1))) * X (1,0) := by
  rw [chartEval, waeval_pull]
  simp only [line, baseX, baseY, map_sub, map_mul, waeval_X, waeval_C,
    ← W.base_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    map_add, W.base_map, base_wx, Matrix.cons_val_zero, Matrix.cons_val_one]
  have he (x : K) : algebraMap K (WP (Fin 2) s (Parameters s K)) x = C (C x) := rfl
  simp only [he]
  ring

theorem chartAdmissible (Γ : MatW p s K) (g : W p s (Parameters s K))
    (hg : X 0 ∣ W.base g) (a : K) :
    (¬ C (X 0) ∣ affine (chart Γ g) 0 (line s a)) ↔
    W.base (Γ 0 1) - a * W.base (Γ 1 1) ≠ 0 := by
  rw [chartLine]
  have hd : (C (X 0) : WP (Fin 2) s (Parameters s K)) ∣
      C (C (W.base (Γ 0 0) - a * W.base (Γ 1 0))) * C (W.base g) * X (0,0) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (_root_.map_dvd C hg) _) _
  rw [dvd_add_right hd]
  refine not_congr ⟨fun h => ?_, fun h => by rw [h, map_zero, map_zero, zero_mul]; exact dvd_zero _⟩
  have h₁ := _root_.map_dvd (MvPolynomial.eval (fun _ => (1 : Parameters s K))) h
  have h₂ := _root_.map_dvd MvPolynomial.constantCoeff h₁
  simpa using h₂

#print axioms chartEval
#print axioms chartPrime
#print axioms chartDet
#print axioms chartOrder
#print axioms chartLine
#print axioms chartAdmissible
end
end WittABC.Generic

/-! First-vector weight as the exact order along a Teichmüller scaling.
The coefficient identity includes all monomials and works at zero. -/
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial
noncomputable section
variable {p s : ℕ} [Fact p.Prime] {K : Type} [Field K]

def moving (p : ℕ) (i : Fin 2 × Fin s) : ℕ := if i.1 = 0 then p ^ i.2.val else 0

theorem moving_cast (p : ℕ) (m : Fin 2 × Fin s →₀ ℕ) :
    (Finsupp.weight (moving p) m : ℝ) = Finsupp.weight (xWt p) m := by
  simp [Finsupp.weight_apply, Finsupp.sum, moving, xWt, wt, nsmul_eq_mul]

variable [NeZero s]

def directionalScalar (p s : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K] :
    W p s (Parameters s K) := W.teich (X 0)

theorem directionalBase :
    W.base (directionalScalar p s K) = X 0 ^ 1 := by simp [directionalScalar]

theorem directionalSlot (i : Fin 2 × Fin s) :
    (![W.map C (directionalScalar p s K) * wx 0, wx 1] i.1 :
        W p s (WP (Fin 2) s (Parameters s K))).slot i.2 =
      C (X 0 ^ moving p i) * X i := by
  obtain ⟨i,j⟩ := i
  revert i
  rw [Fin.forall_fin_two]
  simp [directionalScalar, W.slot_teich_mul, moving]

set_option maxHeartbeats 750000 in
theorem directionalCoeff (Γ : MatW p s K) (f : WP (Fin 2) s K) (m : Fin 2 × Fin s →₀ ℕ) :
    (affine (chart Γ (directionalScalar p s K)) 0 f).coeff m =
      (X 0)^(Finsupp.weight (moving p) m) * C ((pull Γ f).coeff m) := by
  classical
  rw [chartEval]
  generalize pull Γ f = P
  unfold MvPolynomial.coeff
  induction P using MvPolynomial.induction_on generalizing m with
  | C a =>
    rw [waeval_C, show algebraMap K (WP (Fin 2) s (Parameters s K)) a = C (C a) by rfl,
      coeff_C, coeff_C]
    split
    · subst m
      simp
    · simp
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, mul_add]
  | mul_X f i hf =>
    rw [map_mul, waeval_X, directionalSlot, mul_left_comm _ (C _), coeff_C_mul,
      coeff_mul_X' m i, coeff_mul_X' m i]
    split
    · rename_i hi
      have hm : Finsupp.single i 1 ≤ m :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
      have he : Finsupp.weight (moving p) (m - Finsupp.single i 1) + moving p i =
          Finsupp.weight (moving p) m := by
        conv_rhs => rw [← tsub_add_cancel_of_le hm, map_add, Finsupp.weight_single, one_smul]
      rw [← he, pow_add, hf]
      ring
    · simp

theorem directionalCriterion (Γ : MatW p s K) (d : ℝ) (f : WP (Fin 2) s K) :
    Low (xWt p) d (pull Γ f) ↔
      (C (X 0))^⌈d⌉₊ ∣ affine (chart Γ (directionalScalar p s K)) 0 f := by
  rw [← map_pow, C_dvd_iff_dvd_coeff]
  constructor
  · intro h m
    have eq := directionalCoeff Γ f m
    unfold MvPolynomial.coeff at eq
    rw [eq]
    by_cases hm : m ∈ (pull Γ f).support
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.ceil_le.mpr
        (by rw [moving_cast]; exact h m hm))) _
    · rw [notMem_support_iff.mp hm, map_zero, mul_zero]
      exact dvd_zero _
  · intro h m hm
    have hh := h m
    have eq := directionalCoeff Γ f m
    unfold MvPolynomial.coeff at eq
    rw [eq, mul_comm] at hh
    have ht : Prime (X (0 : Fin s) : Parameters s K) := X_prime
    have hn : ¬ X 0 ∣ (C ((pull Γ f).coeff m) : Parameters s K) :=
      fun hu => ht.not_isUnit (isUnit_of_dvd_unit hu
        ((isUnit_iff_ne_zero.mpr (mem_support_iff.mp hm)).map C))
    rw [← moving_cast, ← Nat.ceil_le]
    exact (pow_dvd_pow_iff ht.ne_zero ht.not_isUnit).mp (ht.pow_dvd_of_dvd_mul_left _ hn hh)

#print axioms moving_cast
#print axioms directionalBase
#print axioms directionalSlot
#print axioms directionalCoeff
#print axioms directionalCriterion
end
end WittABC.Generic

/-! Transport, Appendix A. Keep the independent multiplier for arbitrary
powers. Its equivalence with a pure power is invoked only at tame exponents. -/
namespace WittABC.Generic
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial
open WittABC.Powers
noncomputable section
variable {p s : ℕ} [Fact p.Prime] {K : Type} [Field K]

def freeScalar (p s : ℕ) [Fact p.Prime] (K : Type) [Field K] :
    W p s (Parameters s K) := W.mk X

def gather (p s : ℕ) [Fact p.Prime] (K : Type) [Field K] :
    WP (Fin 3) s K →ₐ[K] WP (Fin 2) s (Parameters s K) :=
  waeval ![W.map C (freeScalar p s K), wx 0, wx 1]

def spread (s : ℕ) (K : Type) [Field K] :
    WP (Fin 2) s (Parameters s K) →ₐ[K] WP (Fin 3) s K where
  toRingHom := eval₂Hom (aeval (fun j : Fin s => X (0,j)) :
      Parameters s K →ₐ[K] WP (Fin 3) s K).toRingHom (fun i => X (i.1.succ, i.2))
  commutes' r := by
    change eval₂Hom _ _ (C (C r)) = C r
    rw [eval₂Hom_C]
    exact aeval_C _ _

theorem spread_C (j : Fin s) :
    spread s K (C (X j)) = X (0,j) := by
  change eval₂Hom _ _ (C (X j)) = _
  rw [eval₂Hom_C]
  exact aeval_X _ _

theorem spread_X (i : Fin 2) (j : Fin s) :
    spread s K (X (i,j)) = X (i.succ,j) := by
  change eval₂Hom _ _ (X (i,j)) = _
  rw [eval₂Hom_X']

theorem spread_G :
    W.map (spread s K) (W.map C (freeScalar p s K)) = wx (0 : Fin 3) := by
  apply W.ext
  intro j
  exact spread_C (K := K) j

theorem spread_V (i : Fin 2) :
    W.map (p := p) (spread s K) (wx i) = wx i.succ := by
  apply W.ext
  intro j
  exact spread_X (K := K) i j

theorem gatherChart (Γ : MatW p s K) (n : ℕ) (f : WP (Fin 2) s K) :
    gather p s K (multiplied p n (pull Γ f)) =
    affine (chart Γ (freeScalar p s K ^ n)) 0 f := by
  rw [chartEval, multiplied, Vanishing.Stability.algHom_binary, map_mul, map_pow, map_pow]
  unfold gather
  rw [map_waeval_wx, map_waeval_wx, map_waeval_wx]
  rfl

theorem spreadChart (Γ : MatW p s K) (n : ℕ) (f : WP (Fin 2) s K) :
    spread s K (affine (chart Γ (freeScalar p s K ^ n)) 0 f) =
    multiplied p n (pull Γ f) := by
  rw [chartEval, map_pow, Vanishing.Stability.algHom_binary, map_mul, map_pow,
    spread_G, spread_V, spread_V]
  rfl

variable [NeZero s]

theorem freeBase (n : ℕ) : W.base (freeScalar p s K ^ n) = X 0 ^ n := by
  rw [map_pow]
  rfl

theorem gBaseCriterion (d : ℝ) (P : WP (Fin 3) s K) :
    Low gBase d P ↔ (X (0,0) : WP (Fin 3) s K)^⌈d⌉₊ ∣ P := by
  have eq (m : Fin 3 × Fin s →₀ ℕ) :
      Finsupp.weight gBase m = (m (0,0) : ℝ) := by
    rw [Finsupp.weight_eq_sum]
    simp [gBase, nsmul_eq_mul]
  constructor
  · intro h
    have h' : ∀ m ∈ P.support, ∀ _ : Unit, ⌈d⌉₊ ≤ m (0,0) := by
      intro m hm _
      exact Nat.ceil_le.mpr ((eq m) ▸ h m hm)
    have hq := prod_mul_divAxes (v := fun _ : Unit => ((0,0) : Fin 3 × Fin s))
      (b := fun _ => ⌈d⌉₊) (fun _ _ _ => Subsingleton.elim _ _) h'
    refine ⟨divAxes P (fun _ : Unit => ((0,0) : Fin 3 × Fin s)) (fun _ => ⌈d⌉₊), ?_⟩
    simpa using hq.symm
  · rintro ⟨q, hq⟩
    rw [hq]
    have h1 : Low (gBase (s := s)) 1 (X (0,0) : WP (Fin 3) s K) :=
      Low.X (by simp [gBase])
    have h0 : Low gBase 0 q := by
      intro m _
      rw [eq]
      exact Nat.cast_nonneg _
    apply Low.mono ((h1.pow ⌈d⌉₊).mul h0)
    simpa using Nat.le_ceil d

theorem multiplierCriterion (Γ : MatW p s K) (n : ℕ) (d : ℝ) (f : WP (Fin 2) s K) :
    Low gBase d (multiplied p n (pull Γ f)) ↔
    C (X 0)^⌈d⌉₊ ∣ affine (chart Γ (freeScalar p s K ^ n)) 0 f := by
  rw [gBaseCriterion]
  constructor
  · intro h
    have hh := _root_.map_dvd (gather p s K) h
    rw [gatherChart, map_pow] at hh
    have hx : gather p s K (X (0,0)) = C (X 0) := by rw [gather, waeval_X]; rfl
    rwa [hx] at hh
  · intro h
    have hh := _root_.map_dvd (spread s K) h
    rwa [spreadChart, map_pow, spread_C] at hh

theorem tameChart [CharP K p] (Γ : MatW p s K) {n : ℕ} (hn : ¬ p ∣ n)
    (d : ℝ) (f : WP (Fin 2) s K) :
    Low xBase d (powX p n (pull Γ f)) ↔
    C (X 0)^⌈d⌉₊ ∣ affine (chart Γ (freeScalar p s K ^ n)) 0 f :=
  (tame hn d _).symm.trans (multiplierCriterion Γ n d f)

#print axioms spread_C
#print axioms spread_X
#print axioms spread_G
#print axioms spread_V
#print axioms gatherChart
#print axioms spreadChart
#print axioms freeBase
#print axioms gBaseCriterion
#print axioms multiplierCriterion
#print axioms tameChart
end
end WittABC.Generic
