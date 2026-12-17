import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
S. Pineda Montoya, Height (Zenodo 3.0.0), lines 1414–1495 and 2343–2398.
A single pair in the leading square map. After removing its common monomial,
the parameter T runs through powers 0 to M. The reflected substitution sends
T to 1/4 + T/2. Both support restrictions are diagonal in one basis.
-/

noncomputable section
namespace WittABC.Project11.TwoPoint
open Polynomial Finset Module

variable {K : Type} [Field K]

/-- Exact order at zero, recorded by a coefficient which survives truncation. -/
def Order (P : K[X]) (n : ℕ) : Prop := X^n ∣ P ∧ P.coeff n ≠ 0

private theorem order_mul {P : K[X]} (n : ℕ) (hP : P.eval 0 ≠ 0) :
    Order (X^n * P) n := by
  refine ⟨dvd_mul_right _ _, ?_⟩
  simpa [coeff_X_pow_mul', coeff_zero_eq_eval_zero] using hP

private theorem triangular {ι : Type} [Fintype ι] {P : ι → K[X]} {d : ι → ℕ}
    (hd : Function.Injective d) (hp : ∀ i, Order (P i) (d i)) (c : ι → K) (n : ℕ) :
    X^n ∣ ∑ i, c i • P i ↔ ∀ i, d i < n → c i = 0 := by
  classical
  rw [X_pow_dvd_iff]
  constructor
  · intro h
    have hzero (k : ℕ) (hk : k < n) : ∀ i, d i = k → c i = 0 := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro i hi
        have hv := h k hk
        rw [finsetSum_coeff, sum_eq_single i, coeff_smul, smul_eq_mul, ← hi] at hv
        · exact (mul_eq_zero.mp hv).resolve_right (hp i).2
        · intro j _ hji
          rcases lt_or_gt_of_ne (show d j ≠ k by rw [← hi]; exact hd.ne hji) with hlt|hgt
          · rw [ih (d j) hlt (hlt.trans hk) j rfl, zero_smul, coeff_zero]
          · rw [coeff_smul, (X_pow_dvd_iff.mp (hp j).1) k hgt, smul_zero]
        · simp
    exact fun i hi => hzero (d i) hi i rfl
  · intro h k hk
    rw [finsetSum_coeff]
    refine sum_eq_zero fun i _ => ?_
    rcases lt_or_ge k (d i) with hi|hi
    · rw [coeff_smul, (X_pow_dvd_iff.mp (hp i).1) k hi, smul_zero]
    · rw [h i (hi.trans_lt hk), zero_smul, coeff_zero]

variable (K) in
def item {M : ℕ} (h : Fin (M+1)) : K[X] :=
  X^h.val * (X-C (4:K)⁻¹)^(M-h.val)

/-- The parameter t allows either Taylor expansion at 1/4 or the actual shear. -/
def change (t : K) : K[X] →ₐ[K] K[X] := aeval (C (4:K)⁻¹ + X*C t)

variable {M : ℕ}

private theorem quarter_ne (ho : (2:K) ≠ 0) : (4:K)⁻¹ ≠ 0 := by
  apply inv_ne_zero
  rw [show (4:K) = 2*2 by norm_num]
  exact mul_ne_zero ho ho

theorem order_input (ho : (2:K) ≠ 0) (h : Fin (M+1)) :
    Order (item K h) h.val := by
  apply order_mul
  simp only [eval_pow, eval_sub, eval_X, eval_C, zero_sub]
  exact pow_ne_zero _ (neg_ne_zero.mpr (quarter_ne ho))

theorem order_output (ho : (2:K) ≠ 0) {t : K} (ht : t ≠ 0) (h : Fin (M+1)) :
    Order (change t (item K h)) (M-h.val) := by
  have he : change t (item K h) = X^(M-h.val) *
      ((C (4:K)⁻¹ + X*C t)^h.val * (C t)^(M-h.val)) := by
    simp only [change, item, map_mul, map_pow, map_sub, aeval_X, aeval_C, algebraMap_eq,
      add_sub_cancel_left, mul_pow]
    ring
  rw [he]
  apply order_mul
  simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C, zero_mul, add_zero]
  exact mul_ne_zero (pow_ne_zero _ (quarter_ne ho)) (pow_ne_zero _ ht)

theorem input_order_iff (ho : (2:K) ≠ 0) (c : Fin (M+1) → K) (l : ℕ) :
    X^l ∣ ∑ h, c h • item K h ↔ ∀ h, h.val < l → c h = 0 :=
  triangular Fin.val_injective (order_input ho) c l

theorem output_order_iff (ho : (2:K) ≠ 0) {t : K} (ht : t ≠ 0)
    (c : Fin (M+1) → K) (u : ℕ) :
    X^u ∣ change t (∑ h, c h • item K h) ↔ ∀ h, M-h.val < u → c h = 0 := by
  simp only [map_sum, map_smul]
  refine triangular (d := fun h : Fin (M+1) => M-h.val) ?_ (order_output ho ht) c u
  intro i j hij
  apply Fin.ext
  dsimp at hij
  omega

theorem independent (ho : (2:K) ≠ 0) (M : ℕ) :
    LinearIndependent K (item (M := M) K) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  apply (input_order_iff ho c (M+1)).mp _ i i.isLt
  rw [hc]
  exact dvd_zero _

variable (K) in
def bounded (h : Fin (M+1)) : ↥(degreeLT K (M+1)) :=
  ⟨item K h, by
    apply mem_degreeLT.mpr
    apply lt_of_le_of_lt degree_le_natDegree
    apply Nat.cast_lt.mpr
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X_pow, natDegree_pow, natDegree_X_sub_C, mul_one]
    omega⟩

def basis (ho : (2:K) ≠ 0) (M : ℕ) :
    Basis (Fin (M+1)) K ↥(degreeLT K (M+1)) :=
  basisOfLinearIndependentOfCardEqFinrank' (bounded K)
    (LinearIndependent.of_comp (degreeLT K (M+1)).subtype (independent ho M))
    (finrank_eq_card_basis (degreeLT.basis K (M+1))).symm

theorem basis_val (ho : (2:K) ≠ 0) (h : Fin (M+1)) :
    (basis ho M h).val = item K h := by
  rw [basis, coe_basisOfLinearIndependentOfCardEqFinrank']
  rfl


/-- The rows of the polynomial which lie below the required order. -/
def rows (K : Type) [Field K] (n : ℕ) : K[X] →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun i => lcoeff K i.val

theorem rows_zero {P : K[X]} {n : ℕ} :
    rows K n P = 0 ↔ X^n ∣ P := by
  rw [X_pow_dvd_iff]
  exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.val i.isLt⟩

/-- A single block with its input support condition already imposed. -/
def input (K : Type) [Field K] (M l : ℕ) : Submodule K ↥(degreeLT K (M+1)) :=
  LinearMap.ker ((rows K l).comp (degreeLT K (M+1)).subtype)

/-- Actual coefficient map of the affine substitution T ↦ 1/4 + T/2. -/
def shearRows (K : Type) [Field K] (M l u : ℕ) :
    ↥(input K M l) →ₗ[K] (Fin u → K) :=
  (rows K u).comp <| (change (2:K)⁻¹).toLinearMap.comp <|
    (degreeLT K (M+1)).subtype.comp (input K M l).subtype

/-- Every active input meeting the first restriction and violating the
reflected one gives an independent output row in this block. -/
theorem rank_lower (ho : (2:K) ≠ 0) (M l u : ℕ) :
    Fintype.card {h : Fin (M+1) // l ≤ h.val ∧ M-h.val < u} ≤
      finrank K (LinearMap.range (shearRows K M l u)) := by
  let I := {h : Fin (M+1) // l ≤ h.val ∧ M-h.val < u}
  let f : I → ↥(input K M l) := fun i =>
    ⟨bounded K i.val, rows_zero.mpr <|
      dvd_trans (pow_dvd_pow X i.property.1) (order_input ho i.val).1⟩
  let A := shearRows K M l u
  let v : I → ↥(LinearMap.range A) := fun i => ⟨A (f i), f i, rfl⟩
  suffices hv : LinearIndependent K v from hv.fintype_card_le_finrank
  apply LinearIndependent.of_comp (LinearMap.range A).subtype
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let Q : I → K[X] := fun j => change (2:K)⁻¹ (item K j.val)
  change (∑ j, c j • rows K u (Q j)) = 0 at hc
  have hz : rows K u (∑ j, c j • Q j) = 0 := by
    simpa only [map_sum, map_smul] using hc
  let d : I → ℕ := fun j => M-j.val.val
  have hd : Function.Injective d := by
    intro j k he
    apply Subtype.ext
    apply Fin.ext
    dsimp [d] at he
    omega
  have hQ : ∀ j, Order (Q j) (d j) := fun j => order_output ho (inv_ne_zero ho) j.val
  exact (triangular hd hQ c u).mp (rows_zero.mp hz) i i.property.2

/-- Convert r - q h ≤ k to an ordinary lower bound on h. -/
def cutoff (r k q : ℕ) := (r-k+(q-1))/q

theorem cutoff_iff (r k h : ℕ) {q : ℕ} (hq : 0 < q) :
    h < cutoff r k q ↔ k+q*h < r := by
  unfold cutoff
  rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hq, Nat.succ_mul, mul_comm h q]
  omega

/-- The rank bound in positive-slot weights. Here q is p^(2i) and r is
the fixed pair invariant plus the unpaired weight. -/
theorem rank_weighted (ho : (2:K) ≠ 0) (M r k t : ℕ) {q : ℕ} (hq : 0 < q) :
    Fintype.card {h : Fin (M+1) // r ≤ k+q*h.val ∧ t+q*(M-h.val) < r} ≤
      finrank K (LinearMap.range (shearRows K M (cutoff r k q) (cutoff r t q))) := by
  have hin (h : ℕ) : cutoff r k q ≤ h ↔ r ≤ k+q*h := by
    rw [← not_lt, cutoff_iff r k h hq, not_lt]
  simpa only [hin, cutoff_iff r t _ hq] using rank_lower ho M (cutoff r k q) (cutoff r t q)

/-- With h equal to the input exponent in slot 2i, the reflected exponent
M-h is the floor appearing in the sixteen-pair rank estimate. -/
theorem reflected_exponent {p : ℕ} (hp : 0 < p) (i a h : ℕ) :
    (p^i*a + 2*p^(2*i)*h)/(2*p^(2*i)) - h = a/(2*p^i) := by
  have hi := pow_pos hp i
  have hd : 2*p^(2*i) = p^i*(2*p^i) := by rw [two_mul i, pow_add]; ring
  rw [hd, Nat.add_mul_div_left _ _ (Nat.mul_pos hi (Nat.mul_pos (by decide) hi)),
    Nat.mul_div_mul_left _ _ hi, Nat.add_sub_cancel]

#print axioms rows_zero
#print axioms rank_lower
#print axioms cutoff_iff
#print axioms rank_weighted
#print axioms reflected_exponent

#print axioms order_input
#print axioms order_output
#print axioms input_order_iff
#print axioms output_order_iff
#print axioms independent
#print axioms basis_val
end WittABC.Project11.TwoPoint
