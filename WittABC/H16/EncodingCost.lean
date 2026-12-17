import WittABC.H16.EncodingNodes

/-!
# Size of the integral Hermite interpolation matrices
Transport, lem:int-interp. Bound all Taylor coefficients by multiplying
linear factors. There are no factorial denominators.
-/
noncomputable section
namespace WittABC.H16.Encoding
open Polynomial Finset Matrix Real
open OAI.NumberTheory.ABC.Transport
set_option maxHeartbeats 1100000

def Bound (U : ℝ) (P : ℤ[X]) (d : ℕ) : Prop :=
  ∀ i : ℕ, |(P.coeff i : ℝ)| ≤ U^d

theorem bound_one (U : ℝ) : Bound U 1 0 := by
  intro i
  by_cases h : i = 0 <;> simp [coeff_one, h]

theorem bound_step {U : ℝ} {P : ℤ[X]} {d : ℕ} (h : Bound U P d)
    {a : ℤ} (ha : 1+|(a:ℝ)| ≤ U) (r : ℕ) :
    Bound U ((X+C a)^r*P) (d+r) := by
  have hu : 0 < U := by linarith [abs_nonneg (a:ℝ)]
  induction r with
  | zero => simpa
  | succ r ih =>
    let Q := (X+C a)^r*P
    intro i
    have hx : |(((X*Q).coeff i : ℤ):ℝ)| ≤ U^(d+r) := by
      rw [← pow_one (X : ℤ[X]), coeff_X_pow_mul']
      split
      · exact ih _
      · simp [show 0 ≤ U^(d+r) by positivity]
    rw [pow_succ', mul_assoc, add_mul, coeff_add, coeff_C_mul, Int.cast_add, Int.cast_mul]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ U^(d+r) + |(a:ℝ)| *U^(d+r) := by
        rw [abs_mul]
        exact add_le_add hx (mul_le_mul_of_nonneg_left (ih _) (abs_nonneg _))
      _ = (1+|(a:ℝ)|)*U^(d+r) := by ring
      _ ≤ U*U^(d+r) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = _ := by rw [← pow_succ']; congr 1

theorem bound_prod {I : Type} (s : Finset I) {U : ℝ} (a : I → ℤ)
    (ha : ∀ i, 1+|(a i:ℝ)| ≤ U) (ν : ℕ) :
    Bound U (∏ i ∈ s, (X+C (a i))^ν) (s.card*ν) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bound_one U
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, card_insert_of_notMem hi, Nat.succ_mul]
    exact bound_step ih (ha i) ν

def scale (m : ℕ) (w : ℤ) := 2+(m:ℝ)+|(w:ℝ)|

theorem scale_ge (m : ℕ) (w : ℤ) : 2+(m:ℝ) ≤ scale m w :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem entry_le {m ν : ℕ} (w : ℤ) (r c : Slot m ν) :
    |(H m ν w r c : ℝ)| ≤ scale m w ^ (m*ν) := by
  let u : ℤ := (r.1.val:ℤ) + w
  let a : Fin m → ℤ := fun j => u - (j.val:ℤ)
  have ha (j : Fin m) : 1 + |(a j:ℝ)| ≤ scale m w := by
    have hr : (r.1.val : ℝ) < m := by exact_mod_cast r.1.isLt
    have hj : (j.val : ℝ) < m := by exact_mod_cast j.isLt
    unfold a u scale
    push_cast
    rw [← le_sub_iff_add_le', abs_le]
    constructor <;> linarith [le_abs_self (w:ℝ), neg_le_abs (w:ℝ),
      Nat.cast_nonneg (α := ℝ) r.1.val, Nat.cast_nonneg (α := ℝ) j.val]
  have h := bound_step (bound_prod (univ.erase c.1) a ha ν) (ha c.1) c.2.val
  have ht (j : Fin m) : taylorAlgHom u (X - C (j.val:ℤ)) = X + C (a j) := by
    change taylor u (X - C (j.val:ℤ)) = _
    simp only [map_sub, taylor_X, taylor_C, a]
    ring
  have ht' : taylor u (basisPoly (fun j => (j.val:ℤ)) c) =
      (X + C (a c.1))^c.2.val * ∏ j ∈ univ.erase c.1, (X + C (a j))^ν := by
    change taylorAlgHom u _ = _
    unfold basisPoly
    simp only [map_mul, map_pow, map_prod, ht]
  change |(((taylor u (basisPoly (fun j => (j.val:ℤ)) c)).coeff r.2.val:ℤ):ℝ)| ≤ _
  rw [ht']
  refine (h _).trans (pow_le_pow_right₀ (by linarith [scale_ge m w, Nat.cast_nonneg (α := ℝ) m]) ?_)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.sub_mul, one_mul]
  have hm : 1 ≤ m := by have := r.1.isLt; omega
  have := Nat.mul_le_mul_right ν hm
  rw [one_mul] at this
  have := c.2.isLt
  omega

theorem rowCost_H (m ν : ℕ) (w : ℤ) :
    RowCost (H m ν w) (10*(m:ℝ)*ν*log (scale m w)) := by
  let U := scale m w
  let M := m*ν
  have hu : 2 ≤ U := by
    unfold U
    linarith only [scale_ge m w, Nat.cast_nonneg (α := ℝ) m]
  have hu₁ : 1 ≤ U := by linarith
  have hu₀ : 0 < U := by linarith
  have hM : (M:ℝ) ≤ U^M := by
    have h : (M : ℝ) < 2^M := by exact_mod_cast Nat.lt_two_pow_self
    exact h.le.trans (pow_le_pow_left₀ (by norm_num) hu M)
  intro i
  refine (Finset.sum_le_sum (fun j _ => entry_le w i j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  calc
    _ ≤ U^M * U^M := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = exp ((M:ℝ)*log U + (M:ℝ)*log U) := by rw [exp_add, exp_nat_mul, exp_log hu₀]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (log_nonneg hu₁)
      unfold M U at *
      push_cast at *
      linarith only [h]

theorem rowCost_mul {D J I : Type} [Fintype D] [Fintype J]
    {A : Matrix I D ℤ} {B : Matrix D J ℤ} {a b : ℝ}
    (ha : RowCost A a) (hb : RowCost B b) : RowCost (A*B) (a+b) := by
  intro i
  simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Real.exp_add]
  refine (Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [Finset.sum_comm]
  simp_rw [abs_mul, ← Finset.mul_sum]
  refine (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _))).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (ha i) (exp_pos _).le

#print axioms bound_one
#print axioms bound_step
#print axioms bound_prod
#print axioms scale_ge
#print axioms entry_le
#print axioms rowCost_H
#print axioms rowCost_mul
end WittABC.H16.Encoding
