import WittABC.Project11.SignedH16

/-! Directed elementary exponential bounds for Height §6. The first
two constants of the secondary chart include the corrected square. -/
noncomputable section
namespace WittABC.Project11.ShapeH16
open Real Finset
set_option maxHeartbeats 1200000

theorem exp_chi₁ : 0.2255 ≤ exp (-1.4894337) ∧ exp (-1.4894337) ≤ 0.22551 := by
  have h := Real.exp_bound (x := -1.4894337/2) (n := 11) (by norm_num) (by decide)
  rw [show (-1.4894337:ℝ) = -1.4894337/2 + -1.4894337/2 by ring, Real.exp_add]
  norm_num [sum_range_succ, Nat.factorial, abs_le] at h
  constructor <;> nlinarith

theorem exp_psi₁ : 0.22415 ≤ exp (-1.4954337) ∧ exp (-1.4954337) ≤ 0.22416 := by
  have h := Real.exp_bound (x := -1.4954337/2) (n := 11) (by norm_num) (by decide)
  rw [show (-1.4954337:ℝ) = -1.4954337/2 + -1.4954337/2 by ring, Real.exp_add]
  norm_num [sum_range_succ, Nat.factorial, abs_le] at h
  constructor <;> nlinarith

theorem exp_inside : 0.1676 ≤ exp (-1.786) ∧ exp (-1.786) ≤ 0.16765 := by
  have h := Real.exp_bound (x := -1.786/2) (n := 11) (by norm_num) (by decide)
  rw [show (-1.786:ℝ) = -1.786/2 + -1.786/2 by ring, Real.exp_add]
  norm_num [sum_range_succ, Nat.factorial, abs_le] at h
  constructor <;> nlinarith

theorem exp_left : 0.72715 ≤ exp (-0.3186163) ∧ exp (-0.3186163) ≤ 0.72716 := by
  have h := Real.exp_bound (x := -0.3186163) (n := 9) (by norm_num) (by decide)
  norm_num [sum_range_succ, Nat.factorial, abs_le] at h
  constructor <;> linarith

theorem exp_right : 0.72788 ≤ exp (-0.3176163) ∧ exp (-0.3176163) ≤ 0.72789 := by
  have h := Real.exp_bound (x := -0.3176163) (n := 9) (by norm_num) (by decide)
  norm_num [sum_range_succ, Nat.factorial, abs_le] at h
  constructor <;> linarith

theorem exp_end : 0.822 ≤ exp (-0.1948263) ∧ exp (-0.1948263) ≤ 0.824 := by
  have h := Real.exp_bound (x := -0.1948263) (n := 9) (by norm_num) (by decide)
  norm_num [sum_range_succ, Nat.factorial, abs_le] at h
  constructor <;> linarith

theorem exp_outer_l : 0.8456 ≤ exp (-0.16765) ∧ exp (-0.16765) ≤ 0.8457 := by
  have h := Real.exp_bound (x := -0.16765) (n := 9) (by norm_num) (by decide)
  norm_num [sum_range_succ, Nat.factorial, abs_le] at h
  constructor <;> linarith

theorem exp_outer_u : 0.8456 ≤ exp (-0.1676) ∧ exp (-0.1676) ≤ 0.8457 := by
  have h := Real.exp_bound (x := -0.1676) (n := 9) (by norm_num) (by decide)
  norm_num [sum_range_succ, Nat.factorial, abs_le] at h
  constructor <;> linarith

theorem exp_quarter : exp (-1.46) ≤ 0.25 := by
  have h := Real.sum_le_exp_of_nonneg (x := 1.46) (by norm_num) 8
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_loose : exp (-1.66) ≤ 0.20 := by
  have h := Real.sum_le_exp_of_nonneg (x := 1.66) (by norm_num) 8
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_zero : exp (-2.1992) ≤ 0.112 := by
  have h := Real.sum_le_exp_of_nonneg (x := 2.1992) (by norm_num) 8
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_small : exp (-3.722) ≤ 0.026 := by
  have h := Real.sum_le_exp_of_nonneg (x := 3.722) (by norm_num) 8
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith

theorem exp_eight : exp (-8) ≤ 0.01 := by
  have h := Real.sum_le_exp_of_nonneg (x := 8) (by norm_num) 8
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith

#print axioms exp_chi₁
#print axioms exp_psi₁
#print axioms exp_inside
#print axioms exp_left
#print axioms exp_right
#print axioms exp_end
#print axioms exp_outer_l
#print axioms exp_outer_u
#print axioms exp_quarter
#print axioms exp_loose
#print axioms exp_zero
#print axioms exp_small
#print axioms exp_eight
end WittABC.Project11.ShapeH16
