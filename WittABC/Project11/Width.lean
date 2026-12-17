import WittABC.Project11.LogSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A lower bound for the penalty in Project 11's original three-chart
width test. A finite sum of exponential tangents avoids optimization. -/
noncomputable section
namespace WittABC.Project11
open Real Finset
set_option maxHeartbeats 1200000

private def a (j : ℕ) : ℝ := (1/6)*(6/7)^(j+1)
private def b (j : ℕ) : ℝ := 3*a j/(j+1)

private theorem constants :
    0.9676 ≤ ∑ j ∈ range 20, b j ∧ (∑ j ∈ range 20, b j) ≤ 0.968 ∧
    2.862 ≤ ∑ j ∈ range 20, 3*a j ∧ (∑ j ∈ range 20, 3*a j) ≤ 3 := by
  norm_num [b, a, sum_range_succ]

private theorem log_a (j : ℕ) :
    log (a j) ≤ -1.785 - 0.15*((j:ℝ)+1) := by
  have hx := log_series_lower (5/6) (by norm_num) (by norm_num) 20
  have hy := log_series_lower (1/7) (by norm_num) (by norm_num) 2
  rw [show (1:ℝ)-5/6 = 1/6 by norm_num] at hx
  rw [show (1:ℝ)-1/7 = 6/7 by norm_num] at hy
  norm_num only [sum_range_succ, sum_range_zero] at hx hy
  have h1 : log (1/6) ≤ -1.785 := by linarith
  have h2 : log (6/7) ≤ -0.15 := by linarith
  rw [a, log_mul (by norm_num) (by positivity), log_pow, Nat.cast_add, Nat.cast_one]
  linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (j:ℝ)+1 by positivity)]

private theorem tangent (v u : ℝ) (j : ℕ) :
    b j * (2.785+v) + 3*a j*(0.15-u) ≤
    3 * exp v * (exp (-u)^(j+1) / (j+1 : ℝ)) := by
  have ha : 0 < a j := by unfold a; positivity
  have hj : 0 < (j:ℝ)+1 := by positivity
  have ht := add_one_le_exp (v+((j+1:ℕ):ℝ)*(-u)-log (a j))
  rw [exp_sub, exp_log ha, exp_add, exp_nat_mul] at ht
  push_cast at ht
  have h := (le_div_iff₀ ha).mp ht
  unfold b
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (log_a j) ha.le]

theorem width_lower (v u : ℝ) (hu : 0 < u) :
    3.11 + 0.9762*v ≤ 3*u + 3*exp v * (-log (1-exp (-u))) := by
  have hq : exp (-u) < 1 := exp_lt_one_iff.mpr (by linarith)
  have h (n : ℕ) := mul_le_mul_of_nonneg_left
    (log_series_lower _ (exp_pos _) hq n) (show 0 ≤ 3*exp v by positivity)
  by_cases hv : 1 ≤ v
  · have h1 := h 1
    simp only [sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at h1
    rw [mul_assoc, ← exp_add] at h1
    linarith [add_one_le_exp (v + -u)]
  have hh := sum_le_sum (s := range 20) fun j _ => tangent v u j
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum _ _ (3*exp v)] at hh
  obtain ⟨h₁,h₂,h₃,h₄⟩ := constants
  have hv' := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr (le_of_not_ge hv))
  have hu' := mul_le_mul_of_nonneg_right h₄ hu.le
  linarith [h 20, le_of_not_ge hv]

#print axioms width_lower
end WittABC.Project11
