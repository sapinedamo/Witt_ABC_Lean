import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Rational Taylor certificates for real logarithms used in Transport at deficit 1/42. -/
namespace WittABC.Analysis
open Real Finset

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- For y near x and both at least one, exp(d) ≥ 1+d transfers the error. -/
theorem logBox {x c d : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : |exp c - x| ≤ d) : c-d ≤ log x ∧ log x ≤ c+d := by
  have hi := abs_le.mp h
  have hp : 0 < x := by linarith
  constructor
  · rw [le_log_iff_exp_le hp, exp_sub, div_le_iff₀ (exp_pos _)]
    exact le_trans (show exp c ≤ x*(d+1) by nlinarith) (mul_le_mul_of_nonneg_left
      (add_one_le_exp _) hp.le)
  · rw [log_le_iff_le_exp hp, exp_add]
    exact le_trans (show x ≤ exp c * (d+1) by nlinarith [one_le_exp hc])
      (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)

/-- Use the exponential remainder theorem with a fixed truncation at degree 19. -/
theorem box20 {x c d : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d)
    (test : |(∑ i ∈ range 20, c^i / (i.factorial : ℝ)) - x| +
      c^20 * (21 / ((Nat.factorial 20 : ℝ) * 20)) ≤ d) :
    c-d ≤ log x ∧ log x ≤ c+d := by
  apply logBox hx hc hd
  have hb := Real.exp_bound (x := c) (by rw [abs_of_nonneg hc]; exact hc') (n := 20) (by decide)
  rw [abs_of_nonneg hc] at hb
  apply le_trans (abs_sub_le (exp c) (∑ i ∈ range 20, c^i / (i.factorial : ℝ)) x)
  rw [add_comm] at test
  exact le_trans (add_le_add_left hb _) test

theorem twoBounds :
    0.693147180559945309 - 0.000000000000000001 ≤ log (2) ∧
    log (2) ≤ 0.693147180559945309 + 0.000000000000000001 := by
  apply box20 <;> norm_num [Finset.sum_range_succ, Nat.factorial]

#print axioms twoBounds

theorem prefactorBounds :
    0.221543914422749883 - 0.000000000000000001 ≤ log (2617250 / 2^21) ∧
    log (2617250 / 2^21) ≤ 0.221543914422749883 + 0.000000000000000001 := by
  apply box20 <;> norm_num [Finset.sum_range_succ, Nat.factorial]

#print axioms prefactorBounds

theorem weightHBounds :
    0.523749140466961349 - 0.000000000000000001 ≤ log (108.0541212 / 2^6) ∧
    log (108.0541212 / 2^6) ≤ 0.523749140466961349 + 0.000000000000000001 := by
  apply box20 <;> norm_num [Finset.sum_range_succ, Nat.factorial]

#print axioms weightHBounds

theorem scaleHBounds :
    0.497931486776746562 - 0.000000000000000001 ≤ log (105.3001212 / 2^6) ∧
    log (105.3001212 / 2^6) ≤ 0.497931486776746562 + 0.000000000000000001 := by
  apply box20 <;> norm_num [Finset.sum_range_succ, Nat.factorial]

#print axioms scaleHBounds

theorem weightGBounds :
    0.523500112017881165 - 0.000000000000000001 ≤ log (108.027216 / 2^6) ∧
    log (108.027216 / 2^6) ≤ 0.523500112017881165 + 0.000000000000000001 := by
  apply box20 <;> norm_num [Finset.sum_range_succ, Nat.factorial]

#print axioms weightGBounds

end WittABC.Analysis
