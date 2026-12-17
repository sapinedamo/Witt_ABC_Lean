import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace WittABC.Project11

/-- Each finite partial sum gives a lower bound on the full logarithmic cost. -/
theorem log_series_lower (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (N : ℕ) :
    (∑ j ∈ Finset.range N, q^(j+1) / (j+1 : ℝ)) ≤ -Real.log (1-q) := by
  have h : |q| < 1 := by rwa [abs_of_pos hq]
  exact sum_le_hasSum _ (fun _ _ => by positivity) (Real.hasSum_pow_div_log_of_abs_lt_one h)

#print axioms log_series_lower
end WittABC.Project11
