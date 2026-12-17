import WittABC.ABC.Effective

/-! Comparison at exactly the same radical saving. No monotonicity across
the jump in K is needed, because all compared lengths are at least 10^40. -/
noncomputable section
namespace WittABC.Transport
open Real

theorem row_mono {β r t : ℝ} (hb : 0 < β) (h : r ≤ t)
    (hx : 105 ≤ 2*r/(1/42) + 1.53 - β) :
    row (1/42) β r ≤ row (1/42) β t := by
  let x := 2*r/(1/42) + 1.53 - β
  let y := 2*t/(1/42) + 1.53 - β
  have hxy : x ≤ y := by unfold x y; linarith
  obtain ⟨hl, hu, _⟩ := lengthBounds (x := x) hx
  have hst : lengthAt x ≤ lengthAt y := Nat.ceil_mono (max_le_max_left _ (exp_le_exp.mpr hxy))
  have hp : 0 < (lengthAt x : ℝ) := by exact_mod_cast (show 0 < lengthAt x by omega)
  have hs : (lengthAt x : ℝ) ≤ lengthAt y := by exact_mod_cast hst
  have hu' : 0 < log (lengthAt x) := lt_of_lt_of_le (by unfold x; linarith : 0 < x) hu
  have hlog := log_le_log hp hs
  have hv : 0 < log (lengthAt y) := lt_of_lt_of_le hu' hlog
  change argument (lengthAt x) β ≤ argument (lengthAt y) β
  unfold argument coefficient
  rw [ite_eq_right (not_lt.mpr hl), ite_eq_right (not_lt.mpr (hl.trans hst))]
  gcongr

/-- H16 is a minimizer of the six printed rows and also beats the optional A' row. -/
theorem allRows :
    let H := row (1/42) 2.754 1.2681443
    H ≤ row (1/42) 2.70 1.26789 ∧ H ≤ row (1/42) 2.754 1.26821 ∧
    H ≤ row (1/42) 2.70 1.26783 ∧ H ≤ row (1/42) 2.754 1.26815 ∧
    H < row (1/42) 2.70 1.2678240 ∧ H ≤ row (1/42) 2.70 1.26788 := by
  have hw : row (1/42) 2.754 1.2681443 < row (1/42) 2.70 1.2678240 := by
    rw [← log_lt_log_iff h16_log.1 g16_log.1]
    linarith [h16_log.2.2, g16_log.2, log_two_gt_d9]
  refine ⟨hw.le.trans ?_, ?_, hw.le.trans ?_, ?_, hw, hw.le.trans ?_⟩ <;>
    apply row_mono <;> norm_num

/-- Comparisons of the rounded fourth arguments only, for the shared deficit 1/42. -/
theorem sameDeficit :
    tower 4 1561 < tower 4 1573 ∧ tower 4 1573 < tower 4 4985 ∧
    tower 4 4985 < tower 4 16745 ∧ tower 4 16745 < tower 4 32855 ∧
    tower 4 32855 < tower 4 134400002 ∧
    (10.72 : ℝ) < 16745/1561 ∧ (3.19 : ℝ) < 4985/1561 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩ <;>
    apply tower_strictMono <;> norm_num

#print axioms allRows
#print axioms sameDeficit
end WittABC.Transport
