import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Linarith

/-! Harmonic and logarithmic bounds for comparison with the older
Project 11 width test. The endpoint m = 32 is included. -/
namespace WittABC.Project11
open Real

theorem harmonic_bound (m : ℕ) (hm : 32 ≤ m) (hmax : m ≤ 2^152) :
    (harmonic m : ℝ) - Real.log m ≤ 0.594 ∧ Real.log m ≤ 105.37 := by
  have hp : 0 < m := by omega
  constructor
  · have h := strictAnti_eulerMascheroniSeq'.antitone hm
    simp only [eulerMascheroniSeq', ite_eq_right hp.ne',
      ite_eq_right (by decide : (32:ℕ) ≠ 0)] at h
    refine h.trans ?_
    have h32 : harmonic 32 ≤ 4059 / 1000 := by decide +kernel
    have hc : (harmonic 32 : ℝ) ≤ ((4059 / 1000 : ℚ) : ℝ) := Rat.cast_le.mpr h32
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at hc
    rw [show ((32:ℕ) : ℝ) = 2 ^ (5:ℕ) by norm_num, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [log_two_gt_d9]
  · have h : (m:ℝ) ≤ 2 ^ (152:ℕ) := by exact_mod_cast hmax
    refine (log_le_log (by exact_mod_cast hp) h).trans ?_
    rw [log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [log_two_lt_d9]

#print axioms harmonic_bound
end WittABC.Project11
