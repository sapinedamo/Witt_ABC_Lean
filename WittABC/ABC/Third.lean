import WittABC.Foundations.Towers
import WittABC.Campana.IntegerBounds
import WittABC.ExplicitConstants.Height

/-! Conversion of the exact integer costs to real tower bounds, with explicit
remaining obligations. Height eq:aac-tower and Campana §3.4. -/
noncomputable section
namespace WittABC
open Real
set_option exponentiation.threshold 1000000

theorem thirdTower {M u : ℝ} {J : ℕ} (hm : 0 < M) (hh : log M < 2^J)
    (hu : (J : ℝ) + 1 ≤ 2^u) : M < tower 3 u := by
  change M < (2:ℝ) ^ ((2:ℝ) ^ ((2:ℝ) ^ u))
  rw [← log_lt_log_iff hm (by positivity), log_rpow (by norm_num : (0:ℝ)<2)]
  have hp : 0 < (2:ℝ)^J := by positivity
  have ht : (2:ℝ)^(J+1) ≤ (2:ℝ)^((2:ℝ)^u) := by
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    exact hu
  rw [pow_succ] at ht
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right ht (by linarith [log_two_gt_d9]))
  nlinarith [mul_pos hp (show 0 < log 2 - 1/2 by linarith [log_two_gt_d9])]

theorem fromIntegerCheck {M : ℝ} {J v : ℕ}
    (hm : 0 < M) (hh : log M < 2^J) (hv : (J+1)^1000 < 2^v) :
    M < tower 3 ((v : ℝ)/1000) := by
  apply thirdTower hm hh
  have hr : ((J:ℝ)+1)^1000 < (2:ℝ)^v := by exact_mod_cast hv
  have hp : (0:ℝ) < J+1 := by positivity
  rw [← log_lt_log_iff (pow_pos hp _) (by positivity), log_pow, log_pow] at hr
  rw [← log_le_log_iff hp (by positivity), log_rpow (by norm_num : (0:ℝ)<2)]
  push_cast at hr
  linarith

namespace Height
/-- The remaining strict threshold, eq:aac-threshold after bounding B by 2^J.
Deriving this from elimination, vanishing and the local lemmas is a separate task. -/
def Threshold42 (J : ℕ) : Prop :=
  ∀ t : Triple, (2:ℝ)^J ≤ t.H → (1 - 1/42)*t.H < t.W

theorem finite525495 (h : Threshold42 (rowH16.J rowH16.deleted)) (t : Triple) :
    (t.c : ℝ) < max (tower 3 525.495) ((t.rad : ℝ) ^ (42/41 : ℝ)) := by
  by_cases hd : t.deficit (1/42)
  · have ht : t.H < (2:ℝ)^(rowH16.J rowH16.deleted) :=
      lt_of_not_ge fun he => (not_lt_of_ge hd) (h t he)
    apply lt_max_of_lt_left
    have hb := fromIntegerCheck t.c_pos ht finiteH16.2.2.2
    norm_num at hb ⊢
    exact hb
  · apply lt_max_of_lt_right
    rw [← log_lt_log_iff t.c_pos (rpow_pos_of_pos t.rad_pos _), log_rpow t.rad_pos]
    unfold Triple.deficit Triple.H Triple.W at hd
    linarith
end Height

namespace Campana

/-- The logarithmic cap is the intermediate conclusion in §3.4,
weakened from B/(4G) using B ≤ 2^J. -/
theorem cap334 {M : ℝ} (hm : 0 < M) (h : log M < 2^(heightExponent 10 930)) :
    M < tower 3 53.449 := by
  have hb := fromIntegerCheck hm h (upper _ _ _ _ _ _ _ _ check334)
  norm_num at hb ⊢
  exact hb

theorem cap245 {M : ℝ} (hm : 0 < M) (h : log M < 2^(heightExponent 11 2500)) :
    M < tower 3 53.754 := by
  have hb := fromIntegerCheck hm h (upper _ _ _ _ _ _ _ _ check245)
  norm_num at hb ⊢
  exact hb

theorem cap237 {M : ℝ} (hm : 0 < M) (h : log M < 2^(heightExponent 12 9300)) :
    M < tower 3 54.065 := by
  have hb := fromIntegerCheck hm h (upper _ _ _ _ _ _ _ _ check237)
  norm_num at hb ⊢
  exact hb

end Campana
#print axioms fromIntegerCheck
#print axioms Height.finite525495
#print axioms Campana.cap334
#print axioms Campana.cap245
#print axioms Campana.cap237

end WittABC
