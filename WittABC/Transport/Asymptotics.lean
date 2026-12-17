import WittABC.Transport.Rows

/-! A uniform effective version of the asymptotic in Theorem A. -/
noncomputable section
namespace WittABC.Transport
open Real

theorem small_delta {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/100) (i : Design) :
    105 ≤ exponent δ i ∧ 1 / δ ≤ exponent δ i ∧ exponent δ i ≤ 3 / δ := by
  obtain ⟨a,b,c,d⟩ := ranges i
  unfold exponent
  have h : 100 ≤ 1 / δ := (le_div_iff₀ hd).mpr (by linarith)
  have l : 2.52 / δ ≤ 2 * ratio i / δ := div_le_div_of_nonneg_right (by linarith) hd.le
  have r : 2 * ratio i / δ ≤ 2.54 / δ := div_le_div_of_nonneg_right (by linarith) hd.le
  simp only [div_eq_mul_inv] at *
  constructor
  · linarith
  constructor <;> linarith

theorem log_window {δ u : ℝ} (hd : 0 < δ) (hl : 1/δ ≤ u) (hu : u ≤ 4/δ) :
    log (1/δ) ≤ log u ∧ log u ≤ log (1/δ) + 2 := by
  refine ⟨log_le_log (by positivity) hl, (log_le_log (lt_of_lt_of_le (by positivity) hl) hu).trans ?_⟩
  rw [show (4:ℝ) / δ = 2^2 * (1/δ) by ring, log_mul (by norm_num) (by positivity), log_pow]
  push_cast
  linarith [log_two_lt_d9]

set_option maxHeartbeats 1000000

theorem log_value_error {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/100) (i : Design) :
    |log (value δ i) - (20 * ratio i / δ + 3 * log (1/δ))| ≤ 40 := by
  obtain ⟨hx, h1, h2⟩ := small_delta hd hu i
  obtain ⟨hs, hl, hr⟩ := lengthBounds hx
  obtain ⟨a,b,_,_⟩ := ranges i
  have hz : 100 ≤ 1/δ := (le_div_iff₀ hd).mpr (by linarith)
  have h3 : 3 / δ + 4 ≤ 4 / δ := by
    simp only [div_eq_mul_inv] at *
    linarith
  have h4 := log_window hd (h1.trans hl) (hr.trans (by linarith))
  have h5 := log_window (u := log (lengthAt (exponent δ i)) + beta i) hd (by linarith) (by linarith)
  have hp : 0 < log (lengthAt (exponent δ i)) := by linarith
  have hb : 0 < beta i := by linarith
  have hs' : 0 < (lengthAt (exponent δ i) : ℝ) := by
    exact_mod_cast (show 0 < lengthAt (exponent δ i) by omega)
  have hk : log 2617250 ≤ 22 := by
    apply le_trans (log_le_log (by norm_num : (0:ℝ) < 2617250)
      (by norm_num : (2617250:ℝ) ≤ 2^22))
    rw [log_pow]; push_cast; linarith [log_two_lt_d9]
  change |log (argument (lengthAt (exponent δ i)) (beta i)) - _| ≤ _
  unfold argument coefficient
  rw [ite_eq_right (not_lt.mpr hs), log_mul (by positivity) hp.ne',
    log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow, log_pow]
  push_cast
  have he : 20 * ratio i / δ = 10 * (exponent δ i - 1.53 + beta i) := by
    unfold exponent; ring
  rw [he]
  exact abs_le.mpr ⟨by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2617250)], by linarith⟩

/-- A single remainder bound works for every nonempty sublist. -/
theorem fourth_error (S : Selection) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/100) :
    |fourth S δ - (20 * rMin S / (δ * log 2) + 3 * (log (1/δ) / log 2))| ≤ 60 := by
  obtain ⟨⟨i,hi,he⟩,hi'⟩ := lowest_spec S (value δ)
  obtain ⟨⟨j,hj,hf⟩,hj'⟩ := lowest_spec S ratio
  have ha : log (U S δ) ≤ log (value δ j) := log_le_log (U_pos S δ) (hi' j hj)
  have hb : 20 * rMin S / δ ≤ 20 * ratio i / δ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hj' i hi) (by norm_num)) hd.le
  have hc : log (U S δ) = log (value δ i) := congrArg log he
  have ht : 20 * rMin S / δ = 20 * ratio j / δ := by unfold rMin; rw [hf]
  have hz : 0 < log 2 := by linarith [log_two_gt_d9]
  unfold fourth
  have heq : 20 * rMin S / (δ * log 2) + 3 * (log (1/δ) / log 2) =
      (20 * rMin S / δ + 3 * log (1/δ)) / log 2 := by ring
  rw [heq, ← sub_div, abs_div, abs_of_pos hz, div_le_iff₀ hz]
  obtain ⟨hl, _⟩ := abs_le.mp (log_value_error hd hu i)
  obtain ⟨_, hr⟩ := abs_le.mp (log_value_error hd hu j)
  exact abs_le.mpr ⟨by linarith [log_two_gt_d9], by linarith [log_two_gt_d9]⟩

end WittABC.Transport
