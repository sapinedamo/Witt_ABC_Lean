import WittABC.ABC.Effective

/-! Exact parameters from Transport §7 and the conversion in §13. -/
noncomputable section
namespace WittABC.Transport
open Real

set_option maxHeartbeats 1200000

def costA (s : ℕ) : ℝ := if s < 10^40 then 5800 else 1250
def costB (s : ℕ) : ℝ := if s < 10^40 then 34 else 0.00515
def rate (s : ℕ) : ℝ := if s < 10^40 then 72 else 116644
def bStar (s : ℕ) (β : ℝ) := 38 * s * (log s + β)
def workA (s : ℕ) (β : ℝ) := costA s * bStar s β ^ 2 * s ^ 8 * log s
def workB (s : ℕ) (β : ℝ) := costB s * (bStar s β * s ^ 2) * s ^ 6 * log s
def channels (A : ℝ) : ℕ := 2 ^ ⌈A / log 2⌉₊
def blockLength (A : ℝ) : ℕ := 2^70 * channels A * ⌈log (channels A)⌉₊
def mass (s : ℕ) (β : ℝ) : ℝ := blockLength (workA s β) * workB s β

theorem argument_eq (s : ℕ) (β : ℝ) : argument s β = 1.45 * workA s β := by
  unfold argument coefficient workA costA bStar
  split <;> ring

theorem work_bounds {s : ℕ} {β : ℝ} (hs : 10^5 ≤ s) (hb : 0 ≤ β) :
    10^6 ≤ workA s β ∧ 10^5 ≤ workB s β ∧ workB s β ≤ workA s β := by
  have h : (10:ℝ)^5 ≤ s := by exact_mod_cast hs
  have hl : 1 ≤ log s := (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_d9])
  have hw : 38 * (10:ℝ)^5 ≤ bStar s β := by
    unfold bStar
    exact (mul_one (38 * (10:ℝ)^5)).symm.le.trans
      (mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity))
  have ha : 1250 ≤ costA s := by unfold costA; split <;> norm_num
  have hc : 0.00515 ≤ costB s := by unfold costB; split <;> norm_num
  have hc' : costB s ≤ 34 := by unfold costB; split <;> norm_num
  have hwp : 0 < bStar s β := by linarith
  have hlp : 0 < log s := by linarith
  have ha' : 0 < costA s := by linarith
  have hc'' : 0 < costB s := by linarith
  have hp : (1:ℝ) ≤ s := by linarith
  unfold workA workB
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ (1250:ℝ) * (38 * 10^5)^2 * 1^8 * 1 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (0.00515:ℝ) * (38 * 10^5 * 1^2) * (10^5)^6 * 1 := by norm_num
      _ ≤ _ := by gcongr
  · have hk : costB s ≤ costA s * bStar s β :=
      hc'.trans (le_trans (by norm_num : (34:ℝ) ≤ 1250 * (38*10^5))
        (mul_le_mul ha hw (by norm_num) ha'.le))
    calc
      _ ≤ costA s * bStar s β * (bStar s β * s ^ 2) * s ^ 6 * log s := by gcongr
      _ = _ := by ring

theorem channels_bounds {A : ℝ} (ha : 10^6 ≤ A) :
    exp A ≤ (channels A : ℝ) ∧ (channels A : ℝ) ≤ 2 * exp A ∧
    1 ≤ (⌈log (channels A)⌉₊ : ℝ) ∧ (⌈log (channels A)⌉₊ : ℝ) ≤ 2 * A := by
  have h2 : 0 < log 2 := by linarith [log_two_gt_d9]
  have hp : 0 < (channels A : ℝ) := by unfold channels; positivity
  have he : log (channels A) = (⌈A / log 2⌉₊ : ℝ) * log 2 := by
    unfold channels
    push_cast
    rw [log_pow]
  have lo : A ≤ log (channels A) := he.symm ▸ (div_le_iff₀ h2).mp (Nat.le_ceil _)
  have hi : log (channels A) ≤ log 2 + A := by
    rw [he]
    have hc := (Nat.ceil_lt_add_one (show 0 ≤ A / log 2 from div_nonneg (by linarith) h2.le)).le
    have hh := mul_le_mul_of_nonneg_right hc h2.le
    rw [add_mul, div_mul_cancel₀ _ h2.ne'] at hh
    linarith
  refine ⟨(le_log_iff_exp_le hp).mp lo, (log_le_log_iff hp (by positivity)).mp ?_, ?_, ?_⟩
  · rwa [log_mul (by norm_num) (by positivity), log_exp]
  · exact le_trans (by linarith : 1 ≤ log (channels A)) (Nat.le_ceil _)
  · exact (Nat.ceil_lt_add_one (show 0 ≤ log (channels A) by linarith)).le.trans
      (by linarith [log_two_lt_d9])


theorem scale_bounds {s : ℕ} {β : ℝ} (hs : 10^5 ≤ s) (hb : 0 ≤ β) :
    10^5 ≤ mass s β ∧ 240000001 * mass s β < (2:ℝ) ^ argument s β := by
  obtain ⟨ha, hb', hba⟩ := work_bounds hs hb
  obtain ⟨hc, hc', hl, hl'⟩ := channels_bounds ha
  have hb0 : 0 < workB s β := by linarith
  have ha0 : 0 < workA s β := by linarith
  have hc0 : 1 ≤ (channels (workA s β) : ℝ) :=
    (le_trans (by linarith) (add_one_le_exp _)).trans hc
  unfold mass blockLength
  push_cast
  constructor
  · calc
      _ ≤ (2:ℝ)^70 * 1 * 1 * 10^5 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  · rw [argument_eq]
    generalize workA s β = A at *
    calc
      _ ≤ 240000001 * (2^70 * (2 * exp A) * (2 * A) * A) := by gcongr; norm_num
      _ = (240000001 * 2^72) * (exp A * A^2) := by ring
      _ ≤ (2:ℝ)^100 * (exp A * A^2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ < _ := by
        apply (log_lt_log_iff (by positivity) (by positivity)).mp
        rw [log_mul (by positivity) (by positivity), log_pow,
          log_mul (by positivity) (by positivity), log_exp, log_pow, log_rpow (by norm_num)]
        have hlog := log_le_sub_one_of_pos (show 0 < A / 2^20 by positivity)
        rw [log_div ha0.ne' (by norm_num), log_pow] at hlog
        push_cast at *
        nlinarith [log_two_lt_d9, log_two_gt_d9]

/-- The conversion does not round the top exponent. -/
theorem tower_of_height {s : ℕ} {β : ℝ} (t : Triple) (hs : 10^5 ≤ s) (hb : 0 ≤ β)
    (hh : t.H < exp (120000000 * mass s β)) :
    (t.c : ℝ) < tower 3 (argument s β) := by
  obtain ⟨hy, hu⟩ := scale_bounds hs hb
  have hl : 0 < log 2 := by linarith [log_two_gt_d9]
  have hll : -1 < log (log 2) := by
    apply (lt_log_iff_exp_lt hl).mpr
    rw [exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    nlinarith [exp_one_gt_d9, log_two_gt_d9]
  simp only [tower]
  apply (log_lt_log_iff t.c_pos (by positivity)).mp
  rw [log_rpow (by norm_num)]
  apply lt_trans hh
  apply (lt_log_iff_exp_lt (by positivity)).mp
  rw [log_mul (by positivity) hl.ne', log_rpow (by norm_num)]
  nlinarith [log_two_gt_d9]

end WittABC.Transport
