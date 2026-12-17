import WittABC.TensorTransfer.T2Design

/-!
# Volume, sum and fee inequalities
Transport §§12–13. All estimates use the same n, Λ, B and Δ.
-/
noncomputable section
namespace WittABC.TensorTransfer.Design
open Real
set_option maxHeartbeats 1500000

variable (r : Design)

theorem delta {s Λ n : ℝ} (hs : 0 < s) :
    (0.318 / s^2)^2 * (n * (r.cB * Λ * s^6 * log s)) =
      0.318^2 * r.cB * Λ * s^2 * (n * log s) := by
  field_simp

theorem overhead {s Λ n R w v bp : ℝ} (hs : r.smin ≤ s) (hΛ : s^3 ≤ Λ)
    (hn : 1 ≤ n) (hR : 0 ≤ R) (hR' : R ≤ r.gap*Λ + 2)
    (hw : 0 ≤ w) (hw' : w ≤ r.gap*Λ + 3)
    (hvol : v - bp ≤ r.cv*n*s^2*log s) :
    let Δ := (0.318/s^2)^2 * (n * (r.cB * Λ * s^6 * log s))
    R * (v - bp) < r.volume * Δ ∧
    4*w*n*log s < 0.001 * Δ ∧
    (1 + 300*s*(w+1)) + 3*w*log 2 + 1 < 0.01 * Δ ∧
    log 2 < 0.001 * Δ := by
  obtain ⟨_, _, _, _, _, _, hcv, hcB, _, _, _, hm⟩ := r.positive
  have hmin := hm.trans hs
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hms : 0 < r.smin := by linarith
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hΛ' : (10:ℝ)^15 ≤ Λ := by
    exact le_trans (by norm_num : (10:ℝ)^15 ≤ (10^5)^3)
      ((pow_le_pow_left₀ (by norm_num) hmin 3).trans hΛ)
  have hlog : 1 ≤ log s := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
    rw [log_div (by norm_num) (by norm_num), log_one] at h
    have h' := log_le_log (by norm_num) (show (2:ℝ)^2 ≤ s by linarith)
    rw [log_pow] at h'
    norm_num at h'
    linarith
  have hn' : 1 ≤ n * log s := by
    simpa using mul_le_mul hn hlog (by norm_num) (by linarith)
  have hsn : 0 < n * log s := by linarith
  have hlog2 := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have hlog' : 0 ≤ log 2 := log_nonneg (by norm_num)
  obtain ⟨hvm, hsm, hfm⟩ := r.overhead_margins
  dsimp only
  rw [r.delta hs0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hvol hR
    have h2 := mul_le_mul_of_nonneg_right
      (show R ≤ (r.gap+2/10^15)*Λ by linarith)
      (show 0 ≤ r.cv * s^2 * (n * log s) by positivity)
    have h3 := mul_lt_mul_of_pos_right hvm (show 0 < Λ*s^2*(n*log s) by positivity)
    linarith only [h1, h2, h3]
  · have h1 := mul_le_mul_of_nonneg_right
      (show w ≤ (r.gap+3/10^15)*Λ by linarith) hsn.le
    have h2 := mul_lt_mul_of_pos_right hsm (show 0 < Λ*(n*log s) by positivity)
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hms.le hs 2)
      (show 0 ≤ 0.001*0.318^2*r.cB*Λ*(n*log s) by positivity)
    linarith only [h1, h2, h3]
  · have h1 := mul_le_mul_of_nonneg_right
      (show w + 1 ≤ (r.gap+4/10^15)*Λ by linarith) hs0.le
    have h2 := mul_lt_mul_of_pos_right hfm (show 0 < Λ*s by positivity)
    have h3 := mul_le_mul_of_nonneg_right hs
      (show 0 ≤ 0.01*0.318^2*r.cB*Λ*s by positivity)
    have h4 := mul_le_mul_of_nonneg_left hn'
      (show 0 ≤ 0.01*0.318^2*r.cB*Λ*s^2 by positivity)
    have h5 := mul_le_mul_of_nonneg_left hlog2 hw
    have h6 := mul_le_mul_of_nonneg_right hs1 hw
    linarith only [h1,h2,h3,h4,h5,h6,hs1,hw]
  · have hc : 0.005 ≤ r.cB := by cases r <;> norm_num [cB]
    have h1 : (10:ℝ)^15 * 1 * 1 ≤ Λ * s^2 * (n * log s) := by
      gcongr
      exact one_le_pow₀ hs1
    have h2 := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ Λ * s^2 * (n * log s) by positivity)
    linarith only [h1,h2,hlog2]

#print axioms delta
#print axioms overhead
end WittABC.TensorTransfer.Design
