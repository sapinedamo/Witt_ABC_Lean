import WittABC.TensorTransfer.T2Design

/-!
# The two branches of the activation inequality
Transport §13, after the marked-coupon estimate. The lower and upper
width inequalities enter separately. The rate bounds keep all ceilings.
-/
noncomputable section
namespace WittABC.TensorTransfer
open Real

variable (r : Design)

set_option maxHeartbeats 1500000

theorem activationContradiction
    {u pc w w₃ R v bp t y : ℝ} {m : ℕ}
    (hy : 100 ≤ y) (ht : 0 < t)
    (hm : m = ⌈exp (r.mu*y)⌉₊)
    (hU : u ≤ pc)
    (hthree : r.left * t^2 ≤ w₃ - R) (hfull : w - R ≤ r.right * t^2)
    (hw : 0 ≤ w)
    (hv : R * (v - bp) ≤ r.volume * (t^2*y))
    {fee : ℝ} (hf : fee + 3*w*log 2 + 1 < 0.01 * (t^2*y))
    (hact :
      pc - r.loss * (t^2*y) + w₃ * log m + R * bp ≤
        fee + max (u + R * log m + R * v)
          (pc + R * bp - r.saving * (t^2*y) + w * (log m + log 2)) +
        2 * w * log 2 + 1) : False := by
  subst m
  obtain ⟨hl, hu, _⟩ := r.rate hy
  obtain ⟨_, _, _, _, hvol, _, _, _, _, hleft, hright, _⟩ := r.positive
  have hy' : 0 < y := by linarith
  have hd : 0 < t^2*y := by positivity
  have hlog : 0 ≤ log (⌈exp (r.mu*y)⌉₊ : ℝ) := log_natCast_nonneg _
  have hwlog : 0 ≤ w * log 2 := mul_nonneg hw (log_nonneg (by norm_num))
  have h1 := mul_le_mul_of_nonneg_right hthree hlog
  have h2 := mul_le_mul_of_nonneg_left hl (show 0 ≤ r.left*t^2 by positivity)
  have h3 := mul_lt_mul_of_pos_right r.width_margins.1 hd
  have h4 := mul_le_mul_of_nonneg_right hfull hlog
  have h5 := mul_le_mul_of_nonneg_left hu (show 0 ≤ r.right*t^2 by positivity)
  have h6 := mul_lt_mul_of_pos_right r.width_margins.2 hd
  rcases le_total (u + R * log (⌈exp (r.mu*y)⌉₊ : ℝ) + R * v)
    (pc + R * bp - r.saving * (t^2*y) +
      w * (log (⌈exp (r.mu*y)⌉₊ : ℝ) + log 2)) with h | h
  · rw [max_eq_right h] at hact
    linarith only [h1, h2, h3, h4, h5, h6, hact, hf, hd,
      mul_pos hvol hd]
  · rw [max_eq_left h] at hact
    linarith only [h1, h2, h3, hf, hwlog, hact, hd, hv, hU]

#print axioms activationContradiction
end WittABC.TensorTransfer
