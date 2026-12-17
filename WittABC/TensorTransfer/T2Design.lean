import WittABC.TensorTransfer.T2Decoder
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Transport regimes and quantitative margins
The two rows of eq:revised-design and the inequalities used in §§12–13.
-/
noncomputable section
namespace WittABC.TensorTransfer

inductive Design | I | II

namespace Design

def uL : Design → ℝ | I => 3 | II => 120
def lambdaR : Design → ℝ | I => 24 | II => 57600
def mu : Design → ℝ | I => 72 | II => 116644
def theta : Design → ℝ | I => 0.113 | II => 0.001
def chi : Design → ℝ | I => 163 | II => 233522
def volume : Design → ℝ | I => 6.6 | II => 14450
def saving : Design → ℝ | I => 56 | II => 3499400
def cv : Design → ℝ | I => 2.10 | II => 1.16
def cB : Design → ℝ | I => 34 | II => 0.00515
def smin : Design → ℝ | I => 10^5 | II => 10^40
def cap : Design → ℝ | I => 0.0055 | II => 1/10^30

variable (r : Design)

def loss := (r.uL + r.lambdaR) / 4 + 0.001
def gap := 1.57 * r.chi / r.lambdaR
def left := r.uL / (4 * (r.uL + 1)) - 0.00001
def right := r.uL / 4 + 0.00001

theorem positive :
    0 < r.mu ∧ 0 < r.theta ∧ r.theta < 1 ∧ 0 < r.chi ∧
    0 < r.volume ∧ 0 < r.saving ∧ 0 < r.cv ∧ 0 < r.cB ∧ 0 < r.gap ∧
    0 < r.left ∧ 0 < r.right ∧ 10^5 ≤ r.smin := by
  cases r <;> norm_num [mu, theta, chi, volume, saving, cv, cB, gap,
    left, right, lambdaR, uL, smin]

theorem common_margin :
    2 * 1.57 * 0.318^2 * (r.saving + r.volume + 1) * r.cap < r.theta := by
  cases r <;> norm_num [saving, volume, cap, theta]

theorem individual_margin :
    (r.saving + r.volume + 1) * ((1:ℝ)/10^10)^2 <
      (1-r.theta) * r.chi / 2 - (1 + 1/10^10) * (r.mu + 0.02) := by
  cases r <;> norm_num [saving, volume, theta, chi, mu]

theorem width_margins :
    r.volume + 0.02 < r.mu * r.left - r.loss ∧
    r.right * (r.mu + 0.01) + 1 < r.saving := by
  cases r <;> norm_num [volume, saving, mu, left, right, uL, loss, lambdaR]

theorem overhead_margins :
    (r.gap + 2/10^15) * r.cv < r.volume * 0.318^2 * r.cB ∧
    4 * (r.gap + 3/10^15) < 0.001 * 0.318^2 * r.cB * r.smin^2 ∧
    310 * (r.gap + 4/10^15) < 0.01 * 0.318^2 * r.cB * r.smin := by
  cases r <;> norm_num [gap, cv, cB, volume, smin, chi, lambdaR]

#print axioms positive
#print axioms common_margin
#print axioms individual_margin
#print axioms width_margins
#print axioms overhead_margins

end Design

open Real

/-- The unit slack absorbs the exact rounding, even when `exp y` is integral. -/
theorem rounded_rate {y : ℝ} (hy : 0 ≤ y) :
    y ≤ log (⌈exp y⌉₊ : ℝ) ∧ log (⌈exp y⌉₊ : ℝ) ≤ y + 1 := by
  have he : 0 < exp y := exp_pos y
  have hb := Nat.le_ceil (exp y)
  have h := Nat.ceil_lt_add_one he.le
  have h1 : 1 ≤ exp y := one_le_exp hy
  constructor
  · simpa using log_le_log he hb
  · have h2 : (⌈exp y⌉₊ : ℝ) ≤ exp y * 2 := by linarith
    have h3 := log_le_log (he.trans_le hb) h2
    rw [log_mul he.ne' (by norm_num), log_exp] at h3
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem Design.rate (r : Design) {y : ℝ} (hy : 100 ≤ y) :
    r.mu*y ≤ log (⌈exp (r.mu*y)⌉₊ : ℝ) ∧
    log (⌈exp (r.mu*y)⌉₊ : ℝ) ≤ (r.mu + 0.01)*y ∧
    log (⌈exp ((r.mu + 0.01)*y)⌉₊ : ℝ) ≤ (r.mu + 0.02)*y := by
  have h := r.positive.1
  have hy0 : 0 ≤ y := by linarith
  have h1 := rounded_rate (show 0 ≤ r.mu*y by positivity)
  have h2 := rounded_rate (show 0 ≤ (r.mu + 0.01)*y by positivity)
  exact ⟨h1.1, by linarith [h1.2], by linarith [h2.2]⟩

#print axioms rounded_rate
#print axioms Design.rate
end WittABC.TensorTransfer
