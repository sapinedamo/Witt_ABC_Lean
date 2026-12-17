import WittABC.Transport.Rounding
import WittABC.Transport.HeightBudget
import WittABC.ABC.Ordered

/-! Input sizes for the H16 digit construction in Transport §§6–7.
All large parameters are those at radical deficit 1/42. -/
noncomputable section
namespace WittABC.H16
open Real
open WittABC.Transport

set_option maxHeartbeats 1500000

def len := lengthFor (1/42) .H16
def levels := len^2
def L : ℝ := log len + 2.754
def slope : ℝ := 1/2 - 1.2681443 / (2*L)
def radius : ℝ := 0.109 / L^2
def digits := channels (workA len 2.754)
def count := blockLength (workA len 2.754)
def order (H : ℝ) := blockSize len 2.754 H
def limit := exp (120000000 * mass len 2.754)

theorem len_ge : 10^40 ≤ len := all_regime_II .H16

theorem probe_slopes :
    0.4941319 ≤ slope ∧ slope ≤ 1/2 ∧ 0 ≤ radius ∧ radius ≤ 0.000009336 := by
  have hl : 108.0541212 ≤ L := by
    have h := (length_lower (1/42) .H16).2
    change exponent (1/42) .H16 ≤ log len at h
    norm_num [exponent,ratio,beta] at h
    unfold L
    linarith
  have hp : 0 < L := by linarith
  unfold slope radius
  refine ⟨?_,sub_le_self _ (by positivity),by positivity,?_⟩
  · rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (by norm_num) hl 2]

theorem digit_scale : len ^ 300 ≤ digits ∧ digits ≤ count := by
  have h : (10:ℝ)^40 ≤ len := by exact_mod_cast len_ge
  have h1 : (1:ℝ) ≤ len := by linarith
  have hl : 1 ≤ log len := (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_d9])
  have hw := (work_bounds (s:=len) (by have := len_ge; omega) (β:=2.754) (by norm_num)).1
  obtain ⟨hk,_,hk',_⟩ := channels_bounds hw
  have hA : 300 * log len ≤ workA len 2.754 := by
    have ha : 1250 ≤ costA len := by unfold costA; split <;> norm_num
    have hb : 1 ≤ bStar len 2.754 := by
      unfold bStar
      nlinarith
    unfold workA
    exact mul_le_mul_of_nonneg_right
      (le_trans (by norm_num : (300:ℝ) ≤ 1250 * 1^2 * 1^8)
        (by gcongr)) (by linarith)
  constructor
  · have hx := (exp_le_exp.mpr hA).trans hk
    rw [show (300:ℝ) = (↑(300:ℕ) : ℝ) by norm_num, exp_nat_mul,exp_log (by linarith)] at hx
    exact_mod_cast hx
  · have hceil : 1 ≤ ⌈log (channels (workA len 2.754))⌉₊ := by exact_mod_cast hk'
    unfold count blockLength digits
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ hceil)

theorem height_for_digits {H : ℝ} (hh : limit ≤ H) :
    (digits:ℝ)^10000 ≤ H^(1/1000:ℝ) ∧ (digits:ℝ)^3 ≤ H ∧ digits^2 ≤ order H := by
  have hw := (work_bounds (s:=len) (by have := len_ge; omega) (β:=2.754) (by norm_num)).2.1
  have hn : (digits:ℝ) ≤ count := by exact_mod_cast digit_scale.2
  have hp : 1 ≤ digits :=
    (Nat.one_le_pow _ _ (by have := len_ge; omega)).trans digit_scale.1
  have hk : (1:ℝ) ≤ digits := by exact_mod_cast hp
  have hm : (digits:ℝ) ≤ mass len 2.754 :=
    hn.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hh' : exp (120000000 * mass len 2.754) ≤ H := hh
  have hH := (exp_pos _).trans_le hh'
  have hg : 10000000 * log digits ≤ log H := by
    linarith [log_le_sub_one_of_pos (show 0 < (digits:ℝ) by linarith),
      (le_log_iff_exp_le hH).mpr hh']
  have hk' : 0 < (digits:ℝ) := by linarith
  have hc : (digits:ℝ)^3 ≤ H := by
    rw [← log_le_log_iff (by positivity) hH,log_pow]
    push_cast
    linarith [log_nonneg hk]
  have hkH := (le_self_pow₀ hk (by decide : (3:ℕ) ≠ 0)).trans hc
  refine ⟨?_,hc,?_⟩
  · rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hH]
    push_cast
    linarith
  · have hT : (digits:ℝ)^2 ≤ ⌈H^3⌉₊ :=
      (pow_le_pow_right₀ hk (by decide : (2:ℕ) ≤ 3)).trans
        (hc.trans ((le_self_pow₀ (hk.trans hkH) (by decide : (3:ℕ) ≠ 0)).trans (Nat.le_ceil _)))
    have hn' : 0 < blockLength (workA len 2.754) := hp.trans digit_scale.2
    exact (show digits^2 ≤ ⌈H^3⌉₊ by exact_mod_cast hT).trans (Nat.le_mul_of_pos_left _ hn')

end WittABC.H16
