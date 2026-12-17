import WittABC.Transport.Primes
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Numerical slack in Transport 6.1. All factors are normalized before
writing the zeroth digit. The resulting coarse bound needs only a lower
bound for X by the fifth power of the digit count. -/
noncomputable section
namespace WittABC.H16
open Real
set_option maxHeartbeats 1800000

variable {X H : ℝ} {s k p : ℕ}

theorem digitSlack (hk : (1000000:ℝ) ≤ k) (hs : (s:ℝ)^4 ≤ k) (hx : (k:ℝ)^5 ≤ X) :
    (k:ℝ) + 1 ≤ X ∧ (k:ℝ)^2 ≤ X ∧ 16 * ((s:ℝ)^4+1)^3 ≤ X := by
  have hk₁ : (1:ℝ) ≤ k := by linarith
  have hk₂ := (pow_le_pow_right₀ hk₁ (by decide : 2 ≤ (5:ℕ))).trans hx
  have h₁ : (k:ℝ) + 1 ≤ (k:ℝ)^2 := by nlinarith
  refine ⟨h₁.trans hk₂,hk₂,?_⟩
  calc
    _ ≤ 16 * (2*(k:ℝ))^3 := by gcongr; linarith
    _ = 128*(k:ℝ)^3 := by ring
    _ ≤ (k:ℝ)^2*(k:ℝ)^3 := by gcongr; nlinarith
    _ = (k:ℝ)^5 := by ring
    _ ≤ _ := hx

theorem modulusLog (hk : (1000000:ℝ) ≤ k) (hs : (s:ℝ)^4 ≤ k)
    (hx : (k:ℝ)^5 ≤ X) (hH : 0 < H) (hX : X = H^(1/1000:ℝ))
    (hp : p.Prime) (hp' : (p:ℝ) ≤ H^100) :
    log (3*(p:ℝ)^s) ≤ X^2 := by
  obtain ⟨h₁,h₂,_⟩ := digitSlack hk hs hx
  have hX₀ : 0 < X := by linarith
  have hX₁ : 1 ≤ X := by linarith
  have hlog : log H ≤ 1000*X := by
    have he : log X = (1/1000)*log H := by rw [hX,log_rpow hH]
    linarith [log_le_sub_one_of_pos hX₀]
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hlp : log p ≤ 100000*X := by
    have he := log_le_log hp₀ hp'
    rw [log_pow] at he
    norm_num at he
    linarith
  have hs' : (s:ℝ) ≤ k := by
    by_cases h : 1 ≤ (s:ℝ)
    · exact (le_self_pow₀ h (by decide : 4 ≠ (0:ℕ))).trans hs
    · linarith
  rw [log_mul (by norm_num) (by positivity), log_pow]
  have h3 := log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)
  have ha : 2+100000*(k:ℝ) ≤ (k:ℝ)^2 := by nlinarith
  have hb := mul_le_mul_of_nonneg_right (ha.trans h₂) hX₀.le
  have hc := mul_le_mul_of_nonneg_left hlp (Nat.cast_nonneg s)
  have hd := mul_le_mul_of_nonneg_right hs' hX₀.le
  linarith only [hb,hc,hd,h3,hX₁]

theorem digitHeight (hk : (1000000:ℝ) ≤ k) (hs : (s:ℝ)^4 ≤ k)
    (hx : (k:ℝ)^5 ≤ X) (hH : 0 < H) (hX : X = H^(1/1000:ℝ))
    (hp : p.Prime) (hp' : (p:ℝ) ≤ H^100) :
    let M := (p:ℝ)^s
    let R := (3*M)^(((s^2)^2+1)^3)
    M + (R^16 + ((k:ℝ)+1)*M^(k+1)) ≤ exp (X^5) := by
  intro M R
  obtain ⟨h₁,_,h₃⟩ := digitSlack hk hs hx
  have hX₀ : 0 < X := by linarith
  have hX₁ : 4 ≤ X := by linarith
  have hX₂ : 1 ≤ X := by linarith
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hm : 0 < M := by unfold M; positivity
  have hl := modulusLog hk hs hx hH hX hp hp'
  have hlm : log M ≤ X^2 :=
    (log_le_log hm (show M ≤ 3*M by linarith)).trans hl
  have hm' : M ≤ exp (X^4) :=
    (log_le_iff_le_exp hm).mp (hlm.trans (pow_le_pow_right₀ hX₂ (by decide)))
  have hr : R^16 ≤ exp (X^4) := by
    apply (log_le_iff_le_exp (by unfold R; positivity)).mp
    unfold R
    rw [log_pow, log_pow]
    push_cast
    rw [show ((s:ℝ)^2)^2=(s:ℝ)^4 by ring,← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
    have hh := mul_le_mul_of_nonneg_right h₃ (sq_nonneg X)
    linarith only [hh,pow_le_pow_right₀ hX₂ (by decide : 3 ≤ (4:ℕ))]
  have ht : ((k:ℝ)+1)*M^(k+1) ≤ exp (X^4) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_pow]
    push_cast
    have hc := mul_le_mul_of_nonneg_left hlm (show 0 ≤ (k:ℝ)+1 by positivity)
    have hd := mul_le_mul_of_nonneg_right h₁ (sq_nonneg X)
    have he := mul_le_mul_of_nonneg_right hX₁ (show 0 ≤ X^3 by positivity)
    have hf := le_self_pow₀ hX₂ (by decide : (3:ℕ) ≠ 0)
    linarith only [log_le_sub_one_of_pos (show 0 < (k:ℝ)+1 by positivity),h₁,hc,hd,he,hf]
  have he : 3*exp (X^4) ≤ exp (X^5) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
    have h4 := one_le_pow₀ (n:=4) hX₂
    linarith only [log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num),h4,
      mul_le_mul_of_nonneg_right hX₁ (show 0 ≤ X^4 by positivity)]
  linarith only [hm',hr,ht,he]

#print axioms digitSlack
#print axioms modulusLog
#print axioms digitHeight
end WittABC.H16