import WittABC.TensorTransfer.PriceWidth
import WittABC.TensorTransfer.T2Savings
import WittABC.TensorTransfer.T2Overhead

/-! Transport §13. Width margins for the two designs, without fixing
any specific transport or probe collection. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.Transcendence.Tensor
open WittABC.TensorTransfer
open scoped Classical

set_option maxHeartbeats 1500000

theorem excessLower {d t : ℝ} (hd : 1 ≤ d) (ht : t^2 ≤ 0.0001) :
    (1/(2*d)-0.00002)*t^2 ≤ leg d t - d := by
  have hd' : 0 < d := by linarith
  have h := leg_excess hd' t
  have hu : leg d t - d ≤ t^2/2 := (le_mul_of_one_le_right h.1 hd).trans h.2
  have h2 : (leg d t - d)^2 ≤ 0.000025*t^2 := by
    have hm := pow_le_pow_left₀ h.1 hu 2
    linarith only [hm,mul_le_mul_of_nonneg_right ht (sq_nonneg t)]
  have he : leg d t ^ 2 = d^2 + t^2 := Real.sq_sqrt (by positivity)
  have hs := mul_le_mul_of_nonneg_right hd (sq_nonneg t)
  field_simp
  linarith only [hs,he,h2,sq_nonneg t]

theorem fullExcess {a g t : ℝ} (ha : 0 < a) (hg : 25000 ≤ g) :
    let u := sites (Support.layout a g t)
    Flat.width (fullSites u) - dist (u 0) (u 3) ≤ (1/(4*a)+0.00001)*t^2 := by
  have hg' : 0 < g := by linarith
  obtain ⟨hR,_,hw⟩ := widthFormulas ha hg' t
  have hl : leg a t - a ≤ 1/(2*a)*t^2 := by
    field_simp
    linarith only [(leg_excess ha t).2]
  have hr := leg_excess hg' t
  dsimp only
  rw [hw,hR, show 1/(4*a) = 1/(2*a)/2 by field_simp; norm_num]
  linarith only [hl,hr.2,mul_le_mul_of_nonneg_right hg hr.1]

theorem threeExcess {a g t : ℝ} (ha : 0 < a) (hg : 0 < g) (ht : t^2 ≤ 0.0001) :
    let u := sites (Support.layout a g t)
    (1/(4*(a+1))-0.00001)*t^2 ≤ Flat.width {u 0,u 2,u 3} - dist (u 0) (u 3) := by
  obtain ⟨hR,h3,_⟩ := widthFormulas ha hg t
  have hl := excessLower (show 1 ≤ a+1 by linarith) ht
  rw [show 1/(4*(a+1)) = 1/(2*(a+1))/2 by field_simp; norm_num]
  dsimp only
  rw [h3,hR]
  linarith only [hl,(leg_excess hg t).1]

variable (r : Design) {s Λ : ℝ}

theorem designGeometry (hs : r.smin ≤ s) (hΛ : s^3 ≤ Λ) :
    0 < 1/r.uL ∧ 25000 ≤ r.gap*Λ ∧ (0.318/s^2)^2 ≤ 0.0001 ∧
    r.gap*Λ + 1 ≤ 0.001*((0.318/s^2)^2*(r.cB*Λ*s^6*Real.log s)) := by
  obtain ⟨_,_,_,_,_,_,_,hcB,_,_,_,hm⟩ := r.positive
  have hmin := hm.trans hs
  have hs0 : 0 < s := by linarith
  have hΛ' : (10:ℝ)^15 ≤ Λ := by
    exact le_trans (by norm_num : (10:ℝ)^15 ≤ (10^5)^3)
      ((pow_le_pow_left₀ (by norm_num) hmin 3).trans hΛ)
  have hΛ0 : 0 < Λ := by linarith
  have hg : 1 ≤ r.gap := by cases r <;> norm_num [Design.gap,Design.lambdaR,Design.chi]
  have hlog : 1 ≤ Real.log s := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h
    have h' := Real.log_le_log (by norm_num) (show (2:ℝ)^2 ≤ s by linarith)
    rw [Real.log_pow] at h'
    norm_num at h'
    linarith
  have hms : 0 < r.smin := by linarith
  refine ⟨by cases r <;> norm_num [Design.uL], ?_, ?_, ?_⟩
  · linarith only [hΛ',mul_le_mul_of_nonneg_right hg hΛ0.le]
  · obtain ⟨hp,ht⟩ := r.time_bound hs
    exact (pow_le_pow_left₀ hp.le ht 2).trans (by norm_num)
  · have h := r.overhead_margins.2.1
    have h1 := mul_lt_mul_of_pos_right h hΛ0
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hms.le hs 2)
      (show 0 ≤ 0.001*0.318^2*r.cB*Λ by positivity)
    have h3 := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ 0.001*0.318^2*r.cB*Λ*s^2 by positivity)
    have h4 := r.delta (n := 1) (Λ := Λ) hs0
    rw [one_mul, one_mul] at h4
    rw [h4]
    linarith only [hΛ',h1,h2,h3,mul_le_mul_of_nonneg_right hg hΛ0.le]

theorem designWidths (hs : r.smin ≤ s) (hΛ : s^3 ≤ Λ) :
    let t := 0.318/s^2
    let u := sites (Support.layout (1/r.uL) (r.gap*Λ) t)
    r.left*t^2 ≤ Flat.width {u 0,u 2,u 3} - dist (u 0) (u 3) ∧
    Flat.width (fullSites u) - dist (u 0) (u 3) ≤ r.right*t^2 := by
  obtain ⟨ha,hg,ht,_⟩ := designGeometry r hs hΛ
  have hg' : 0 < r.gap*Λ := by linarith
  have hl : r.left = 1/(4*(1/r.uL+1)) - 0.00001 := by cases r <;> norm_num [Design.left, Design.uL]
  have hr : r.right = 1/(4*(1/r.uL)) + 0.00001 := by cases r <;> norm_num [Design.right, Design.uL]
  rw [hl,hr]
  exact ⟨threeExcess ha hg' ht,fullExcess ha hg⟩

#print axioms excessLower
#print axioms fullExcess
#print axioms threeExcess
#print axioms designGeometry
#print axioms designWidths

end WittABC.StackPrice
