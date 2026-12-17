import WittABC.Project11.ShapeNumbers
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Height §6. Uniform finite Laurent expansions for the signed Gumbel
factors. The reflected factor is integrated separately beyond 5.5. -/
noncomputable section
namespace WittABC.Project11.Laurent
open Finset Real WittABC.Project11.Signed
set_option maxHeartbeats 1200000

def Tay (n : ℕ) (v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), ((-1:ℝ)^i / (i.factorial:ℝ)) * Real.exp ((i:ℝ)*(-2.754-v))

theorem Tay_eq (n : ℕ) (v : ℝ) :
    Tay n v = ∑ i ∈ range (n+1), (-exp (-2.754-v))^i / i.factorial := by
  unfold Tay
  apply sum_congr rfl
  intro i _
  rw [exp_nat_mul,neg_pow]
  ring

private theorem exp_tail {x : ℝ} {m : ℕ} (h : |x| / m.succ ≤ 1 / 2) :
    |exp x - ∑ i ∈ range m, x^i / i.factorial| ≤ |x|^m / m.factorial * 2 := by
  have hc : ‖(x:ℂ)‖ / m.succ ≤ 1 / 2 := by simpa using h
  convert Complex.exp_bound' hc using 1 <;> norm_cast

theorem Tay_bound {n : ℕ} {v u : ℝ} (h : exp (-2.754-v) ≤ u)
    (hu : u / (↑(n+1).succ : ℝ) ≤ 1/2) :
    |A v - Tay n v| ≤ u^(n+1) / (n+1).factorial * 2 := by
  rw [A,Tay_eq]
  have ht : |-exp (-2.754-v)| ≤ u := by rw [abs_neg, abs_of_pos (exp_pos _)]; exact h
  apply le_trans (exp_tail ((div_le_div_of_nonneg_right ht (by positivity)).trans hu))
  gcongr

private theorem exp_window : 15 ≤ exp 2.746 ∧ exp 2.746 ≤ 16 := by
  have hl := Real.sum_le_exp_of_nonneg (x := 0.6865) (by norm_num) 6
  have hh := Real.exp_bound' (x := 0.6865) (n := 6) (by norm_num) (by norm_num) (by decide)
  norm_num [sum_range_succ, Nat.factorial] at hl hh
  rw [show (2.746:ℝ) = (↑(4:ℕ):ℝ)*0.6865 by norm_num, exp_nat_mul]
  constructor
  · apply le_trans (b := (1.98:ℝ)^4) (by norm_num)
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [hl]) _
  · apply le_trans (b := (2:ℝ)^4) _ (by norm_num)
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [hh]) _

theorem Tay6 {v : ℝ} (hv : -1.09179 ≤ v) :
    |A v - Tay 6 v| ≤ 0.00000001 := by
  have h : exp (-2.754-v) ≤ 0.20 :=
    (exp_le_exp.mpr (by linarith only [hv])).trans ShapeH16.exp_loose
  apply (Tay_bound h (by norm_num)).trans
  norm_num [Nat.factorial]

theorem Tay60 {v : ℝ} (hv : -5.5 ≤ v) :
    |A v - Tay 60 v| ≤ 0.00000001 := by
  have h : exp (-2.754-v) ≤ 16 :=
    (exp_le_exp.mpr (by linarith only [hv])).trans exp_window.2
  apply (Tay_bound h (by norm_num)).trans
  norm_num [Nat.factorial]

private theorem exp_fifteen : exp (-15) / 15 ≤ 0.0000001 := by
  have h := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 3
  norm_num [sum_range_succ, Nat.factorial] at h
  have hh : (2.5:ℝ)^15 ≤ exp 15 := by
    rw [show (15:ℝ) = (↑(15:ℕ):ℝ)*1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [h]) _
  rw [exp_neg, div_le_iff₀ (by norm_num : (0:ℝ) < 15), inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [hh]

theorem tail_pointwise {t : ℝ} (ht : 5.5 ≤ t) :
    A (-t) ≤ exp 67.5 * exp (-15*t) := by
  have hy : 15 * (1+t-5.5) ≤ exp (-2.754 - -t) := by
    rw [show (-2.754 - -t) = 2.746 + (t-5.5) by ring,exp_add]
    apply mul_le_mul exp_window.1 _ (by linarith only [ht]) (exp_pos _).le
    linarith only [add_one_le_exp (t-5.5)]
  rw [A,← exp_add,exp_le_exp]
  linarith only [hy]

theorem tail_integral {x : ℝ} (hx : 5.5 ≤ x) :
    (∫ t in 5.5..x, A (-t)) ≤ 0.0000001 := by
  calc
    _ ≤ ∫ t in 5.5..x, exp 67.5 * exp (-15*t) := by
      apply intervalIntegral.integral_mono_on hx
        (Continuous.intervalIntegrable (by unfold A; fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      exact fun _ ht => tail_pointwise ht.1
    _ = exp (-15)/15 - exp 67.5 * exp (-15*x)/15 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left exp (by norm_num : (-15:ℝ) ≠ 0),
        smul_eq_mul, integral_exp,
        show exp (-15) = exp 67.5 * exp (-15*5.5) by rw [← exp_add]; norm_num]
      ring
    _ ≤ _ := (sub_le_self _ (by positivity)).trans exp_fifteen

#print axioms Tay_eq
#print axioms Tay_bound
#print axioms Tay6
#print axioms Tay60
#print axioms tail_pointwise
#print axioms tail_integral
end WittABC.Project11.Laurent
