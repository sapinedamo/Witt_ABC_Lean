import WittABC.H16.Entry
import WittABC.H16.Point

/-! Transport §6. The actual triple pays for the first archimedean
probe by the three pairwise coprime finite-place divisors. -/
noncomputable section
namespace WittABC.H16
open Real OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.ABC.Rational.Probes
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Classical OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxHeartbeats 2000000

variable (t : Upstream.Ordered) {T : ℕ}

theorem divisor_gain (hh : limit ≤ t.H) (ht : t.R ≤ (1-1/42)*t.H) (hT : digits^2 ≤ T) :
    ((unitCost t+3)*(allowance t 0+2))*T ≤
      (∑ i,log (divBlock t T i)) - 1/(len:ℝ)*(T*t.H) := by
  have hsec : t.H ≤ log t.b + 1 := by
    have hb : (0:ℝ) < t.b := by exact_mod_cast t.bpos
    have h : (t.c:ℝ) ≤ 2*t.b := by exact_mod_cast (show t.c ≤ 2*t.b by
      have := t.ab; have := t.add; omega)
    have hu := log_le_log (Nat.cast_pos.mpr t.cpos) h
    rw [log_mul (by norm_num) hb.ne'] at hu
    unfold OAI.NumberTheory.ABC.Rational.Triple.H
    linarith [log_two_lt_d9]
  have hl : (10:ℝ)^40 ≤ len := by exact_mod_cast len_ge
  have hs : 1/(len:ℝ) ≤ 0.000000001 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hH : 10^12 ≤ t.H := by linarith [scale_slack t hh,(costs_small t).1]
  have hrec : (unitCost t+3)*(allowance t 0+2) + 1/(len:ℝ)*t.H ≤
      0.494131899*(log t.a + log t.b + t.H) - 0.49414124*totalCost t := by
    linarith only [first_cost t hh,deficitCost t ht,hsec,hH,
      mul_le_mul_of_nonneg_right hs t.H_pos.le]
  have hd := Finset.sum_le_sum (s:=Finset.univ) fun i _ => divisor_log t T hT i
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at hd
  have hu : ∑ i, log (t.val i) = log t.a + log t.b + t.H := by rw [Fin.sum_univ_three]; rfl
  rw [hu] at hd
  unfold totalCost at hrec
  linarith only [hd,mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg T : (0:ℝ) ≤ T)]

theorem order_pos (hT : digits^2 ≤ T) : 0 < T := by
  have hp : 0 < digits := by have := digits_large.1; omega
  exact (pow_pos hp 2).trans_le hT

theorem probe_upper (hh : limit ≤ t.H) (hT : digits^2 ≤ T)
    {z : Coord (widths t) → ℤ} (hz : ∀ j, |(z j : ℝ)| ≤ exp (unitCost t)+1)
    (i : Fin 3) (r : Rows t T) (c : Cols t T) :
    |(probe t T z i r c:ℝ)| ≤ exp (3*(T*t.H)) := by
  apply (entryBound t T (order_pos hT) (unitPos t).le hz i r c).trans
  apply exp_le_exp.mpr
  have h : (unitCost t+3)*(allowance t i+2) ≤ 3*t.H := by
    linarith only [mul_le_mul_of_nonneg_left (allowance_max t i)
      (show 0 ≤ unitCost t+3 by linarith [unitPos t]),recoverHeight t,scale_slack t hh,digitPos]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg T : (0:ℝ) ≤ T)]

theorem probe_saves (hh : limit ≤ t.H) (ht : t.R ≤ (1-1/42)*t.H) (hT : digits^2 ≤ T)
    {z : Coord (widths t) → ℤ}
    (he : ∀ i x, eval z ((digitForm t).g i x) = ((factor t i).g x : ℤ))
    (hz : ∀ j, |(z j : ℝ)| ≤ exp (unitCost t)+1) :
    Saving (1/(len:ℝ)*(T*t.H)) (probe t T z) := by
  refine ⟨divBlock t T,fun i => ?_,divisor_pairs t T,probe_dvd t T he,fun r c => ?_⟩
  · exact Finset.prod_pos fun x _ => pow_pos ((factor t i).pos x) _
  · exact (entryBound t T (order_pos hT) (unitPos t).le hz 0 r c).trans
      (exp_le_exp.mpr (divisor_gain t hh ht hT))

end WittABC.H16
