import WittABC.Project11.ShapeSeries
import WittABC.Project11.ShapeNumbers
import WittABC.Project11.DistributionBounds

/-!
Height prop:alt-square and cor:alt-mesh. Verify the three signs required
by the signed finite comparison at every real value of v, including the
change of sign in the middle interval.
-/
noncomputable section
namespace WittABC.Project11.ShapeH16
open WittABC.H16 WittABC.Project11.Signed WittABC.Height Real
set_option maxHeartbeats 1600000

private theorem chi_bounds : 0.2255 ≤ chi 1 ∧ chi 1 ≤ 0.22551 := by
  convert exp_chi₁ using 2 <;> norm_num [chi,rowT]

private theorem psi_bounds : 0.22415 ≤ psi 1 ∧ psi 1 ≤ 0.22416 := by
  convert exp_psi₁ using 2 <;> norm_num [psi,rowT,rowEta]

private theorem ratio_secondary (v : ℝ) : ratio 1 (-v) = exp (-1.2866163+v) := by
  unfold ratio
  congr 1
  norm_num [rowD]

private theorem ratio_cap {v : ℝ} (hv : v ≤ 1.09179) : ratio 1 (-v) ≤ 0.824 := by
  rw [ratio_secondary]
  exact le_trans (exp_le_exp.mpr (by linarith : -1.2866163+v ≤ -0.1948263)) exp_end.2

private theorem upper_secondary {v Q : ℝ} (he : ratio 1 (-v) ≤ Q) (hQ : Q < 1) :
    loss 1 (-v) ≤ series 0.22551 0.22416 Q := by
  rw [loss_eq (he.trans_lt hQ)]
  exact series_mono (exp_pos _) (exp_pos _) (exp_pos _) chi_bounds.2 psi_bounds.2 he
    (by norm_num) (by norm_num) hQ

private theorem lower_secondary {v q : ℝ} (hv : v ≤ 1.09179) (hq : 0 < q)
    (he : q ≤ ratio 1 (-v)) :
    series 0.2255 0.22415 q ≤ loss 1 (-v) := by
  have hQ := (ratio_cap hv).trans_lt (by norm_num : (0.824:ℝ) < 1)
  rw [loss_eq hQ]
  exact series_mono (by norm_num) (by norm_num) hq chi_bounds.1 psi_bounds.1 he
    (chi_bounds.2.trans (by norm_num)) (psi_bounds.2.trans (by norm_num)) hQ

private theorem C_anti : Antitone C := by
  intro x y h
  unfold C A
  rw [exp_le_exp, neg_le_neg_iff, exp_le_exp]
  linarith

private theorem C_left : 0.8456 ≤ C 0.968 ∧ C 0.968 ≤ 0.8457 := by
  unfold C A
  rw [show (-2.754:ℝ) - -0.968 = -1.786 by norm_num]
  exact ⟨exp_outer_l.1.trans (exp_le_exp.mpr (neg_le_neg exp_inside.2)),
    (exp_le_exp.mpr (neg_le_neg exp_inside.1)).trans exp_outer_u.2⟩

theorem positive {v : ℝ} (hv : v ≤ 0.968) : 0 ≤ H v := by
  have he : ratio 1 (-v) ≤ 0.72716 := by
    rw [ratio_secondary]
    exact (exp_le_exp.mpr (by linarith : -1.2866163+v ≤ -0.3186163)).trans exp_left.2
  have h : series 0.22551 0.22416 0.72716 ≤ 0.422 := by norm_num [series,tail,quintic]
  unfold H
  linarith only [C_left.1.trans (C_anti hv), (upper_secondary he (by norm_num)).trans h]

theorem middle_small {v : ℝ} (hl : 0.968 ≤ v) (hr : v ≤ 1.09179) : H v ≤ 0.003 := by
  have he : 0.72715 ≤ ratio 1 (-v) := by
    rw [ratio_secondary]
    exact exp_left.1.trans (exp_le_exp.mpr (by linarith))
  have h : 0.4214 ≤ series 0.2255 0.22415 0.72715 := by norm_num [series,tail,quintic]
  unfold H
  linarith only [(C_anti hl).trans C_left.2, h.trans (lower_secondary hr (by norm_num) he)]

theorem middle_negative {v : ℝ} (hl : 0.969 ≤ v) (hr : v ≤ 1.09179) : H v ≤ 0 := by
  have he : 0.72788 ≤ ratio 1 (-v) := by
    rw [ratio_secondary]
    exact exp_right.1.trans (exp_le_exp.mpr (by linarith))
  have hl' : 0.968 ≤ v := by linarith
  have h : 0.423 ≤ series 0.2255 0.22415 0.72788 := by norm_num [series,tail,quintic]
  unfold H
  linarith only [(C_anti hl').trans C_left.2, h.trans (lower_secondary hr (by norm_num) he)]

theorem middle_lower {v : ℝ} (hv : v ≤ 1.09179) : -1 ≤ H v := by
  have he : exp (-2.754 - -v) ≤ 0.20 :=
    (exp_le_exp.mpr (by linarith : -2.754 - -v ≤ -1.66)).trans exp_loose
  have hc : 0.8 ≤ C v := le_trans (by linarith) (add_one_le_exp (-exp (-2.754 - -v)))
  have h : series 0.22551 0.22416 0.824 ≤ 0.9 := by norm_num [series,tail,quintic]
  unfold H
  linarith only [hc, (upper_secondary (ratio_cap hv) (by norm_num)).trans h]

theorem primary_loss {v : ℝ} (hv : 0.968 ≤ v) : loss 0 v ≤ 0.004 := by
  have hq : ratio 0 v ≤ 0.112 := by
    apply le_trans _ ShapeH16.exp_zero
    rw [ratio, exp_le_exp]
    norm_num [rowD]
    linarith
  have ha : chi 0 ≤ 0.25 := by
    apply le_trans _ exp_quarter
    rw [chi, exp_le_exp]
    norm_num [rowT]
  have hb : psi 0 ≤ 0.25 := by
    apply le_trans _ exp_quarter
    rw [psi, exp_le_exp]
    norm_num [rowT,rowEta]
  rw [loss_eq (hq.trans_lt (by norm_num : (0.112:ℝ) < 1))]
  apply le_trans (series_mono (exp_pos _) (exp_pos _) (exp_pos _) ha hb hq
    le_rfl le_rfl (by norm_num))
  norm_num [series,tail,quintic]

theorem upper_middle {v : ℝ} (hv : 0.968 ≤ v) (s : ℕ) :
    upper s v ≤ A v + 0.027/s := by
  have hy : exp (-2.754-v) ≤ 0.026 :=
    (exp_le_exp.mpr (by linarith : -2.754-v ≤ -3.722)).trans exp_small
  have ha : A v ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)
  have hc : correction (exp (-2.754-v)) ≤ 0.027 := by
    have hu : max (exp (-2.754-v)-0.499*exp (-2.754-v)^2) 0 ≤ 0.026 :=
      max_le (by linarith [sq_nonneg (exp (-2.754-v))]) (by norm_num)
    unfold correction
    linarith
  have hn : 0 ≤ correction (exp (-2.754-v)) := mul_nonneg (by norm_num) (le_max_right _ _)
  rw [upper, mul_add, mul_one, ← mul_div_assoc]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left hn ha).trans hc) (Nat.cast_nonneg _))

theorem retained {R v : ℝ} (hR : 0.051671914 ≤ R) (hv : 0.968 ≤ v) : 0 ≤ gain R v := by
  unfold gain
  split
  · have he : exp (-4*(1.1751+v)) ≤ 0.01 :=
      (exp_le_exp.mpr (by linarith : -4*(1.1751+v) ≤ -8)).trans exp_eight
    unfold squareCredit
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (mul_nonneg
      (exp_pos _).le (by linarith))
  · exact le_rfl

theorem shape {R : ℝ} (hR : 0.051671914 ≤ R) (s : ℕ) (v : ℝ) : Shape R s v where
  positive _ hv := positive hv
  middle hl hr := ⟨middle_lower hr, upper_middle hl.le s,
    fun h => ⟨lt_of_not_ge (fun hn => (middle_negative hn hr).not_gt h),
      middle_small hl.le hr, primary_loss hl.le⟩⟩
  retained h := retained hR h.le

set_option maxRecDepth 4096 in
theorem scalar {p : ℕ} [Fact p.Prime] [NeZero rowH16.s] (hr : rowH16.r < p)
    {R : ℝ} (hR : 0.051671914 ≤ R) :
    let s := rowH16.s
    let N := rowH16.N * p^(s-1) / 3
    (∀ k ≤ N, 0.968 < centre s N k → gain R (centre s N k) ≤ mass p s N k) →
    Scalar p s N R := by
  intro s N h
  exact Distribution.scalar hr R (fun k _ => shape hR _ _) h

#print axioms positive
#print axioms middle_small
#print axioms middle_negative
#print axioms middle_lower
#print axioms primary_loss
#print axioms upper_middle
#print axioms retained
#print axioms shape
#print axioms scalar
end WittABC.Project11.ShapeH16
