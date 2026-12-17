import WittABC.Project11.MeshIntegralBasic
import WittABC.Project11.ShapeH16

/-!
# Variation bounds for the two H16 loss functions

Height, prop:alt-square. Restrict the geometric denominators to the
active interval by clamping the argument. This extension never changes
a value of the piecewise function on its corresponding branch.
-/
noncomputable section
namespace WittABC.Project11.MeshIntegral
open WittABC.H16 Signed ShapeH16 Real
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem span_A : Span A 1 1 := by
  have hm : Monotone A := by
    intro x y h
    unfold A
    rw [exp_le_exp, neg_le_neg_iff, exp_le_exp]
    linarith
  have hb (x : ℝ) : 0 ≤ A x ∧ A x ≤ 1 :=
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)⟩
  exact (Span.of_mono hm hb).mono (by norm_num) (by norm_num)

def clip (x : ℝ) := max (-1.0358) (min 1.09179 x)

theorem clip_eq {x : ℝ} (hx : -1.0358 ≤ x) (hy : x ≤ 1.09179) : clip x = x := by
  rw [clip, min_eq_right hy, max_eq_right hx]

private theorem clip_bounds (x : ℝ) : -1.0358 ≤ clip x ∧ clip x ≤ 1.09179 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clip_mono : Monotone clip :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

private theorem exp_min {x : ℝ} (hx : -4 ≤ x) : 0.01 ≤ exp x := by
  refine le_trans ?_ (exp_le_exp.mpr hx)
  rw [exp_neg, show (4:ℝ) = (4:ℕ)*(1:ℝ) by norm_num, exp_nat_mul, le_inv_comm₀
    (by norm_num) (by positivity)]
  have h : exp 1 ≤ 3 := by linarith only [exp_one_lt_d9]
  exact (pow_le_pow_left₀ (exp_pos _).le h 4).trans (by norm_num)

private theorem exp_range {x : ℝ} (hl : -4 ≤ x) (hu : x ≤ -1.46) :
    0.01 ≤ exp x ∧ exp x ≤ 0.25 :=
  ⟨exp_min hl, (exp_le_exp.mpr hu).trans exp_quarter⟩

private theorem params (j : Fin 3) :
    (0.01 ≤ chi j ∧ chi j ≤ 0.25) ∧ (0.01 ≤ psi j ∧ psi j ≤ 0.25) := by
  unfold chi psi
  constructor <;> apply exp_range <;> fin_cases j <;> norm_num [rowT,rowEta]

private theorem ratio_range {j : Fin 3} {x : ℝ} (hl : -4 ≤ -rowD 0 j-x)
    (hu : -rowD 0 j-x ≤ -0.1948263) :
    0.01 ≤ ratio j x ∧ ratio j x ≤ 0.824 :=
  ⟨exp_min hl,(exp_le_exp.mpr hu).trans exp_end.2⟩

private theorem loss_bound {j : Fin 3} {x : ℝ}
    (hx : 0.01 ≤ ratio j x ∧ ratio j x ≤ 0.824) : 0 ≤ loss j x ∧ loss j x ≤ 1 := by
  obtain ⟨ha,hb⟩ := params j
  rw [loss_eq (hx.2.trans_lt (by norm_num : (0.824:ℝ) < 1))]
  constructor
  · apply le_trans _ (series_mono (by norm_num) (by norm_num) (by norm_num)
      ha.1 hb.1 hx.1 ha.2 hb.2 (hx.2.trans_lt (by norm_num)))
    norm_num [series, tail, quintic]
  · apply le_trans (series_mono (exp_pos _) (exp_pos _) (exp_pos _)
      ha.2 hb.2 hx.2 le_rfl le_rfl (by norm_num)) _
    norm_num [series, tail, quintic]

private theorem loss_anti {j : Fin 3} {x y : ℝ}
    (hx : ratio j x ≤ 0.824) (h : x ≤ y) : loss j y ≤ loss j x := by
  have hr : ratio j y ≤ ratio j x := exp_le_exp.mpr (by linarith only [h])
  have hu := hx.trans_lt (by norm_num : (0.824:ℝ) < 1)
  rw [loss_eq hu, loss_eq (hr.trans_lt hu)]
  exact series_mono (exp_pos _) (exp_pos _) (exp_pos _) le_rfl le_rfl hr
    (params j).1.2 (params j).2.2 hu

private theorem ratio_d (x : ℝ) :
    0.01 ≤ ratio 0 (clip x) ∧ ratio 0 (clip x) ≤ 0.824 := by
  have h := clip_bounds x
  apply ratio_range <;> norm_num [rowD] <;> linarith

private theorem ratio_c (x : ℝ) :
    0.01 ≤ ratio 1 (-clip x) ∧ ratio 1 (-clip x) ≤ 0.824 := by
  have h := clip_bounds x
  apply ratio_range <;> norm_num [rowD] <;> linarith

theorem span_loss : Span (fun x => loss 0 (clip x)) 1 1 := by
  have hm : Antitone (fun x => loss 0 (clip x)) :=
    fun x _ h => loss_anti (ratio_d x).2 (clip_mono h)
  exact (Span.of_anti hm (fun x => loss_bound (ratio_d x))).mono (by norm_num) (by norm_num)

theorem span_H : Span (fun x => H (clip x)) 1 2 := by
  have hm : Antitone (fun x => H (clip x)) := by
    intro x y h
    have hc : C (clip y) ≤ C (clip x) := by
      unfold C A
      rw [exp_le_exp, neg_le_neg_iff, exp_le_exp]
      linarith only [clip_mono h]
    exact sub_le_sub hc (mul_le_mul_of_nonneg_left
      (loss_anti (ratio_c y).2 (neg_le_neg (clip_mono h))) (by norm_num))
  have hb (x : ℝ) : -1 ≤ H (clip x) ∧ H (clip x) ≤ 1 := by
    refine ⟨middle_lower (clip_bounds x).2,?_⟩
    exact (sub_le_self _ (mul_nonneg (by norm_num) (loss_bound (ratio_c x)).1)).trans
      (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le))
  exact (Span.of_anti hm hb).mono (by norm_num) (by norm_num)

#print axioms span_A
#print axioms clip_eq
#print axioms span_loss
#print axioms span_H
end WittABC.Project11.MeshIntegral
