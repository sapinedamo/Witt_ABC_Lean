import WittABC.Project11.MeshIntegralBasic
import WittABC.Project11.ShapeH16

/-!
# Tail and rank credit in the finite mesh

Height, prop:alt-square and cor:alt-mesh. The correction is identically
zero beyond 3, allowing a global bound independent of exp(x). The
credit is extended constantly to the left of its active interval.
-/
noncomputable section
namespace WittABC.Project11.MeshIntegral
open WittABC.H16 Signed Real
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

private theorem correction_clip (y : ℝ) : correction (min y 3) = correction y := by
  by_cases h : y ≤ 3
  · rw [min_eq_left h]
  have hy : y-0.499*y^2 ≤ 0 := by nlinarith
  rw [min_eq_right (le_of_not_ge h),correction,correction,max_eq_right hy]
  norm_num

private theorem correction_span : Span (fun x => correction (exp (-2.754-x))) 8 13 := by
  let y (x : ℝ) := min (exp (-2.754-x)) 3
  have hm : Antitone y := fun _ _ h => min_le_min (exp_le_exp.mpr (by linarith)) le_rfl
  have hb (x : ℝ) : 0 ≤ y x ∧ y x ≤ 3 :=
    ⟨le_min (exp_pos _).le (by norm_num), min_le_right _ _⟩
  have hy : Span y 3 3 := (Span.of_anti hm hb).mono (by norm_num) (by norm_num)
  have hz := (Span.const 1.002).mul (hy.sub ((Span.const 0.499).mul (hy.mul hy))).positive
  have he : (fun x => correction (exp (-2.754-x))) =
      (fun x => 1.002 * max (y x - 0.499*(y x*y x)) 0) := by
    funext x
    rw [← correction_clip]
    simp only [correction, y, sq]
  rw [he]
  exact hz.mono (by norm_num) (by norm_num)

theorem span_upper {s : ℕ} (hs : 100 ≤ s) (ha : Span A 1 1) : Span (upper s) 2 2 := by
  have hs' : (100:ℝ) ≤ s := by exact_mod_cast hs
  have hu : |(s:ℝ)⁻¹| ≤ 1/100 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (s:ℝ)⁻¹), ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hs'
  have hm := (Span.const (s:ℝ)⁻¹).mono hu le_rfl
  have he := ha.mul ((Span.const 1).add (correction_span.mul hm))
  unfold upper
  simp only [div_eq_mul_inv]
  exact he.mono (by norm_num) (by norm_num)

private def shift (x : ℝ) := 1.1751 + max 0.968 x

private theorem shift_lower (x : ℝ) : 2 ≤ shift x := by
  unfold shift
  linarith only [le_max_left (0.968:ℝ) x]

private theorem shift_mono : Monotone shift :=
  fun _ _ h => add_le_add le_rfl (max_le_max le_rfl h)

private theorem span_first : Span (fun x => exp (-2*shift x)) 1 1 := by
  have hm : Antitone (fun x => exp (-2*shift x)) := by
    intro x y h
    exact exp_le_exp.mpr (by linarith only [shift_mono h])
  have hb (x : ℝ) : 0 ≤ exp (-2*shift x) ∧ exp (-2*shift x) ≤ 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith only [shift_lower x])⟩
  exact (Span.of_anti hm hb).mono (by norm_num) (by norm_num)

private theorem span_second : Span (fun x => 1-(11495/221)*exp (-4*shift x)) 1 1 := by
  have hm : Monotone (fun x => 1-(11495/221)*exp (-4*shift x)) := by
    intro x y h
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [shift_mono h])) (by norm_num))
  have hb (x : ℝ) : 0 ≤ 1-(11495/221)*exp (-4*shift x) ∧
      1-(11495/221)*exp (-4*shift x) ≤ 1 := by
    have h : exp (-4*shift x) ≤ 0.01 :=
      (exp_le_exp.mpr (by linarith only [shift_lower x])).trans ShapeH16.exp_eight
    constructor <;> linarith only [h,exp_pos (-4*shift x)]
  exact (Span.of_mono hm hb).mono (by norm_num) (by norm_num)

def credit (R x : ℝ) := gain R (max 0.968 x)

theorem credit_eq (R : ℝ) {x : ℝ} (hx : 0.968 ≤ x) : credit R x = gain R x := by
  rw [credit,max_eq_right hx]

theorem span_credit {R : ℝ} (hl : 0 ≤ R) (hr : R ≤ 1) : Span (credit R) 2 6 := by
  let c := (15548897/11534336)*(0.99999*R-0.000062)
  have hc : |c| ≤ 2 := by unfold c; rw [abs_le]; constructor <;> linarith
  have ht := ((Span.const c).mono hc le_rfl).mul (span_first.mul span_second)
  have hs := Span.switch (fun x : ℝ => x ≤ 4.754) (fun _ _ h he => h.trans he) ht (Span.const 0)
  have he : credit R = (fun x => if x ≤ 4.754 then
      c * (exp (-2*shift x) * (1-(11495/221)*exp (-4*shift x))) else 0) := by
    funext x
    unfold credit gain
    simp only [max_le_iff,show (0.968:ℝ) ≤ 4.754 by norm_num,true_and]
    rfl
  rw [he]
  exact hs.mono (by norm_num) (by norm_num)

#print axioms span_upper
#print axioms credit_eq
#print axioms span_credit
end WittABC.Project11.MeshIntegral
