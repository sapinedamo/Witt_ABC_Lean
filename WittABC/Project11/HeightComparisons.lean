import WittABC.Project11.HeightMaximum
import WittABC.Project11.ComparisonH16

/-! The three original comparison obligations, with the original rounded
credit at the mesh. The unrounded combined integral provides extra slack. -/
noncomputable section
namespace WittABC.Project11
open WittABC.H16 WittABC.Height Signed Real
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace Laurent

theorem integral_fine_h16 :
    0.0000062 ≤ ∫ v in -scale rowH16.s..scale rowH16.s, floorAt 0.051671914 rowH16.s v := by
  have hx := checked (by decide) fine_left
  have hy := checked (by decide) fine_middle
  have hz := checked (by decide) fine_negative
  have hc := checked (by decide) fine_positive
  simp_rw [total_lhs,total_rhs] at hx
  simp_rw [total_mid,total_rhs] at hy
  simp_rw [total_minusTau,total_tau,neg_mul] at hz
  rw [intervalIntegral.integral_neg] at hz
  simp_rw [total_posTail,total_tau] at hc
  have hl : 5.5 ≤ scale rowH16.s :=
    le_trans (by norm_num : (5.5:ℝ) ≤ 108.1123686436) mesh_h16.2.2.2.1
  have h := combined_fine
    (by convert hx using 1 <;> norm_num [val,Q])
    (by convert hy using 1 <;> norm_num [val,Q])
    (by apply le_of_neg_le_neg; convert hz using 1 <;> norm_num [val,Q])
    (by convert hc using 1 <;> norm_num [val,Q])
  exact MeshIntegral.integral_fine mesh_h16.1 hl h (tail_integral hl)

end Laurent

namespace Signed

theorem enclosures_h16 {p : ℕ} [Fact p.Prime] [NeZero rowH16.s] (hr : rowH16.r < p) :
    Enclosures p rowH16.s (degree p / 3) := by
  refine ⟨1.294900091, -0.041574926, 1.253619191, 0.051671914, 0.004314192,
    le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, Joint.scalar hr, ?_⟩
  have hb : 0 < bed rowH16.s (degree p / 3) := (mesh_losses hr).2.1
  apply MeshIntegral.floor_comparison (by norm_num) (by norm_num) (by decide +kernel) hb
  apply le_trans _ Laurent.integral_fine_h16
  exact le_trans (sub_le_self _ (by positivity)) (by norm_num [squareCredit])

/-- Instantiate all three arguments of the earlier comparison theorem. -/
theorem original_comparisons :
    SharpForms rowH16.r (rowH16.s-1) rowH16.d rowH16.N := by
  letI : NeZero rowH16.s := ⟨by decide +kernel⟩
  apply sharpForms_of_comparisons
  · intro p hp _ i
    exact Adapted.concrete p rowH16.s _ _ i
  · intro p hp hr k _ _
    exact SquareH16.rank_h16 hr.1 _ k
  · intro p hp hr
    exact enclosures_h16 hr.1

#print axioms enclosures_h16
#print axioms original_comparisons
end Signed
end WittABC.Project11
