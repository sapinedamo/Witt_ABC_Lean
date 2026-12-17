import WittABC.Project11.MeshIntegralClose
import WittABC.Project11.JointMassH16
import WittABC.Project11.AdaptedDimension
import WittABC.Project11.SquareRank
import WittABC.Project11.InitialH16

/-! Height §6 and §9.2. Specialize the signed comparison to the H16
degree, the three actual coordinate charts and the prime field closure.
The sole input below is one definite integral of the explicit floor. -/
noncomputable section
namespace WittABC.Project11
open WittABC.Height WittABC.H16 Signed ArithmeticProofFramework.ResidueGeometry
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

theorem sharp_from_integral
    (hi : 0.000002 ≤ ∫ v in -scale rowH16.s..scale rowH16.s, floorAt 0.051671914 rowH16.s v) :
    SharpForms rowH16.r (rowH16.s-1) rowH16.d rowH16.N := by
  let _ : NeZero rowH16.s := ⟨by decide +kernel⟩
  apply InitialH16.sharpForms_of_estimated
  intro p inst hr _
  have hb : 0 < bed rowH16.s (rowH16.N * p^(rowH16.s-1) / 3) := (mesh_losses hr).2.1
  have hm := from_rank hb (Joint.scalar hr)
    (fun k _ _ => SquareH16.rank_h16 hr (PrimeFieldClosure p) k)
  exact MeshIntegral.estimated_from_integral _ (by decide +kernel) credit_degree
    (Adapted.concrete p rowH16.s _ (PrimeFieldClosure p)) hm hi

#print axioms sharp_from_integral
end WittABC.Project11
