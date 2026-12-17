import WittABC.Project11.SharpIntegration
import WittABC.Project11.LaurentIntegral
import WittABC.Project11.LaurentCertificate
import WittABC.Project11.LaurentApprox
import WittABC.ExcessMultiplicities.Bound525495

/-! Height §§5, 6, 9.2. Direct H16 construction and the radical bound.
All locally needed forms are constructed here. The nine arguments
of the interface to Project 11 are supplied by the checked proof export. -/
noncomputable section
namespace WittABC.Project11
open WittABC.H16 WittABC.Height Signed Real
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace Laurent

theorem checked {a b m : ℤ} {L K : List Term} (hab : a ≤ b)
    (h : m*(D:ℤ)^2 ≤ (Q:ℤ)*sums a b L K) :
    val m ≤ ∫ v in val a..val b, total L v * total K (-v) := by
  have he : (m:ℝ)*(D:ℝ)^2 ≤ (Q:ℝ)*(sums a b L K:ℝ) := by exact_mod_cast h
  have hp := qp
  have hd := dp
  change (m:ℝ) / Q ≤ _
  apply (div_le_iff₀ hp).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
  apply he.trans
  apply le_trans (mul_le_mul_of_nonneg_left (sums_le hab L K) hp.le)
  exact le_of_eq (by ring)

theorem integral_h16 :
    0.000002 ≤ ∫ v in -scale rowH16.s..scale rowH16.s, floorAt 0.051671914 rowH16.s v := by
  have hx := checked (by decide) left_check
  have hy := checked (by decide) middle_check
  have hz := checked (by decide) negative_check
  have hc := checked (by decide) positive_check
  simp_rw [total_lhs,total_rhs] at hx
  simp_rw [total_mid,total_rhs] at hy
  simp_rw [total_minusTau,total_tau,neg_mul] at hz
  rw [intervalIntegral.integral_neg] at hz
  simp_rw [total_posTail,total_tau] at hc
  have hl : 5.5 ≤ scale rowH16.s :=
    le_trans (by norm_num : (5.5:ℝ) ≤ 108.1123686436) mesh_h16.2.2.2.1
  obtain ⟨h1,h2,h3,h4⟩ := approx
    (by convert hx using 1 <;> norm_num [val,Q])
    (by convert hy using 1 <;> norm_num [val,Q])
    (by apply le_of_neg_le_neg; convert hz using 1 <;> norm_num [val,Q])
    (by convert hc using 1 <;> norm_num [val,Q])
  exact MeshIntegral.close mesh_h16.1 hl h1 h2 h3 h4 (tail_integral hl)

end Laurent

theorem sharpFormsH16 : SharpForms rowH16.r (rowH16.s-1) rowH16.d rowH16.N :=
  sharp_from_integral Laurent.integral_h16

#print axioms Laurent.integral_h16
#print axioms sharpFormsH16
end WittABC.Project11

namespace WittABC.Excess.H16Bound
open Arithmetic Arithmetic.RationalAbc Arithmetic.WittCoordinateVanishing
open Project11 Height

theorem heightClosed (source : Uniform) (hmem : PrimePlaceCarrierCondition_3)
    (elim : MvPolynomialCertIsHomogeneousData) (graded : Graded) (lift : Lift)
    (dep : DepDerivative) (pos : NonnegativeDegree) (jet : JetDerivative)
    (order : Arithmetic.ChartVanishingPolynomial.PrimeCharPCondition_78)
    (t : Triple) (hd : t.rad ^ 42 ≤ t.c ^ 41) : (t.c : ℝ) < tower 3 525.495 :=
  height525495 source hmem elim graded lift dep pos jet order sharpFormsH16 t hd

#print axioms heightClosed
end WittABC.Excess.H16Bound
