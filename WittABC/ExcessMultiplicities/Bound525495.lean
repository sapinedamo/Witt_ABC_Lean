import WittABC.ExcessMultiplicities.PrimeRows
import WittABC.ExcessMultiplicities.Restricted
import WittABC.ExcessMultiplicities.Nonzero
import WittABC.Project11.HeightCost
import WittABC.Project11.Derivative

/-! Height §9.2. Apply the two-stage criterion to the reduced system.
The local input at this stage is independent of the integer triple. -/
noncomputable section
namespace WittABC.Excess
open Arithmetic Arithmetic.RationalAbc Arithmetic.WittCoordinateVanishing
open Project11 Height

theorem exclusion {r D m d N κ k : ℕ} (source : Uniform)
    (hmem : PrimePlaceCarrierCondition_3) (cert : SpacePtsConditionCondition r m d N κ)
    (hm : 1 ≤ m) (hd : 2*d ≤ N) (hsize : minSize r N κ ≤ k)
    (ha : 3*(r-D)+5 ≤ k) (hn : m+1 ≤ k) (hr : r^2+1 ≤ k)
    (hrn : r*N ≤ k) (hkκ : 3*κ+2 ≤ k) (t : Triple)
    (hb : ((Project11.budget (3*(r-D)+5) 2 (m+1) k + 2 : ℕ) : ℝ) ≤ t.H) :
    ¬ ReducedRows t r D d (m+1) k N κ := by
  rintro ⟨z,h0,h1⟩
  have hpos := Nat.cast_nonneg (α := ℝ) (Project11.budget (3*(r-D)+5) 2 (m+1) k)
  push_cast at hb
  have hh : 0 < t.H := by linarith
  have hJ : (Project11.budget (3*(r-D)+5) 2 (m+1) k : ℝ) ≤ 4*t.H := by linarith
  have ok := z.valid hh hd hr hrn hkκ h0 h1
  obtain ⟨p,hp,havoid,hp',vanish⟩ := (z.system d (m+1) N κ).prime source z.card_var.le
    (by rw [Fintype.card_fin]; omega) (by rw [z.card_col]; omega) (by omega) ha
    (Nat.succ_pos m) hn (by omega) hJ ok
  exact z.nonzero havoid (vanish _ (z.restricted_membership hmem cert hm hd hsize hp'))

private theorem cast_budget {b J : ℕ} (h : Fits (b+2) J) :
    2 ≤ ((b+2 : ℕ) : ℝ) ∧ ((b+2 : ℕ) : ℝ) ≤ 2^J := by
  unfold Fits at h
  exact ⟨by exact_mod_cast (show 2 ≤ b+2 by omega), by exact_mod_cast h⟩

namespace H16Bound
open Project11.H16

private theorem from_certificate (source : Uniform) (hmem : PrimePlaceCarrierCondition_3)
    {κ : ℕ} (cert : SpacePtsConditionCondition rowH16.r m rowH16.d rowH16.N κ)
    (h : Fits (Project11.budget (3*(rowH16.r-rowH16.deleted)+5) 2 (m+1)
      (minSize rowH16.r rowH16.N κ) + 2) J)
    (t : Triple) (hd : t.rad ^ 42 ≤ t.c ^ 41) : (t.c : ℝ) < tower 3 525.495 := by
  have ⟨hk,ha,hn,hr,hrn,hkκ⟩ := size_lower κ
  have ⟨hb,hcost⟩ := cast_budget h
  refine cutoff525495 (κ := κ) hk hb hcost ?_ t hd
  intro z _ hz
  exact exclusion source hmem cert (by decide +kernel) (by decide +kernel)
    le_rfl ha hn hr hrn hkκ z hz

theorem height525495 (source : Uniform) (hmem : PrimePlaceCarrierCondition_3)
    (elim : MvPolynomialCertIsHomogeneousData) (graded : Graded) (lift : Lift)
    (dep : DepDerivative) (pos : NonnegativeDegree) (jet : JetDerivative)
    (order : Arithmetic.ChartVanishingPolynomial.PrimeCharPCondition_78)
    (forms : SharpForms rowH16.r m rowH16.d rowH16.N) (t : Triple)
    (hd : t.rad ^ 42 ≤ t.c ^ 41) : (t.c : ℝ) < tower 3 525.495 :=
  from_certificate source hmem
    (certificate elim graded lift (by decide +kernel : 1 ≤ rowH16.N) (localForms dep pos jet order forms))
    Project11.H16.cost t hd

#print axioms exclusion
#print axioms height525495
end H16Bound
end WittABC.Excess
