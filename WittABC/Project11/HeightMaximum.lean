import WittABC.Project11.HeightClosed

/-! The exact maximum in Height §9.2 is equivalent to the integer implication.
The equality case is included in the height branch. -/
noncomputable section
namespace WittABC.Excess.H16Bound
open Arithmetic Arithmetic.RationalAbc Arithmetic.WittCoordinateVanishing
open Project11 Height Real

theorem maximum_iff (t : Triple) :
    ((t.c : ℝ) < max (tower 3 525.495) ((t.rad : ℝ) ^ (42/41 : ℝ))) ↔
    (t.rad ^ 42 ≤ t.c ^ 41 → (t.c : ℝ) < tower 3 525.495) := by
  constructor
  · intro h hd
    exact strictMaximum (t.integer42.mpr hd) h
  intro h
  rw [lt_max_iff]
  by_cases hd : t.rad ^ 42 ≤ t.c ^ 41
  · exact Or.inl (h hd)
  right
  rw [← log_lt_log_iff t.c_pos (rpow_pos_of_pos t.rad_pos _), log_rpow t.rad_pos]
  rw [← t.integer42] at hd
  unfold Triple.deficit Triple.W Triple.H at hd
  linarith

theorem heightMaximum (source : Uniform) (hmem : PrimePlaceCarrierCondition_3)
    (elim : MvPolynomialCertIsHomogeneousData) (graded : Graded) (lift : Lift)
    (dep : DepDerivative) (pos : NonnegativeDegree) (jet : JetDerivative)
    (order : Arithmetic.ChartVanishingPolynomial.PrimeCharPCondition_78) (t : Triple) :
    (t.c : ℝ) < max (tower 3 525.495) ((t.rad : ℝ) ^ (42/41 : ℝ)) :=
  (maximum_iff t).mpr (heightClosed source hmem elim graded lift dep pos jet order t)

#print axioms maximum_iff
#print axioms heightMaximum
end WittABC.Excess.H16Bound
