import WittABC.Project11.LaurentExp

/-! Scalar monomials with a nonnegative frequency, evaluated on either orientation. -/
noncomputable section
namespace WittABC.Project11.Laurent
open Finset Real MeasureTheory
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

structure Term where
  neg : Bool
  num : ℕ
  den : ℕ
  z : ℤ
  k : ℕ

def Term.mag (t : Term) (v : ℝ) : ℝ :=
  ((t.num:ℝ) / (t.den:ℝ)) * exp (val t.z - (t.k:ℝ)*v)
def Term.eval (t : Term) (v : ℝ) : ℝ :=
  if t.neg then -t.mag v else t.mag v
def total (L : List Term) (v : ℝ) := (L.map (fun t => t.eval v)).sum

end WittABC.Project11.Laurent
