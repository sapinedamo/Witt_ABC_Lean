import WittABC.Project11.Cost

/-!
Campana §3.4, one row and two Witt slots. After adjoining the variables
of Project 11 the three dimensions are 23, 24 and 25. For each row we
round the complete power V and the complete inner base of logSqrtLog.
This avoids multiplying the rounding errors in X by 36c+30 and 64.
The outer exponents are handled symbolically.
-/

namespace WittABC.Campana.Refined
open Project11 Arithmetic Arithmetic.AbcPolynomialMethod

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1000000

def inner (a k : ℕ) : ℕ :=
  let c := 5*a
  128 * 2^3 * sqrtLog (c*2)^2 * (c*2)^4 * (arithmeticInProof_27 1 (1000*k^8))^4

def exponentBound (a k bv bys : ℕ) : ℕ :=
  let c := 5*a
  let ba := 2 + c*(Nat.log 2 2+2)*2^2*sqrtLog (c*2)^2 + c*2*bys
  let bm := bv+1+2*ba
  let bl := (E.WidthExponentTheory.maxInProof_5 2 * 530) * (200*(7+3*bm)+800)
  let bf := bl+1+bv
  2*(14+8*bits k+(bf+1))+1

theorem groupedCost {a k bv bys : ℕ}
    (hv : Fits (RationalAbc.towerConstantsSize_2 a 1 2 (1000*k^8)) bv)
    (hy : Fits (inner a k) bys) :
    Fits (countedBudget a 1 2 k + 2) (exponentBound a k bv bys) := by
  let c := 5*a
  let z := sqrtLog (c*2)
  let j := c*(Nat.log 2 2+2)*2^2*z^2
  have ha := ((show Fits 4 2 from le_rfl).mul
    (show Fits (2^j) j from le_rfl)).mul (hy.pow (c*2))
  have hm := hv.inc.mul (ha.pow 2)
  have hl := ((((show Fits 100 7 by unfold Fits; decide).mul (hm.pow 3)).pow 200).mul
    ((show Fits 3 2 by unfold Fits; decide).pow 400)).pow (E.WidthExponentTheory.maxInProof_5 2*530)
  have hf := hl.inc.mul hv
  have hb := (((show Fits (10^4) 14 by unfold Fits; decide).mul
    ((Fits.bits k).pow 8)).mul hf.inc).pow 2
  exact hb.incTwo (by omega)

theorem cost334 : Fits (countedBudget 23 1 2 920 + 2) 4692244529668539 := by
  apply Fits.widen (groupedCost (bv := 374173) (bys := 5791) ?_ ?_)
  all_goals (try unfold Fits)
  all_goals decide +kernel

theorem cost245 : Fits (countedBudget 24 1 2 2447 + 2) 5466005557839101 := by
  apply Fits.widen (groupedCost (bv := 439438) (bys := 6514) ?_ ?_)
  all_goals (try unfold Fits)
  all_goals decide +kernel

theorem cost237 : Fits (countedBudget 25 1 2 9102 + 2) 6490117326692863 := by
  apply Fits.widen (groupedCost (bv := 526303) (bys := 7484) ?_ ?_)
  all_goals (try unfold Fits)
  all_goals decide +kernel

#print axioms cost334
#print axioms cost245
#print axioms cost237
end WittABC.Campana.Refined
