import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import WittABC.Campana.IntegerBounds
import WittABC.ExplicitConstants.Height

/-! Project 11, readable edition 91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14.
Extracted definitions with original names for export composition.
See Vendor/Project11 for license and notice. -/

namespace ExplicitBounds
-- AbcPolynomialMethod/MultiPrimeLifting/CastOfNatExpLog.lean
def maxInProof_18 (M n : ℕ) : ℕ := max (max n 10) M
end ExplicitBounds

namespace Arithmetic.E.WidthExponentTheory
-- ResidueGeometry/ResidueBoundAssembly/DisjointUnion.lean
def maxInProof_5 (n : ℕ) : ℕ := 84 * n + 94 + ExplicitBounds.maxInProof_18 2000 n
end Arithmetic.E.WidthExponentTheory

namespace Arithmetic.RationalAbc
-- AbcPolynomialMethod/AbcOverRationals/TripleLogb.lean
def towerConstantsSize_2 (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def arithmeticInProof_16 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2
end Arithmetic.RationalAbc

namespace Arithmetic.RationalAbc
-- AbcPolynomialMethod/AbcOverRationals/EncodingVar.lean
def minSize (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2
end Arithmetic.RationalAbc

namespace Arithmetic.AbcPolynomialMethod
-- AbcPolynomialMethod/TowerConstants/DepthCondition.lean
def sqrtLog (b : ℕ) : ℕ := 2 * Nat.sqrt (Nat.log 2 (6 * b) + 1) + 3
def logSqrtLog (c n E : ℕ) : ℕ := 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * sqrtLog (c * n) ^ 2) *
  (128 * n ^ 3 * sqrtLog (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n)
def constantFamilyComparisonConstant_2 (L : ℕ → ℕ → ℕ) (c n E k : ℕ) : ℕ := L n ((k + 1) * logSqrtLog c n E ^ 2)
def arithmeticInProof_27 (s k : ℕ) : ℕ := (2 * k + 2) ^ (4 * s + 12)
def towerConstantsSize_3 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a) n (arithmeticInProof_27 s k) (RationalAbc.towerConstantsSize_2 a s n k) + 1) * RationalAbc.towerConstantsSize_2 a s n k
def towerConstantsSize (L : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := RationalAbc.arithmeticInProof_16 (towerConstantsSize_3 (constantFamilyComparisonConstant_2 L))
end Arithmetic.AbcPolynomialMethod

namespace Arithmetic.AbcPolynomialMethod
-- AbcPolynomialMethod/TowerConstants/AbcStatementTowerCondition.lean
def arithmeticInProof_7 (n m : ℕ) : ℕ := ((100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2)) ^ (E.WidthExponentTheory.maxInProof_5 n * 530)
end Arithmetic.AbcPolynomialMethod

namespace WittABC.Project11
open Arithmetic Arithmetic.AbcPolynomialMethod

abbrev budget := towerConstantsSize arithmeticInProof_7
def Fits (x b : ℕ) := x ≤ 2^b

namespace Fits
variable {x y b c : ℕ}

theorem mul (h : Fits x b) (g : Fits y c) : Fits (x*y) (b+c) := by
  unfold Fits
  rw [Nat.pow_add]
  exact Nat.mul_le_mul h g

theorem pow (h : Fits x b) (n : ℕ) : Fits (x^n) (n*b) := by
  unfold Fits
  rw [Nat.mul_comm n, Nat.pow_mul]
  exact Nat.pow_le_pow_left h _

theorem add (h : Fits x b) (g : Fits y c) : Fits (x+y) (max b c+1) := by
  have hx : x ≤ 2^(max b c) := Nat.le_trans h (Nat.pow_le_pow_right (by decide) (le_max_left ..))
  have hy : y ≤ 2^(max b c) := Nat.le_trans g (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  unfold Fits
  rw [Nat.pow_succ]
  omega

theorem inc (h : Fits x b) : Fits (x+1) (b+1) := by
  simpa using h.add (show Fits 1 0 from le_refl 1)

theorem incTwo (h : Fits x b) (hb : 1 ≤ b) : Fits (x+2) (b+1) := by
  simpa only [max_eq_left hb] using h.add (show Fits 2 1 from le_rfl)

theorem widen (h : Fits x b) (hb : b ≤ c) : Fits x c :=
  Nat.le_trans h (Nat.pow_le_pow_right (by decide) hb)

theorem bits (n : ℕ) : Fits n (n.log2+1) := by
  unfold Fits
  by_cases hp : n = 0
  · subst n; exact Nat.zero_le _
  exact ((Nat.log2_lt hp).mp (by omega)).le

end Fits

/-- The argument of the pairwise criterion before the outer integer reduction. -/
abbrev pairBudget := towerConstantsSize_3 (constantFamilyComparisonConstant_2 arithmeticInProof_7)

/-- Here a is a bound on the enlarged carriers. -/
def countedBudget (a s n k : ℕ) : ℕ :=
  (10^4 * k^8 * (pairBudget a s n (1000*k^8) + 1))^2

def countedExponent (a s n bk bx : ℕ) : ℕ :=
  let c := (2*s+3)*a
  let z := sqrtLog (c*n)
  let bu := (4*s+12)*bx
  let bv := ((4*s+14)*(c*n)+10*(s+2))*bx
  let ba := 2 + c*(Nat.log 2 n+2)*n^2*z^2 +
    c*n*(7+3*(n.log2+1)+2*(z.log2+1)+4*((c*n).log2+1)+4*bu)
  let bm := bv+1+2*ba
  let bl := (E.WidthExponentTheory.maxInProof_5 n * 530) * (200*(7+3*bm)+100*n^2*2)
  let bf := bl+1+bv
  2*(14+8*bk+(bf+1))+1

set_option maxHeartbeats 1000000
theorem countedCost {a s n k bk bx : ℕ} (hk : Fits k bk)
    (hx : Fits (2 * (1000 * k^8) + 2) bx) :
    Fits (countedBudget a s n k + 2) (countedExponent a s n bk bx) := by
  let c := (2*s+3)*a
  let z := sqrtLog (c*n)
  have hu := hx.pow (4*s+12)
  have hv := hx.pow ((4*s+14)*(c*n)+10*(s+2))
  have h0 := (show Fits 4 2 from le_rfl).mul
    (show Fits (2^(c*(Nat.log 2 n+2)*n^2*z^2)) (c*(Nat.log 2 n+2)*n^2*z^2) from le_rfl)
  have h1 := ((((show Fits 128 7 from le_rfl).mul ((Fits.bits n).pow 3)).mul
    ((Fits.bits z).pow 2)).mul ((Fits.bits (c*n)).pow 4)).mul (hu.pow 4)
  have ha := h0.mul (h1.pow (c*n))
  have hm := hv.inc.mul (ha.pow 2)
  have hl := ((((show Fits 100 7 by unfold Fits; decide).mul (hm.pow 3)).pow 200).mul
    ((show Fits 3 2 by unfold Fits; decide).pow (100*n^2))).pow (E.WidthExponentTheory.maxInProof_5 n*530)
  have hf := hl.inc.mul hv
  have hb := (((show Fits (10^4) 14 by unfold Fits; decide).mul (hk.pow 8)).mul hf.inc).pow 2
  exact hb.incTwo (by omega)

def exponent (a s n bk bx : ℕ) : ℕ :=
  countedExponent ((4*s+2)*a) s n bk bx

theorem cost_bound {a s n k bk bx : ℕ} (hk : Fits k bk)
    (hx : Fits (2 * (1000 * k^8) + 2) bx) : Fits (budget a s n k + 2) (exponent a s n bk bx) :=
  countedCost (a := (4*s+2)*a) hk hx

theorem campanaCost : Fits (budget 10 1 2 930 + 2) (Campana.heightExponent 10 930) := by
  have he : Campana.heightExponent 10 930 = exponent 10 1 2 10 90 := by decide +kernel
  rw [he]
  exact cost_bound (by unfold Fits; decide) (by unfold Fits; decide)

#print axioms countedCost
#print axioms cost_bound
#print axioms campanaCost
end WittABC.Project11
