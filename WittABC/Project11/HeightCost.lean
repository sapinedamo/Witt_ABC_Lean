import WittABC.Project11.Binary
import Mathlib.Data.Nat.Factorial.Basic

/-! Height §3 and Theorem 9.2. The factorial and the threshold are
bounded symbolically. The bit-size comparisons keep the original r in k. -/
namespace WittABC.Project11
open Arithmetic Arithmetic.WittCoordinateVanishing Arithmetic.RationalAbc
open Height

def kBits (r m N : ℕ) :=
  let ell := fun u : ℕ => u.log2 + 1
  let bκ := ell (2*(m+1)+2) + ell N + 2*m * (ell (2*m) + ell (N+1))
  2 + max (max (3*ell (r+2) + ell (N+1)) (bκ+2)) 1

theorem size_bits (r m N : ℕ) :
    Fits (minSize r N (factorialInProof_5 2 m N)) (kBits r m N) := by
  have hf : Fits (2*m).factorial (2*m*((2*m).log2+1)) :=
    Nat.le_trans (Nat.factorial_le_pow _) ((Fits.bits _).pow _)
  have hκ := (((Fits.bits (2*(m+1)+2)).mul (Fits.bits N)).mul hf).mul
    ((Fits.bits (N+1)).pow (2*m))
  have h := ((((Fits.bits (r+2)).pow 3).mul (Fits.bits (N+1))).add
    ((show Fits 4 2 from le_rfl).mul hκ)).add (show Fits 2 1 from le_rfl)
  refine h.widen ?_
  dsimp only [kBits]
  rw [Nat.mul_add (2*m) ((2*m).log2+1)]
  omega

theorem height_cost (r D m N : ℕ) :
    let b := kBits r m N
    let a := 3*(r-D)+5
    let k := minSize r N (factorialInProof_5 2 m N)
    Fits (budget a 2 (m+1) k + 2) (exponent a 2 (m+1) b (11+8*b)) := by
  dsimp only
  have hk := size_bits r m N
  apply cost_bound hk
  have h := hk.pow 8
  unfold Fits at h ⊢
  rw [Nat.pow_add]
  have h1 : 1 ≤ 2^(8*kBits r m N) := Nat.one_le_two_pow
  omega

private theorem specialize_cost (r D m N j : ℕ)
    (h : let b := kBits r m N
         exponent (3*(r-D)+5) 2 (m+1) b (11+8*b) = j) :
    Fits (budget (3*(r-D)+5) 2 (m+1) (minSize r N (factorialInProof_5 2 m N)) + 2) j :=
  Fits.widen (height_cost r D m N) (Nat.le_of_eq h)

namespace H16
abbrev m := rowH16.s - 1
abbrev a := 3*(rowH16.r-rowH16.deleted)+5
abbrev J := rowH16.J rowH16.deleted

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem exponent_eq :
    let b := kBits rowH16.r m rowH16.N
    exponent a 2 (m+1) b (11+8*b) = J := by
  simp only [exponent, countedExponent, AbcPolynomialMethod.sqrtLog, ← Nat.log2_eq_log_two]
  decide +kernel

theorem cost : Fits (budget (3*(rowH16.r-rowH16.deleted)+5) 2 (m+1)
      (minSize rowH16.r rowH16.N (factorialInProof_5 2 m rowH16.N)) + 2) J :=
  specialize_cost rowH16.r rowH16.deleted m rowH16.N J exponent_eq

theorem size_lower (κ : ℕ) :
    let k := minSize rowH16.r rowH16.N κ
    4 ≤ k ∧ a ≤ k ∧ m+1 ≤ k ∧ rowH16.r^2+1 ≤ k ∧ rowH16.r*rowH16.N ≤ k ∧
    3*κ+2 ≤ k := by
  have trunc :
      let t := (rowH16.r + 2)^3 * (rowH16.N + 1)
      4 ≤ t ∧ a ≤ t ∧ m+1 ≤ t ∧ rowH16.r^2+1 ≤ t ∧ rowH16.r*rowH16.N ≤ t := by
    decide +kernel
  dsimp only [minSize]
  dsimp only at trunc
  omega

#print axioms cost
#print axioms size_lower
end H16
end WittABC.Project11
