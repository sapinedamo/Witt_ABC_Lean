import WittABC.Campana.TransferExtra
import Mathlib.RingTheory.Coprime.Lemmas

/-!
Packing the two direct Campana columns into one. All the prescribed direct
multiplicities are even. We form the product at half multiplicity and use
multiplicity two. This keeps the individual height at most one quarter of
the parameter J, with no loss in the logarithmic margin.
-/
noncomputable section
namespace WittABC.Campana.Merged
open Extra Project11 Real MvPolynomial Arithmetic

set_option maxHeartbeats 1200000

def half (r : Row) (m : Fin 3 → ℕ) (i : Fin 3) := G r m i / 2

def direct (r : Row) (m : Fin 3 → ℕ) : MvPolynomial (Slot m) ℤ :=
  mono m 0 ^ half r m 0 * mono m 1 ^ half r m 1

def pair (r : Row) (m x : Fin 3 → ℕ) : System (Slot m) Unit (Fin 2) where
  point := point m x
  rel := (input r m x).rel
  col := fun j i => if i = 0 then direct r m else (input r m x).col j 2
  mult := fun _ i => if i = 0 then 2 else 1
  weight := (input r m x).weight
  cap := (input r m x).cap
  avoid := (input r m x).avoid

variable {r : Row} {m x : Fin 3 → ℕ}

theorem twice (hm : Signature r m) (i : Fin 3) : half r m i * 2 = G r m i := by
  cases r <;> rcases hm with rfl|rfl|rfl <;> fin_cases i <;> decide

theorem directDegree (hm : Signature r m) : (direct r m).totalDegree ≤ r.k := by
  have h (i : Fin 3) : (mono m i).totalDegree ≤ r.deg := by
    refine (totalDegree_finsetProd ..).trans ?_
    simp only [totalDegree_X_pow]
    rw [Fin.sum_univ_eq_sum_range (fun j => m i + j)]
    cases r <;> rcases hm with rfl|rfl|rfl <;> fin_cases i <;> decide
  refine (totalDegree_mul ..).trans ((Nat.add_le_add
    ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (h 0)))
    ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (h 1)))).trans ?_)
  cases r <;> rcases hm with rfl|rfl|rfl <;> decide

theorem directCoeff (r : Row) (m : Fin 3 → ℕ) (d : Slot m →₀ ℕ) :
    ((direct r m).coeff d).natAbs ≤ 1 := by
  simp only [direct, mono, X_pow_eq_monomial, ← monomial_sum_one, monomial_pow, one_pow,
    monomial_mul_monomial, one_mul, coeff_monomial]
  split <;> decide

end WittABC.Campana.Merged
