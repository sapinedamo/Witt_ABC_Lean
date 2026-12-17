import WittABC.Campana.Coordinates334
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Fin

/-!
S. Pineda Montoya, *A one-row Witt transfer and height bounds for weak
Campana sums of type (3, 3, 4)*, 16 December 2026, §§3.3–3.4.
The ordinary polynomial relation and the three columns of (3.3) have
integral coefficients of height zero. Their evaluations at the grouped
point are the integers used in the arithmetic vanishing theorem.
-/

noncomputable section
namespace WittABC.Campana
open MvPolynomial Finset

abbrev Slot (m : Fin 3 → ℕ) := Σ i : Fin 3, Fin (m i)

def point (m x : Fin 3 → ℕ) (j : Slot m) : ℤ :=
  coord (m j.1) (x j.1) j.2

def mono (m : Fin 3 → ℕ) (i : Fin 3) : MvPolynomial (Slot m) ℤ :=
  ∏ j : Fin (m i), X ⟨i,j⟩ ^ (m i + j.val)

def relation (m : Fin 3 → ℕ) : MvPolynomial (Slot m) ℤ :=
  mono m 0 + mono m 1 - mono m 2

def column (m : Fin 3 → ℕ) (G : ℕ) (i : Fin 3) : MvPolynomial (Slot m) ℤ :=
  if i = 2 then mono m 2 ^ (G - 1) * ∏ j : Fin (m 2), X ⟨2,j⟩ else mono m i

variable {m x : Fin 3 → ℕ}

theorem eval_mono (hm : ∀ i, 3 ≤ m i) (hf : ∀ i, Full (m i) (x i)) (i : Fin 3) :
    eval (point m x) (mono m i) = (x i : ℤ) := by
  simp only [mono, map_prod, map_pow, eval_X, point]
  exact_mod_cast coord_product (hf i) (lt_of_lt_of_le (by decide : 0 < 3) (hm i))

theorem eval_relation (hm : ∀ i, 3 ≤ m i) (hf : ∀ i, Full (m i) (x i))
    (hs : x 0 + x 1 = x 2) : eval (point m x) (relation m) = 0 := by
  rw [relation, map_sub, map_add, eval_mono hm hf, eval_mono hm hf, eval_mono hm hf,
    ← Nat.cast_add, hs, sub_self]

theorem eval_column (hm : ∀ i, 3 ≤ m i) (hf : ∀ i, Full (m i) (x i))
    (G : ℕ) (i : Fin 3) : eval (point m x) (column m G i) =
      ((if i = 2 then lastValue (m 2) G (x 2) else x i : ℕ) : ℤ) := by
  by_cases hi : i = 2
  · simp only [column, ite_eq_left hi, map_mul, map_pow, map_prod, eval_mono hm hf, eval_X,
      point, lastValue, bundle, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  · rw [column, ite_eq_right hi, ite_eq_right hi, eval_mono hm hf]

/-- d(4) = 4+5+6+7. The smaller thresholds only decrease this bound. -/
theorem degree_mono (hu : ∀ i, m i ≤ 4) (i : Fin 3) : (mono m i).totalDegree ≤ 22 := by
  refine (totalDegree_finsetProd ..).trans ?_
  simp only [totalDegree_X_pow]
  rw [Fin.sum_univ_eq_sum_range (fun j => m i + j)]
  calc
    _ ≤ ∑ j ∈ range (m i), (4 + j) := sum_le_sum fun _ _ => Nat.add_le_add_right (hu i) _
    _ ≤ ∑ j ∈ range 4, (4 + j) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (hu i)) (fun _ _ _ => Nat.zero_le _)
    _ = 22 := by decide

theorem degree_relation (hu : ∀ i, m i ≤ 4) : (relation m).totalDegree ≤ 930 := by
  have h (i) : (mono m i).totalDegree ≤ 930 := (degree_mono hu i).trans (by decide)
  exact (totalDegree_sub ..).trans (max_le ((totalDegree_add ..).trans (max_le (h 0) (h 1))) (h 2))

theorem degree_column (hu : ∀ i, m i ≤ 4) {G : ℕ} (hG : G ≤ 18) (i : Fin 3) :
    (column m G i).totalDegree ≤ 930 := by
  unfold column
  split
  · have h1 : (mono m 2 ^ (G - 1)).totalDegree ≤ 17 * 22 :=
      (totalDegree_pow ..).trans (Nat.mul_le_mul (by omega) (degree_mono hu 2))
    have h2 : (∏ j : Fin (m 2), (X ⟨2,j⟩ : MvPolynomial (Slot m) ℤ)).totalDegree ≤ 4 := by
      refine (totalDegree_finsetProd ..).trans ?_
      simpa using hu 2
    exact (totalDegree_mul ..).trans ((Nat.add_le_add h1 h2).trans (by decide))
  · exact (degree_mono hu i).trans (by decide)

private def exponentVector (m : Fin 3 → ℕ) (i : Fin 3) : Slot m →₀ ℕ :=
  ∑ j : Fin (m i), Finsupp.single ⟨i,j⟩ (m i + j.val)

private theorem mono_eq (m : Fin 3 → ℕ) (i : Fin 3) :
    mono m i = monomial (exponentVector m i) 1 := by
  simp only [mono, exponentVector, X_pow_eq_monomial, monomial_sum_one]

/-- The two positive monomials occupy different exponent vectors. -/
private theorem exponents_ne (hm : ∀ i, 3 ≤ m i) :
    exponentVector m 0 ≠ exponentVector m 1 := by
  let t : Fin (m 0) := ⟨0, lt_of_lt_of_le (by decide : 0 < 3) (hm 0)⟩
  let z : Slot m := ⟨0,t⟩
  have hp : 0 < exponentVector m 0 z := by
    rw [exponentVector, Finsupp.finsetSum_apply]
    refine lt_of_lt_of_le ?_ (single_le_sum (fun j _ => Nat.zero_le _) (mem_univ t))
    rw [show z = ⟨0,t⟩ from rfl, Finsupp.single_eq_same]
    have := hm 0
    omega
  have hz : exponentVector m 1 z = 0 := by
    rw [exponentVector, Finsupp.finsetSum_apply]
    exact sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (by
      intro h
      have : (1 : Fin 3) = 0 := congrArg Sigma.fst h.symm
      exact one_ne_zero this)
  exact fun he => (ne_of_gt hp) ((congrFun (congrArg DFunLike.coe he) z).trans hz)

theorem coeff_relation (hm : ∀ i, 3 ≤ m i) (d : Slot m →₀ ℕ) :
    ((relation m).coeff d).natAbs ≤ 1 := by
  simp only [relation, coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    mono_eq, coeff_monomial]
  by_cases h : exponentVector m 0 = d
  · have hn : exponentVector m 1 ≠ d := fun he => exponents_ne hm (h.trans he.symm)
    rw [ite_eq_left h, ite_eq_right hn]
    split <;> decide
  · rw [ite_eq_right h]
    split_ifs <;> decide

theorem coeff_column (m : Fin 3 → ℕ) (G : ℕ) (i : Fin 3) (d : Slot m →₀ ℕ) :
    ((column m G i).coeff d).natAbs ≤ 1 := by
  unfold column
  split
  · simp only [mono_eq, monomial_pow, one_pow, X, ← monomial_sum_one,
      monomial_mul_monomial, one_mul, coeff_monomial]
    split <;> decide
  · rw [mono_eq, coeff_monomial]
    split <;> decide

#print axioms eval_mono
#print axioms eval_relation
#print axioms eval_column
#print axioms degree_mono
#print axioms degree_relation
#print axioms degree_column
#print axioms coeff_relation
#print axioms coeff_column

end WittABC.Campana
