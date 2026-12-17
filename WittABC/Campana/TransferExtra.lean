import WittABC.Campana.RowsExtra
import WittABC.Project11.Application
import WittABC.Campana.Columns334
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
S. Pineda Montoya, *A one-row Witt transfer and height bounds for weak
Campana sums of type (3, 3, 4)*, 16 December 2026, §§3.3–3.4.
The two remaining rows of Theorem 3.1 use the same integral columns
(3.3). The coordinate estimates below include the threshold two.
-/
noncomputable section
namespace WittABC.Campana.Extra
open MvPolynomial Real Finset Project11

def input (r : Row) (m x : Fin 3 → ℕ) : System (Slot m) Unit (Fin 3) where
  point := point m x
  rel := fun _ => relation m
  col := fun _ => column m (G r m 2)
  mult := fun _ i => if i = 2 then 1 else G r m i
  weight := fun j => log (coord (m j.1) (x j.1) j.2) / (r.scale * log (x 2))
  cap := fun _ => (r.W * log (x 2) - G r m 0 * (log (x 2) - log (x 0))
    - G r m 1 * (log (x 2) - log (x 1))) / (r.scale * log (x 2))
  avoid := ↑(x 0 * x 1 * x 2)

variable {r : Row} {m x : Fin 3 → ℕ}

private theorem eval_base (hm : Signature r m) (hf : ∀ i, Full (m i) (x i)) (i : Fin 3) :
    eval (point m x) (mono m i) = (x i : ℤ) := by
  simp only [mono, map_prod, map_pow, eval_X, point]
  exact_mod_cast coord_product (hf i) (lt_of_lt_of_le (by decide) (hm.lower i))

private theorem eval_columns (hm : Signature r m) (hf : ∀ i, Full (m i) (x i)) (i : Fin 3) :
    eval (point m x) (column m (G r m 2) i) =
      ((if i = 2 then lastValue (m 2) (G r m 2) (x 2) else x i : ℕ) : ℤ) := by
  by_cases hi : i = 2
  · simp only [column, ite_eq_left hi, map_mul, map_pow, map_prod, eval_base hm hf, eval_X,
      point, lastValue, bundle, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  · rw [column, ite_eq_right hi, ite_eq_right hi, eval_base hm hf]

private theorem degree_base (hm : Signature r m) (i : Fin 3) :
    (mono m i).totalDegree ≤ r.deg := by
  refine (totalDegree_finsetProd ..).trans ?_
  simp only [totalDegree_X_pow]
  rw [Fin.sum_univ_eq_sum_range (fun j => m i + j)]
  cases r <;> rcases hm with rfl|rfl|rfl <;> fin_cases i <;> decide

private theorem degree_columns (hm : Signature r m) (i : Fin 3) :
    (column m (G r m 2) i).totalDegree ≤ r.k := by
  unfold column
  split
  · have h1 : (mono m 2 ^ (G r m 2 - 1)).totalDegree ≤ (G r m 2 - 1) * r.deg :=
      (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (degree_base hm 2))
    have h2 : (∏ j : Fin (m 2), (X ⟨2,j⟩ : MvPolynomial (Slot m) ℤ)).totalDegree ≤ m 2 := by
      refine (totalDegree_finsetProd ..).trans ?_
      simp
    refine (totalDegree_mul ..).trans ((Nat.add_le_add h1 h2).trans ?_)
    cases r <;> rcases hm with rfl|rfl|rfl <;> decide
  · exact (degree_base hm i).trans (by cases r <;> decide)

private def powers (m : Fin 3 → ℕ) (i : Fin 3) : Slot m →₀ ℕ :=
  ∑ j : Fin (m i), Finsupp.single ⟨i,j⟩ (m i + j.val)

/-- The two positive terms have distinct exponents at the first coordinate,
including when the second summand is only square-full. -/
private theorem relation_coeffs (hm : Signature r m) (d : Slot m →₀ ℕ) :
    ((relation m).coeff d).natAbs ≤ 1 := by
  have hm0 := hm.lower 0
  let t : Fin (m 0) := ⟨0, by omega⟩
  let z : Slot m := ⟨0,t⟩
  have hp : 0 < powers m 0 z := by
    rw [powers, Finsupp.finsetSum_apply]
    refine lt_of_lt_of_le ?_ (single_le_sum (fun j _ => Nat.zero_le _) (mem_univ t))
    rw [show z = ⟨0,t⟩ from rfl, Finsupp.single_eq_same]
    omega
  have hz : powers m 1 z = 0 := by
    rw [powers, Finsupp.finsetSum_apply]
    exact sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (by
      intro h
      exact one_ne_zero (show (1 : Fin 3) = 0 from congrArg Sigma.fst h.symm))
  have hm' (i : Fin 3) : mono m i = monomial (powers m i) 1 := by
    simp only [mono, powers, X_pow_eq_monomial, monomial_sum_one]
  simp only [relation, coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    hm', coeff_monomial]
  by_cases h : powers m 0 = d
  · have hn : powers m 1 ≠ d := by
      intro he
      rw [h, ← he, hz] at hp
      exact lt_irrefl _ hp
    rw [ite_eq_left h, ite_eq_right hn]
    split <;> decide
  · rw [ite_eq_right h]
    split_ifs <;> decide

set_option maxHeartbeats 1600000

/-- The extra factor in (3.3) contributes at least H/(2m₂-1).
This covers the full slack required by the arithmetic vanishing criterion. -/
theorem columnLog (hm : Signature r m) (hf : ∀ i, Full (m i) (x i)) :
    let L := log (lastValue (m 2) (G r m 2) (x 2))
    (r.W - G r m 0 - G r m 1 + r.scale / (r.k : ℝ)) * log (x 2) ≤ L ∧
      L ≤ r.scale * log (x 2) / 4 := by
  dsimp only
  rw [lastValue, Nat.cast_mul, Nat.cast_pow, log_mul
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hf 2).1.ne'))
    (Nat.cast_ne_zero.mpr (bundle_pos _ _).ne'), log_pow]
  have h := bundle_bounds (hf 2) (lt_of_lt_of_le (by decide) (hm.lower 2))
  have hh := log_natCast_nonneg (x 2)
  cases r <;> rcases hm with rfl|rfl|rfl <;>
    norm_num [G, Row.t, Row.scale, Row.W, Row.k] at h ⊢ <;> constructor <;> linarith

theorem oneRow (hm : Signature r m) (hf : ∀ i, Full (m i) (x i))
    (hs : x 0 + x 1 = x 2) (hab : Nat.Coprime (x 0) (x 1)) :
    (input r m x).Valid 1 r.k (r.scale * log (x 2)) := by
  have pos (i) := (hf i).1
  have hh : 0 < log (x 2) := log_pos (by exact_mod_cast (show 1 < x 2 by
    have := pos 0; have := pos 1; omega))
  have hscale : 4 ≤ (r.scale : ℝ) := by cases r <;> norm_num [Row.scale]
  have hk : 0 < (r.k : ℝ) := by cases r <;> norm_num [Row.k]
  have hj : 0 < r.scale * log (x 2) := by positivity
  have hs4 := mul_le_mul_of_nonneg_right hscale hh.le
  have le (i) : x i ≤ x 2 := by fin_cases i <;> simp <;> omega
  have ll (i) : log (x i) ≤ log (x 2) :=
    log_le_log (by exact_mod_cast pos i) (by exact_mod_cast le i)
  have hc := columnLog hm hf
  have he := eval_columns hm hf
  constructor
  · rintro ⟨i,j⟩
    simp only [input, point, height_nat (coord_pos ..), div_mul_cancel₀ _ hj.ne', le_refl, true_and]
    have hle := (coord_le (hf i) (lt_of_lt_of_le (by decide) (hm.lower i)) j).trans (le i)
    rw [div_le_iff₀ hj]
    linarith [log_le_log (by exact_mod_cast coord_pos (m i) (x i) j :
      (0:ℝ) < coord (m i) (x i) j) (by exact_mod_cast hle : (coord (m i) (x i) j : ℝ) ≤ x 2)]
  · intro i
    have h (j) : (mono m j).totalDegree ≤ r.k :=
      (degree_base hm j).trans (by cases r <;> decide)
    have hd : (relation m).totalDegree ≤ r.k :=
      (totalDegree_sub ..).trans (max_le ((totalDegree_add ..).trans (max_le (h 0) (h 1))) (h 2))
    refine ⟨smallCoeffs hd (relation_coeffs hm) hj.le, ?_⟩
    simp only [input, relation, map_sub, map_add, eval_base hm hf, ← Nat.cast_add, hs, sub_self]
  · intro j _ i
    refine ⟨smallCoeffs (degree_columns hm i) (coeff_column m (G r m 2) i) hj.le, ?_, ?_⟩
    · simp only [input, G]
      split
      · cases r <;> decide
      · exact (Nat.sub_le _ _).trans (by cases r <;> decide)
    · simp only [input, he]
      split
      · rw [height_nat (lastValue_pos (hf 2) _)]
        exact ⟨by exact_mod_cast lastValue_pos (hf 2) _, hc.2⟩
      · rw [height_nat (pos i)]
        exact ⟨by exact_mod_cast pos i, by linarith [ll i]⟩
  · intro j _ i i' hij
    have hac : Nat.Coprime (x 0) (x 2) := by rw [← hs]; exact Nat.coprime_self_add_right.mpr hab
    have hbc : Nat.Coprime (x 1) (x 2) := by rw [← hs]; exact Nat.coprime_add_self_right.mpr hab.symm
    have h0 := lastValue_coprime (hf 2) (lt_of_lt_of_le (by decide) (hm.lower 2)) hac (G r m 2)
    have h1 := lastValue_coprime (hf 2) (lt_of_lt_of_le (by decide) (hm.lower 2)) hbc (G r m 2)
    simp only [input, he, Nat.isCoprime_iff_coprime]
    fin_cases i <;> fin_cases i' <;>
      first | exact (hij rfl).elim | exact hab | exact hab.symm | exact h0 | exact h1 | exact h0.symm | exact h1.symm
  · intro j _
    simp only [input, he, Fin.sum_univ_three]
    norm_num [height_nat (pos 0), height_nat (pos 1), height_nat (lastValue_pos (hf 2) _)]
    constructor
    · have hw : (G r m 0 : ℝ) + G r m 1 ≤ r.W := by
        cases r <;> rcases hm with rfl|rfl|rfl <;> norm_num [G, Row.t, Row.W]
      apply div_nonneg _ hj.le
      linarith only [mul_le_mul_of_nonneg_right hw hh.le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (G r m 0)) (log_natCast_nonneg (x 0)),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (G r m 1)) (log_natCast_nonneg (x 1))]
    · have h2 := hc.1
      field_simp at h2 ⊢
      linarith only [h2]
  · exact Int.ofNat_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos (pos 0) (pos 1)) (pos 2)).ne'
  · have nz (i) : (x i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos i).ne'
    simp only [input, height_nat (Nat.mul_pos (Nat.mul_pos (pos 0) (pos 1)) (pos 2))]
    norm_num only [Nat.cast_mul, Nat.cast_ofNat,
      log_mul (mul_ne_zero (nz 0) (nz 1)) (nz 2), log_mul (nz 0) (nz 1)]
    have h3 : 3 ≤ (r.k : ℝ) * r.scale := by cases r <;> norm_num [Row.k, Row.scale]
    linarith only [ll 0, ll 1, mul_le_mul_of_nonneg_right h3 hh.le]

#print axioms columnLog
#print axioms oneRow
end WittABC.Campana.Extra
