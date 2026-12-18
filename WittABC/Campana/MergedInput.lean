import WittABC.Campana.MergedDirect

noncomputable section
namespace WittABC.Campana.Merged
open Extra Project11 Real MvPolynomial Arithmetic
set_option maxHeartbeats 350000
set_option Elab.async false
variable {r : Row} {m x : Fin 3 → ℕ}

private theorem atMono (hm : Signature r m) (hf : ∀ i, Full (m i) (x i)) (i : Fin 3) :
    eval (point m x) (mono m i) = (x i : ℤ) := by
  simp only [mono, map_prod, map_pow, eval_X, point]
  exact_mod_cast coord_product (hf i) (lt_of_lt_of_le (by decide) (hm.lower i))

theorem directHeight (hm : Signature r m) (hf : ∀ i, Full (m i) (x i)) :
    intLogHeight (eval (point m x) (direct r m)) =
      half r m 0 * log (x 0) + half r m 1 * log (x 1) := by
  have pos : 0 < x 0 ^ half r m 0 * x 1 ^ half r m 1 :=
    Nat.mul_pos (pow_pos (hf 0).1 _) (pow_pos (hf 1).1 _)
  rw [direct, map_mul, map_pow, map_pow, atMono hm hf, atMono hm hf,
    ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, height_nat pos, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, log_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hf 0).1.ne'))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hf 1).1.ne')), log_pow, log_pow]

theorem valid (hm : Signature r m) (hf : ∀ i, Full (m i) (x i))
    (hs : x 0 + x 1 = x 2) (hab : Nat.Coprime (x 0) (x 1)) :
    (pair r m x).Valid 1 r.k (r.scale * log (x 2)) := by
  have old := oneRow hm hf hs hab
  refine ⟨old.coordinates, old.relations, ?_, ?_, ?_, old.regular, old.height⟩
  · intro j hj i
    fin_cases i
    · refine ⟨smallCoeffs (directDegree hm) (directCoeff r m)
        (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)), ?_, ?_, ?_⟩
      · change 2 ≤ r.k
        cases r <;> decide
      · change 0 < eval (point m x) (direct r m)
        rw [direct, map_mul, map_pow, map_pow, atMono hm hf, atMono hm hf]
        exact mul_pos (pow_pos (by exact_mod_cast (hf 0).1) _) (pow_pos (by exact_mod_cast (hf 1).1) _)
      · change intLogHeight (eval (point m x) (direct r m)) ≤ _
        rw [directHeight hm hf]
        have h0 : log (x 0) ≤ log (x 2) :=
          log_le_log (by exact_mod_cast (hf 0).1) (by exact_mod_cast (show x 0 ≤ x 2 by omega))
        have h1 : log (x 1) ≤ log (x 2) :=
          log_le_log (by exact_mod_cast (hf 1).1) (by exact_mod_cast (show x 1 ≤ x 2 by omega))
        have h : (half r m 0:ℝ) + half r m 1 ≤ r.scale/4 := by
          rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
          have hh : (half r m 0 + half r m 1) * 4 ≤ r.scale := by
            cases r <;> rcases hm with rfl|rfl|rfl <;> decide
          exact_mod_cast hh
        linarith only [mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (half r m 0)),
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (half r m 1)),
          mul_le_mul_of_nonneg_right h (log_natCast_nonneg (x 2))]
    · exact old.columns j hj 2
  · intro j hj
    have h : IsCoprime (eval (point m x) (direct r m)) (eval (point m x) ((input r m x).col j 2)) := by
      rw [direct, map_mul, map_pow, map_pow]
      have h0 := old.coprime j hj (show (0 : Fin 3) ≠ 2 by decide)
      have h1 := old.coprime j hj (show (1 : Fin 3) ≠ 2 by decide)
      simp only [input, column, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
        ite_false, ite_true] at h0 h1 ⊢
      exact IsCoprime.mul_left h0.pow_left h1.pow_left
    intro i l hil
    fin_cases i <;> fin_cases l
    · exact (hil rfl).elim
    · exact h
    · exact h.symm
    · exact (hil rfl).elim
  · intro j hj
    refine ⟨(old.margin j hj).1, (old.margin j hj).2.trans (le_of_eq ?_)⟩
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    have h (i : Fin 3) : (G r m i : ℝ) = half r m i * 2 := by exact_mod_cast (twice hm i).symm
    norm_num [pair, input, column, directHeight hm hf, atMono hm hf,
      height_nat (hf 0).1, height_nat (hf 1).1]
    rw [h 0, h 1]
    ring

#print axioms valid
end WittABC.Campana.Merged
