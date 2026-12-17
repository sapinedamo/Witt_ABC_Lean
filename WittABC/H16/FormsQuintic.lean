import WittABC.H16.FormsPartition

/-! H16. Shifted Taylor arguments and the square term in B.1. -/
noncomputable section
namespace WittABC.H16
open Real Finset
set_option maxHeartbeats 1200000

def rowD (i j : Fin 3) : ℝ :=
  if i = j then 1.2312 else (3*(1.2681443-0.0000001)-1.2312)/2
def rowT (i j : Fin 3) : ℝ :=
  if i = j then 1.2753 else (3*(1.2681443-0.0000001)-1.2753)/2
def rowEta (i j : Fin 3) : ℝ := if i = j then -0.012 else 0.006
def centre (s N k : ℕ) : ℝ := ((k:ℝ)-N/2)/bed s N
def argument (s N k : ℕ) (i j : Fin 3) (n : ℕ) : ℝ :=
  exp (log s - ((n:ℝ)*k - test s N i j n)/bed s N)
def unshifted (s N k : ℕ) (i j : Fin 3) (n : ℕ) : ℝ :=
  exp (-2.754 + rowT i j) * exp (-rowD i j-centre s N k)^n
def quintic (x : ℝ) := x - x^2/2 + x^3/6 - x^4/24 + x^5/120

variable {s N k : ℕ} {i j : Fin 3}

theorem argument_eq (hb : 0 < bed s N) (n : ℕ) :
    argument s N k i j n =
      exp (-(if n = 2 then rowEta i j else 0)) * unshifted s N k i j n := by
  have hn : (N:ℝ) = 2*scale s * bed s N := by
    have hl : scale s ≠ 0 := by intro h; simp [bed,h] at hb
    exact (mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hl)).symm
  unfold argument unshifted
  rw [← exp_nat_mul, ← exp_add, ← exp_add]
  congr 1
  unfold test rowEta rowD rowT centre
  dsimp only
  field_simp
  unfold scale at hn
  linarith only [hn]

theorem argument_upper (hb : 0 < bed s N) (hk : dir s N i j ≤ k) (n : ℕ) :
    argument s N k i j n < 0.25 * 0.825^n := by
  have hd : 0.194 ≤ rowD i j + centre s N k := by
    unfold centre
    rw [← sub_le_iff_le_add', le_div_iff₀ hb]
    unfold dir at hk
    by_cases h : i = j <;> simp [rowD,h] at hk ⊢ <;> linarith
  have ht : 1.44 ≤ 2.754 - rowT i j + (if n = 2 then rowEta i j else 0) := by
    by_cases h : i = j <;> by_cases h' : n = 2 <;> norm_num [rowT,rowEta,h,h']
  have h₁ : 4 < exp 1.44 := by
    have h := exp_lower 32 0.045 (by norm_num)
    norm_num at h ⊢
    exact lt_of_lt_of_le (by norm_num) h
  have h₂ : 1 / 0.825 < exp 0.194 := by
    have h := exp_lower 32 0.0060625 (by norm_num)
    norm_num at h ⊢
    exact lt_of_lt_of_le (by norm_num) h
  rw [argument_eq hb]
  unfold unshifted
  rw [← mul_assoc, ← exp_add]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right (show _ < (0.25:ℝ) from ?_)
    (pow_pos (exp_pos _) n)) ?_
  · rw [show -(if n = 2 then rowEta i j else 0) + (-2.754 + rowT i j) =
        -(2.754 - rowT i j + (if n = 2 then rowEta i j else 0)) by ring, exp_neg]
    exact lt_of_le_of_lt (inv_anti₀ (exp_pos _) (exp_le_exp.mpr ht))
      (by rw [inv_lt_comm₀ (exp_pos _) (by norm_num)]; norm_num; linarith)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (exp_pos _).le _ _
    rw [show -rowD i j-centre s N k = -(rowD i j + centre s N k) by ring, exp_neg,
      inv_le_comm₀ (exp_pos _) (by norm_num), ← one_div]
    exact h₂.le.trans (exp_le_exp.mpr hd)

theorem square_shift (hb : 0 < bed s N) (S : Finset ℕ) (hS : 2 ∈ S) (k : ℕ) (i j : Fin 3) :
    (∑ n ∈ S, quintic (argument s N k i j n)) =
      (∑ n ∈ S, quintic (unshifted s N k i j n)) +
        quintic (exp (-rowEta i j) * unshifted s N k i j 2) -
          quintic (unshifted s N k i j 2) := by
  rw [add_sub_assoc, ← sub_eq_iff_eq_add']
  rw [← sum_sub_distrib, sum_eq_single_of_mem 2 hS]
  · simp [argument_eq hb]
  intro n _ hn
  simp [argument_eq hb, hn]

#print axioms argument_eq
#print axioms argument_upper
#print axioms square_shift
end WittABC.H16
