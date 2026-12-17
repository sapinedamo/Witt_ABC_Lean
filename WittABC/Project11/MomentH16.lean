import WittABC.Project11.RankH16

/-! Height §6. A finite product alternative to the comparison of the
47th order statistic with a gamma density. Cube each exponential
moment to make all powers integral and compare adjacent factors. -/
noncomputable section
namespace WittABC.Project11.Moment
open Finset Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def tail (i n : ℕ) : ℝ := ∏ j ∈ Ico 47 n, (j:ℝ) / (j-i/3 : ℝ)
def shift : ℝ := 2.754 - 1.1751 - 0.00000000000001

theorem tail_step {n : ℕ} (hn : 47 ≤ n) (i : ℕ) :
    tail i (n+1) = tail i n * ((n:ℝ) / (n-i/3 : ℝ)) := by
  exact prod_Ico_succ_top hn _

theorem tail_pos {i : ℕ} (hi : i ≤ 12) (n : ℕ) : 0 < tail i n := by
  have hi' : (i:ℝ) ≤ 12 := by exact_mod_cast hi
  refine prod_pos fun j hj => ?_
  have hj' : (47:ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
  exact div_pos (by linarith) (by linarith)

theorem tail_lower {i n : ℕ} {a : ℝ} (hi : i ≤ 12) (hn : 47 ≤ n) (ha : a < 47)
    (step : ∀ x : ℝ, 0 ≤ x →
      (x+47-i/3 : ℝ)^3 * (x+48-a)^i ≤ (x+47)^3 * (x+47-a)^i) :
    ((n:ℝ)-a)^i ≤ tail i n ^ 3 * (47-a)^i := by
  induction n, hn using Nat.le_induction with
  | base => simp [tail]
  | succ n h ih =>
    have h' : (47:ℝ) ≤ n := by exact_mod_cast h
    have hi' : (i:ℝ) ≤ 12 := by exact_mod_cast hi
    have hp : 0 < (n:ℝ)-i/3 := by linarith
    have hh := step (n-47) (by linarith)
    rw [sub_add_cancel, show (n:ℝ)-47+48 = n+1 by ring] at hh
    rw [tail_step h, mul_pow, div_pow, mul_comm (tail i n ^ 3), mul_assoc,
        div_mul_eq_mul_div, Nat.cast_succ, le_div_iff₀ (by positivity), mul_comm]
    exact hh.trans (mul_le_mul_of_nonneg_left ih (by positivity))

theorem tail_upper {i n : ℕ} {a : ℝ} (hi : i ≤ 12) (hn : 47 ≤ n) (ha : a < 47)
    (step : ∀ x : ℝ, 0 ≤ x →
      (x+47)^3 * (x+47-a)^i ≤ (x+47-i/3 : ℝ)^3 * (x+48-a)^i) :
    tail i n ^ 3 * (47-a)^i ≤ ((n:ℝ)-a)^i := by
  induction n, hn using Nat.le_induction with
  | base => simp [tail]
  | succ n h ih =>
    have h' : (47:ℝ) ≤ n := by exact_mod_cast h
    have hi' : (i:ℝ) ≤ 12 := by exact_mod_cast hi
    have hp : 0 < (n:ℝ)-i/3 := by linarith
    have hh := step (n-47) (by linarith)
    rw [sub_add_cancel, show (n:ℝ)-47+48 = n+1 by ring] at hh
    rw [tail_step h, mul_pow, div_pow, mul_comm (tail i n ^ 3), mul_assoc,
        div_mul_eq_mul_div, Nat.cast_succ, div_le_iff₀ (by positivity),
        mul_comm (((n:ℝ)+1-a)^i)]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans hh

theorem shift_bound : 4.8496182 ≤ exp shift ∧ exp shift ≤ 4.8496184 := by
  have h := Real.exp_bound (x := shift/2) (n := 14) (by norm_num [shift]) (by decide)
  rw [show shift = shift/2 + shift/2 by ring, Real.exp_add]
  norm_num [shift, sum_range_succ, Nat.factorial, abs_le] at h
  unfold shift
  constructor <;> nlinarith

theorem order3 (n : ℕ) (hn : 47 ≤ n) :
    ((n:ℝ)-1)^3 ≤ tail 3 n ^ 3 * (47-1)^3 := by
  apply tail_lower (by decide) hn (by norm_num)
  intro x hx
  rw [← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem order4 (n : ℕ) (hn : 47 ≤ n) :
    tail 4 n ^ 3 * (47-1.169)^4 ≤ ((n:ℝ)-1.169)^4 := by
  apply tail_upper (by decide) hn (by norm_num)
  intro x hx
  rw [← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem order6 (n : ℕ) (hn : 47 ≤ n) :
    ((n:ℝ)-1.5)^6 ≤ tail 6 n ^ 3 * (47-1.5)^6 := by
  apply tail_lower (by decide) hn (by norm_num)
  intro x hx
  rw [← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem order8 (n : ℕ) (hn : 47 ≤ n) :
    tail 8 n ^ 3 * (47-1.85)^8 ≤ ((n:ℝ)-1.85)^8 := by
  apply tail_upper (by decide) hn (by norm_num)
  intro x hx
  rw [← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem order10 (n : ℕ) (hn : 47 ≤ n) :
    ((n:ℝ)-2)^10 ≤ tail 10 n ^ 3 * (47-2)^10 := by
  apply tail_lower (by decide) hn (by norm_num)
  intro x hx
  rw [← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem order12 (n : ℕ) (hn : 47 ≤ n) :
    tail 12 n ^ 3 * (47-2.6)^12 ≤ ((n:ℝ)-2.6)^12 := by
  apply tail_upper (by decide) hn (by norm_num)
  intro x hx
  rw [← sub_nonneg]
  push_cast
  ring_nf
  positivity

end WittABC.Project11.Moment
