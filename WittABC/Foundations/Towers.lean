import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.PrimeFin

/-! The positive rational setting of Transport, Section 1 and Height.
Towers use real exponents, including non-integral top arguments. -/
noncomputable section
namespace WittABC

def tower : ℕ → ℝ → ℝ
  | 0, x => x
  | j+1, x => (2 : ℝ) ^ tower j x

theorem tower_strictMono (j : ℕ) : StrictMono (tower j) := by
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih => exact fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (ih h)

theorem tower_step (j : ℕ) (x : ℝ) : tower j (2^x) = tower (j+1) x := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun z : ℝ => (2:ℝ)^z) ih

def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  a_pos : 0 < a
  b_pos : 0 < b
  coprime : Nat.Coprime a b
  sum : a+b=c

def Triple.rad (t : Triple) := radical (t.a*t.b*t.c)
def Triple.H (t : Triple) := Real.log t.c
def Triple.W (t : Triple) := Real.log t.rad
def Triple.deficit (t : Triple) (δ : ℝ) := t.W ≤ (1-δ)*t.H

theorem Triple.rad_pos (t : Triple) : 0 < (t.rad : ℝ) := by
  unfold Triple.rad radical
  exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

theorem Triple.c_pos (t : Triple) : 0 < (t.c : ℝ) := by
  rw [← t.sum]
  exact_mod_cast Nat.add_pos_left t.a_pos _

theorem Triple.deficit42 (t : Triple) :
    t.deficit (1/42) ↔ (t.rad : ℝ) ≤ (t.c : ℝ) ^ (41/42 : ℝ) := by
  unfold deficit W H
  rw [← Real.log_le_log_iff t.rad_pos (Real.rpow_pos_of_pos t.c_pos _),
      Real.log_rpow t.c_pos]
  norm_num

/-- A form with integer powers, avoiding any logarithm in the input condition. -/
theorem Triple.integer42 (t : Triple) :
    t.deficit (1/42) ↔ t.rad ^ 42 ≤ t.c ^ 41 := by
  have h : t.rad ^ 42 ≤ t.c ^ 41 ↔ (t.rad : ℝ) ^ 42 ≤ (t.c : ℝ) ^ 41 := by norm_cast
  rw [h, ← Real.log_le_log_iff (pow_pos t.rad_pos _) (pow_pos t.c_pos _),
    Real.log_pow, Real.log_pow]
  unfold deficit W H
  norm_num
  constructor <;> intro h' <;> linarith

#print axioms tower_strictMono
#print axioms Triple.deficit42
#print axioms Triple.integer42

end WittABC
