import WittABC.Project11.LaurentTerms

/-! Directed endpoint evaluation, including constant products. -/
noncomputable section
namespace WittABC.Project11.Laurent
open Finset Real MeasureTheory
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def low (t : Term) (a : ℤ) : ℕ :=
  t.num * lowExp (t.z - t.k*a) / t.den
def high (t : Term) (a : ℤ) : ℕ :=
  t.num * highExp (t.z - t.k*a) / t.den + 1

theorem eval_arg (t : Term) (a : ℤ) :
    val (t.z - t.k*a) = val t.z - (t.k:ℝ) * val a := by
  unfold val
  push_cast
  ring

theorem limits (t : Term) (a : ℤ) :
    (low t a:ℝ) ≤ D * t.mag (val a) ∧ D * t.mag (val a) ≤ high t a := by
  by_cases h : t.den = 0
  · simp [low,high,Term.mag,h]
  have hd : (0:ℝ) < t.den := by exact_mod_cast Nat.pos_of_ne_zero h
  unfold Term.mag low high
  rw [← eval_arg]
  constructor
  · apply (round_down hd).trans
    rw [Nat.cast_mul]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (lowExp_le _) (Nat.cast_nonneg t.num)) hd.le).trans
    exact le_of_eq (by ring)
  · apply le_trans _ (round_up hd)
    rw [Nat.cast_mul]
    apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_highExp _) (Nat.cast_nonneg t.num)) hd.le)
    exact le_of_eq (by ring)

def small (t u : Term) (a : ℤ) : ℤ :=
  if t.neg == u.neg then (↑(low t a * low u (-a)):ℤ) else -(↑(high t a * high u (-a)):ℤ)
def big (t u : Term) (a : ℤ) : ℤ :=
  if t.neg == u.neg then (↑(high t a * high u (-a)):ℤ) else -(↑(low t a * low u (-a)):ℤ)

theorem both (t u : Term) (a : ℤ) :
    (small t u a:ℝ) ≤ (D:ℝ)^2 * (t.eval (val a)*u.eval (-val a)) ∧
    (D:ℝ)^2 * (t.eval (val a)*u.eval (-val a)) ≤ big t u a := by
  obtain ⟨ht,ht'⟩ := limits t a
  obtain ⟨hu,hu'⟩ := limits u (-a)
  rw [show val (-a) = -val a by simp [val,neg_div]] at hu hu'
  have h := mul_le_mul ht hu (by positivity) ((Nat.cast_nonneg _).trans ht)
  have h' := mul_le_mul ht' hu' ((Nat.cast_nonneg _).trans hu) (by positivity)
  rw [mul_mul_mul_comm (D:ℝ), ← sq] at h h'
  cases et : t.neg <;> cases eu : u.neg <;>
    simp [small,big,Term.eval,et,eu] <;> first | exact ⟨h,h'⟩ | exact ⟨h',h⟩

def bound (a b : ℤ) (t u : Term) : ℤ :=
  if t.k = u.k then ((b-a)*small t u a) / (Q:ℤ)
  else if t.k < u.k then (small t u b - big t u a) / ((u.k:ℤ) - t.k)
  else (small t u a - big t u b) / ((t.k:ℤ) - u.k)

def sums (a b : ℤ) (L K : List Term) : ℤ :=
  (L.map (fun t => (K.map (bound a b t)).sum)).sum

end WittABC.Project11.Laurent
