import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Transport A.3, Step 5. Work with divisibility throughout, including
the case of zero images. The determinant alone has an exact finite order. -/
namespace WittABC.Generic
variable {R : Type*} [CommRing R] [IsDomain R] {τ x y : R} {e n p b : ℕ}

/-- If the p-th power has more than pj factors of τ, the base
has at least j+1 factors. -/
theorem peelPower (ht : Prime τ) (j : ℕ)
    (h : τ ^ (j*p+1) ∣ y^p) : τ ^ (j+1) ∣ y := by
  induction j with
  | zero =>
    simp only [zero_mul, zero_add, pow_one] at h ⊢
    exact ht.dvd_of_dvd_pow h
  | succ j ih =>
    have hle : j*p+1 ≤ (j+1)*p+1 := by rw [Nat.succ_mul]; omega
    obtain ⟨z, rfl⟩ := ih ((pow_dvd_pow _ hle).trans h)
    rw [mul_pow, ← pow_mul, pow_succ τ ((j+1)*p)] at h
    have hd : τ ∣ z^p := (mul_dvd_mul_iff_left (pow_ne_zero _ ht.ne_zero)).mp h
    rw [pow_succ τ (j+1)]
    exact mul_dvd_mul_left _ (ht.dvd_of_dvd_pow hd)

/-- The ceiling of the nonnegative residual order divided by p. -/
def nextOrder (n a p : ℕ) : ℕ := ((n-a)+(p-1))/p

theorem nextOrder_bound (n a : ℕ) (hp : 0 < p) :
    n ≤ p * nextOrder n a p + a := by
  unfold nextOrder
  have := Nat.div_add_mod ((n-a)+(p-1)) p
  have := Nat.mod_lt ((n-a)+(p-1)) hp
  omega

/-- Remove a multiplier of exact order e raised to b, then take a p-th
root in the divisibility bound. No nonvanishing assumption on y is needed. -/
theorem peelOrder (ht : Prime τ) (hp : 0 < p)
    (hx : τ ^ e ∣ x) (hx' : ¬ τ ^ (e+1) ∣ x)
    (h : τ ^ n ∣ x^b * y^p) : τ ^ nextOrder n (e*b) p ∣ y := by
  obtain ⟨u, rfl⟩ := hx
  have hu : ¬ τ ∣ u := fun h' => hx' (by rw [pow_succ]; exact mul_dvd_mul_left _ h')
  have hub : ¬ τ ∣ u ^ b := fun h' => hu (ht.dvd_of_dvd_pow h')
  rw [mul_pow, ← pow_mul, mul_comm _ (u ^ b), mul_assoc] at h
  have hv := ht.pow_dvd_of_dvd_mul_left _ hub h
  cases hk : nextOrder n (e*b) p with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ j =>
    have hm := Nat.div_mul_le_self ((n-e*b)+(p-1)) p
    unfold nextOrder at hk
    rw [hk, Nat.succ_mul] at hm
    have hle : e*b + (j*p+1) ≤ n := by omega
    have hdiv := (pow_dvd_pow τ hle).trans hv
    rw [pow_add] at hdiv
    exact peelPower ht j ((mul_dvd_mul_iff_left (pow_ne_zero _ ht.ne_zero)).mp hdiv)

/-- Accumulate the geometric loss, retaining the subtraction of one
from p^ν until the last comparison. -/
theorem descentRecurrence {k t ν a : ℕ} (hp : 1 < p)
    (h : n ≤ p*k+a)
    (ht : (p-1)*k ≤ p^ν*((p-1)*t) + (p^ν-1)*a) :
    (p-1)*n ≤ p^(ν+1)*((p-1)*t) + (p^(ν+1)-1)*a := by
  have hpν : 0 < p^ν := pow_pos (by omega) _
  have he : p^(ν+1)-1 = p*(p^ν-1)+(p-1) := by
    rw [pow_succ', Nat.mul_sub, Nat.mul_one]
    have hle := Nat.mul_le_mul_left p hpν
    omega
  calc
    _ ≤ (p-1)*(p*k+a) := Nat.mul_le_mul_left _ h
    _ = p*((p-1)*k)+(p-1)*a := by ring
    _ ≤ p*(p^ν*((p-1)*t) + (p^ν-1)*a)+(p-1)*a :=
      Nat.add_le_add_right (Nat.mul_le_mul_left p ht) _
    _ = _ := by rw [he, pow_succ']; ring

#print axioms peelPower
#print axioms nextOrder_bound
#print axioms peelOrder
#print axioms descentRecurrence
end WittABC.Generic
