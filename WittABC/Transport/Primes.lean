import Mathlib.NumberTheory.Chebyshev

/-! Transport §13, prime supply. Adapted from OpenAI (Apache-2.0),
OAI.NumberTheory.ABC.Effective.Primes at 0a7d702. The standalone
real height replaces Params, whose original constants do not apply. -/
noncomputable section
namespace WittABC.Transport
open Real

def primePool (H : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊H ^ 100⌋₊).filter fun p => H ^ 50 ≤ p

theorem primePool_prime (H : ℝ) (p : ℕ) (hp : p ∈ primePool H) : p.Prime :=
  (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2

theorem primePool_iff (H : ℝ) (p : ℕ) :
    p ∈ primePool H ↔ H ^ 50 ≤ p ∧ (p:ℝ) ≤ H ^ 100 ∧ p.Prime := by
  rw [primePool, Finset.mem_filter, Nat.mem_primesLE, Nat.le_floor_iff ((by exact ⟨50, rfl⟩ : Even 100).pow_nonneg H)]
  tauto

theorem primes_up_to (x : ℝ) (h : 10000 ≤ x) :
    3 * x ^ 90 ≤ (Nat.primeCounting ⌊x ^ 100⌋₊ : ℝ) := by
  have hx : 1 ≤ x := le_trans (by norm_num) h
  have h100 : 1 < x ^ 100 := one_lt_pow₀ (lt_of_lt_of_le (by norm_num) h) (by decide)
  apply le_trans _ (Chebyshev.pi_ge' h100)
  rw [le_div_iff₀ (log_pos h100), log_pow, Nat.cast_ofNat]
  have hl := log_le_self (show 0 ≤ x from by linarith)
  have h1 : 3 * x ^ 90 * (100 * log x) ≤ 300 * x ^ 91 := by
    rw [show 300 * x ^ 91 = 3 * x ^ 90 * (100 * x) by ring]
    gcongr
  have h2 : log (x ^ 100 + 2) ≤ 3 + 100 * x := by
    calc
      _ ≤ log (3 * x ^ 100) := log_le_log (by positivity) (by linarith)
      _ ≤ _ := by
        rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
        linarith [log_le_self (show (0 : ℝ) ≤ 3 from by norm_num)]
  have h3 : (1/2 : ℝ) ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 from by norm_num)]
  have h4 : 10000 * x ^ 91 ≤ x ^ 100 := by
    rw [show x ^ 100 = x ^ 9 * x ^ 91 by ring]
    exact mul_le_mul_of_nonneg_right (h.trans (le_self_pow₀ hx (by decide))) (by positivity)
  linarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h100.le),
    show x ≤ x ^ 91 from le_self_pow₀ hx (by decide)]


theorem primePool_card {H : ℝ} (h : 10000 ≤ H) : H ^ 90 ≤ ((primePool H).card : ℝ) := by
  have h1 : 1 ≤ H := by linarith
  have hsub : Nat.primesLE ⌊H ^ 100⌋₊ ⊆ Finset.range ⌈H ^ 50⌉₊ ∪ primePool H := by
    intro p hp
    rw [Finset.mem_union, Finset.mem_range]
    exact or_iff_not_imp_left.mpr fun hn =>
      Finset.mem_filter.mpr ⟨hp, Nat.ceil_le.mp (not_lt.mp hn)⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  rw [Finset.card_range, Nat.primesLE_card_eq_primeCounting] at hc
  replace hc := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_add] at hc
  linarith [primes_up_to H h, Nat.ceil_lt_add_one (pow_nonneg (by linarith : 0 ≤ H) 50),
    pow_le_pow_right₀ h1 (by decide : 50 ≤ 90), one_le_pow₀ (n := 90) h1]


/-- The count needed by the OpenAI menu transfer lemma, at c = 1/(2m). -/
theorem primePool_budget {H w m T : ℝ} (h : 10000 ≤ H)
    (hw' : w ≤ H^14) (hm : 0 < m) (hm' : m ≤ H)
    (ht : 0 ≤ T) (ht' : T ≤ H^5) :
    (1 + (w+1)*300 / (1/(2*m))) * (10 * (T*H)) ≤ ((primePool H).card : ℝ) := by
  have h1 : 1 ≤ H := by linarith
  have h2 : 1 ≤ H^14 := one_le_pow₀ h1
  have h3 : 1 ≤ H^15 := one_le_pow₀ h1
  have h4 : 12010 ≤ H^69 := by
    have h' : H^2 ≤ H^69 := pow_le_pow_right₀ h1 (by decide)
    nlinarith
  have h5 : 1 + (w+1)*300 / (1/(2*m)) ≤ 1201 * H^15 := by
    rw [one_div, div_inv_eq_mul]
    calc
      _ ≤ 1 + (2 * H^14) * 300 * (2 * H) := by gcongr; linarith
      _ ≤ _ := by linarith
  calc
    _ ≤ (1201 * H^15) * (10 * (H^5 * H)) := by gcongr
    _ = 12010 * H^21 := by ring
    _ ≤ H^69 * H^21 := by gcongr
    _ = H^90 := by ring
    _ ≤ _ := primePool_card h

end WittABC.Transport
