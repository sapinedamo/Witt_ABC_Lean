import WittABC.ExcessMultiplicities.Slack
import WittABC.ExcessMultiplicities.Reduced

/-!
Height, Lemma 8.1. Sum the per-prime loss using the same deletion
probabilities for all three inputs. The marking and reassignment
arguments are separate from this deterministic weighted inequality.
-/
namespace WittABC.Excess
open Real Finset WittABC.Height

/-- The logarithmic excess of one positive integer after weighting each
prime by its potential one-step reassignment. -/
theorem factorSlack {r x : ℕ} (hr : 2 ≤ r) (hx : x ≠ 0) :
    ((r : ℝ)-1)/(r+1) * (log x - log (radical x)) ≤
      ∑ e ∈ Icc 1 r, ((e : ℝ)-1-(weight r e : ℝ)) * log (u r x e) := by
  have hp (p : ℕ) (h : p ∈ x.primeFactors) : (p : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero
  have hval : log x = ∑ p ∈ x.primeFactors, (x.factorization p : ℝ) * log p := by
    have hl := congrArg (fun n : ℕ => log n) (Nat.prod_primeFactors_pow_factorization hx)
    simp only [Nat.cast_prod, Nat.cast_pow] at hl
    rw [hl, Real.log_prod (fun p h => pow_ne_zero _ (hp p h))]
    simp only [Real.log_pow]
  have hrad : log (radical x) = ∑ p ∈ x.primeFactors, log p := by
    unfold radical
    rw [Nat.cast_prod, Real.log_prod hp]
  rw [logFactors hr, hval, hrad, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine sum_le_sum fun p h => ?_
  obtain ⟨hprime, hdvd, hne⟩ := Nat.mem_primeFactors.mp h
  have hv : 1 ≤ x.factorization p := hprime.factorization_pos_of_dvd hne hdvd
  rw [← sub_one_mul, sub_mul _ (weight r _ : ℝ)]
  exact primeLogSlack hr hv p

/-- The combined score before the common choice of marked indices. -/
theorem combinedSlack (t : Triple) {r : ℕ} (hr : 2 ≤ r) :
    ((r : ℝ)-1)/(r+1) * (log ((t.a : ℝ)*t.b*t.c) - t.W) ≤
      ∑ e ∈ Icc 1 r, ((e : ℝ)-1-(weight r e : ℝ)) *
        (log (u r t.a e) + log (u r t.b e) + log (u r t.c e)) := by
  have ha : 0 < (t.a : ℝ) := by exact_mod_cast t.a_pos
  have hb : 0 < (t.b : ℝ) := by exact_mod_cast t.b_pos
  have hc : t.c ≠ 0 := Nat.cast_ne_zero.mp t.c_pos.ne'
  rw [log_mul (mul_pos ha hb).ne' t.c_pos.ne', log_mul ha.ne' hb.ne', tripleRadical]
  simp only [mul_add, Finset.sum_add_distrib]
  linarith only [factorSlack hr t.a_pos.ne', factorSlack hr t.b_pos.ne', factorSlack hr hc]

#print axioms factorSlack
#print axioms combinedSlack
end WittABC.Excess
