import WittABC.ExcessMultiplicities.Integer
import WittABC.Foundations.Towers
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators

/-!
Height §7.1, equations labelled eq:excess-factor and eq:excess-charge.
We group the exact prime valuations by the assigned exponent. Only the
u-factors must be pairwise coprime. The residual w may share primes.
-/
namespace WittABC.Excess

open Real Finset

def w (r x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors, p ^ residual r (x.factorization p)

def u (r x e : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors with exponent r (x.factorization p) = e,
    p ^ multiplicity r (x.factorization p)

theorem positive (r x e : ℕ) : 0 < w r x ∧ 0 < u r x e := by
  constructor
  · exact prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · exact prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

theorem disjointFactors (r x : ℕ) {e f : ℕ} (hne : e ≠ f) :
    Nat.Coprime (u r x e) (u r x f) := by
  unfold u
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  obtain ⟨hp, he⟩ := mem_filter.mp hp
  obtain ⟨hq, hf⟩ := mem_filter.mp hq
  refine Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq) ?_
  exact fun h => hne (he.symm.trans ((congrArg (fun i => exponent r (x.factorization i)) h).trans hf))

private theorem valPos {x p : ℕ} (hp : p ∈ x.primeFactors) : 1 ≤ x.factorization p := by
  obtain ⟨h, hd, hx⟩ := Nat.mem_primeFactors.mp hp
  exact h.factorization_pos_of_dvd hx hd

private theorem assigned {r x p : ℕ} (hr : 2 ≤ r) (hp : p ∈ x.primeFactors) :
    exponent r (x.factorization p) ∈ Icc 1 r := by
  obtain ⟨h₁, h₂, _⟩ := integer hr (valPos hp)
  exact mem_Icc.mpr ⟨h₁, h₂⟩

theorem factor {r x : ℕ} (hr : 2 ≤ r) (hx : x ≠ 0) :
    x = w r x * ∏ e ∈ Icc 1 r, (u r x e)^e := by
  have h : (∏ e ∈ Icc 1 r, (u r x e)^e) =
      ∏ p ∈ x.primeFactors, p ^ (exponent r (x.factorization p) * multiplicity r (x.factorization p)) := by
    refine Eq.trans ?_ (prod_fiberwise_of_maps_to (s := x.primeFactors) (t := Icc 1 r)
      (g := fun p => exponent r (x.factorization p)) (fun _ hp => assigned hr hp)
      (fun p => p ^ (exponent r (x.factorization p) * multiplicity r (x.factorization p))))
    apply prod_congr rfl
    intro e _
    unfold u
    rw [← Finset.prod_pow]
    refine prod_congr rfl fun p hp => ?_
    rw [(mem_filter.mp hp).2, ← pow_mul, Nat.mul_comm (multiplicity r (x.factorization p)) e]
  rw [h, w, ← Finset.prod_mul_distrib]
  refine (Nat.prod_primeFactors_pow_factorization hx).trans (prod_congr rfl fun p hp => ?_)
  obtain ⟨_, _, _, _, hv, _⟩ := integer hr (valPos hp)
  rw [← pow_add, Nat.add_comm, ← hv]

private theorem logPowers (s : Finset ℕ) (a : ℕ → ℕ) (hs : ∀ p ∈ s, p ≠ 0) :
    log (↑(∏ p ∈ s, p ^ a p : ℕ) : ℝ) = ∑ p ∈ s, (a p : ℝ) * log p := by
  simp only [Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hs p hp)))]
  simp only [Real.log_pow]

theorem logFactors {r : ℕ} (hr : 2 ≤ r) (x : ℕ) (b : ℕ → ℝ) :
    (∑ e ∈ Icc 1 r, b e * log (u r x e)) =
      ∑ p ∈ x.primeFactors, b (exponent r (x.factorization p)) *
        (multiplicity r (x.factorization p) : ℝ) * log p := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s := x.primeFactors) (t := Icc 1 r)
    (g := fun p => exponent r (x.factorization p)) (fun _ hp => assigned hr hp)
    (fun p => b (exponent r (x.factorization p)) * (multiplicity r (x.factorization p) : ℝ) * log p))
  refine sum_congr rfl fun e _ => ?_
  unfold u
  rw [logPowers _ _ (fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero),
    Finset.mul_sum]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2, mul_assoc]

private theorem logValue {x : ℕ} (hx : x ≠ 0) :
    log x = ∑ p ∈ x.primeFactors, (x.factorization p : ℝ) * log p := by
  exact (congrArg (fun n : ℕ => log n) (Nat.prod_primeFactors_pow_factorization hx)).trans
    (logPowers _ _ (fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero))

theorem budget {r x : ℕ} (hr : 2 ≤ r) (hx : x ≠ 0) :
    (∑ e ∈ Icc 1 r, (e : ℝ) * log (u r x e)) ≤ log x := by
  rw [logFactors hr, logValue hx]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg p)
  obtain ⟨_, _, _, _, hv, _⟩ := integer hr (valPos hp)
  exact_mod_cast (show exponent r (x.factorization p) * multiplicity r (x.factorization p)
      ≤ x.factorization p from (Nat.le_add_right _ _).trans (le_of_eq hv.symm))

theorem charge {r x : ℕ} (hr : 2 ≤ r) (hx : x ≠ 0) :
    ((r : ℝ)-1)/((r : ℝ)+1) * (log x - log (radical x)) ≤
      ∑ e ∈ Icc 1 r, ((e : ℝ)-1) * log (u r x e) := by
  have hr' : 0 < (r : ℝ)+1 := by positivity
  have hrad : log (radical x) = ∑ p ∈ x.primeFactors, log p := by
    unfold radical
    rw [Nat.cast_prod, Real.log_prod (fun p hp =>
      Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  rw [logFactors hr, logValue hx, hrad, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hv := valPos hp
  obtain ⟨he, _, _, _, _, bound⟩ := integer hr hv
  have h : ((r : ℝ)-1) * ((x.factorization p : ℝ)-1) ≤
      ((r : ℝ)+1) * (((exponent r (x.factorization p) : ℝ)-1) *
        (multiplicity r (x.factorization p) : ℝ)) := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr bound
    push_cast [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_sub hv, Nat.cast_sub he] at h'
    exact h'
  rw [← sub_one_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg p)
  rw [div_mul_eq_mul_div, div_le_iff₀ hr', mul_comm _ ((r : ℝ)+1)]
  exact h

#print axioms positive
#print axioms disjointFactors
#print axioms factor
#print axioms logFactors
#print axioms budget
#print axioms charge
end WittABC.Excess
