import WittABC.ExcessMultiplicities.Factorization
import Mathlib.Tactic.FieldSimp

/-!
Height §7, first and second arithmetic rows. These results construct the
array and prove its margins from a radical deficit. They do not assume
nor prove arithmetic vanishing or the certificate membership statement.
-/
namespace WittABC.Excess

open Real Finset
noncomputable section

theorem improvement {r : ℕ} (hr : 2 ≤ r) (x : ℕ) :
    ((r : ℝ)-1)/(r+1) * (log x - log (radical x)) -
      ((1-2/(r : ℝ))*log x - log (radical x)) =
    2/((r : ℝ)*(r+1))*log x + 2/((r : ℝ)+1)*log (radical x) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  field_simp
  ring

theorem strictImprovement {r x : ℕ} (hr : 2 ≤ r) (hx : 1 < x) :
    (1-2/(r : ℝ))*log x - log (radical x) <
      ((r : ℝ)-1)/(r+1) * (log x - log (radical x)) := by
  rw [← sub_pos, improvement hr]
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (log_pos (by exact_mod_cast hx)))
    (mul_nonneg (by positivity) (log_natCast_nonneg _))

theorem crossFactors {x y : ℕ} (h : Nat.Coprime x y) (r e f : ℕ) :
    Nat.Coprime (u r x e) (u r y f) := by
  unfold u
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have h₁ := (mem_filter.mp hp).1
  have h₂ := (mem_filter.mp hq).1
  exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors h₁)
    (Nat.prime_of_mem_primeFactors h₂) fun he =>
      Finset.disjoint_left.mp h.disjoint_primeFactors h₁ (he.symm ▸ h₂)

theorem logRadical {x y : ℕ} (h : Nat.Coprime x y) :
    log (radical (x*y)) = log (radical x) + log (radical y) := by
  have pos (n : ℕ) : 0 < (radical n : ℝ) := by
    unfold radical
    exact_mod_cast prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have eq : radical (x*y) = radical x * radical y := by
    unfold radical
    rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]
  rw [eq, Nat.cast_mul, log_mul (pos x).ne' (pos y).ne']

theorem pairwise (t : Triple) : Nat.Coprime t.a t.c ∧ Nat.Coprime t.b t.c := by
  rw [← t.sum]
  exact ⟨Nat.coprime_self_add_right.mpr t.coprime, Nat.coprime_add_self_right.mpr t.coprime.symm⟩

theorem tripleRadical (t : Triple) :
    t.W = log (radical t.a) + log (radical t.b) + log (radical t.c) := by
  unfold Triple.W Triple.rad
  rw [logRadical ((pairwise t).1.mul_left (pairwise t).2), logRadical t.coprime]

/-- Natural subtraction here is the positive part in the first row. -/
def score (r d s x : ℕ) : ℝ :=
  ∑ e ∈ Icc 1 r, (↑((e-1)*d-4*s^2*e : ℕ) : ℝ) * log (u r x e)

theorem scoreLower {r x : ℕ} (hr : 2 ≤ r) (hx : x ≠ 0) (d s : ℕ) :
    ((r : ℝ)-1)/(r+1) * d * (log x - log (radical x)) -
      4*(s : ℝ)^2 * log x ≤ score r d s x := by
  let a := ((r : ℝ)-1)/(r+1)
  calc
    _ = d * (a * (log x - log (radical x))) - 4*(s : ℝ)^2 * log x := by unfold a; ring
    _ ≤ d * (∑ e ∈ Icc 1 r, ((e : ℝ)-1)*log (u r x e)) -
        4*(s : ℝ)^2 * (∑ e ∈ Icc 1 r, (e : ℝ)*log (u r x e)) :=
      sub_le_sub (mul_le_mul_of_nonneg_left (charge hr hx) (by positivity))
        (mul_le_mul_of_nonneg_left (budget hr hx) (by positivity))
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine sum_le_sum fun e he => ?_
      have he' := (Finset.mem_Icc.mp he).1
      have h : (↑((e-1)*d : ℕ) : ℝ) ≤ ↑((e-1)*d-4*s^2*e : ℕ) + (↑(4*s^2*e : ℕ) : ℝ) := by
        exact_mod_cast (show (e-1)*d ≤ (e-1)*d-4*s^2*e + 4*s^2*e by omega)
      rw [Nat.cast_mul, Nat.cast_sub he', Nat.cast_one, Nat.cast_mul (4*s^2),
        Nat.cast_mul 4, Nat.cast_pow, Nat.cast_ofNat] at h
      rw [← mul_assoc, ← mul_assoc, ← sub_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (log_natCast_nonneg _)

private theorem firstScalar {A j k N s d P H W : ℝ}
    (ha : 0 ≤ A) (ha' : A ≤ 1) (hk : 4 ≤ k) (hd : 0 ≤ d)
    (hh : 0 ≤ H) (hp : P ≤ 2*H) (hw : W ≤ (1-1/j)*H)
    (hc : N + 12*s^2 + 1 ≤ (2+1/j)*A*d) :
    d*P + (N-2*d)*H + 4*H/k ≤ A*d*(P+H-W) - 4*s^2*(P+H) := by
  have hw' := mul_le_mul_of_nonneg_left hw (show 0 ≤ A*d by positivity)
  have hslack := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ (1-A)*d+4*s^2 by have := sub_nonneg.mpr ha'; positivity)
  have hcost := mul_le_mul_of_nonneg_right hc hh
  have hk' : 4*H/k ≤ H := (div_le_iff₀ (by linarith : 0 < k)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_right hk hh])
  linarith only [hw', hslack, hcost, hk']

theorem firstRow (t : Triple) {r j k N d s : ℕ}
    (hr : 2 ≤ r) (hj : 2 ≤ j) (hk : 4 ≤ k)
    (h : j*(r+1)*(N+12*s^2+1) ≤ (2*j+1)*(r-1)*d)
    (hw : t.deficit (1/(j : ℝ))) :
    d * log ((t.a : ℝ)*t.b) + ((N : ℝ)-2*d)*t.H + 4*t.H/k ≤
      score r d s t.a + score r d s t.b + score r d s t.c := by
  let A := ((r : ℝ)-1)/(r+1)
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hc : (N : ℝ)+12*s^2+1 ≤ (2+1/(j : ℝ))*A*d := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)] at h'
    unfold A
    field_simp
    linarith
  have ha : 0 < (t.a : ℝ) := by exact_mod_cast t.a_pos
  have hb : 0 < (t.b : ℝ) := by exact_mod_cast t.b_pos
  have hp : log ((t.a : ℝ)*t.b) ≤ 2*t.H := by
    rw [log_mul ha.ne' hb.ne', two_mul]
    apply add_le_add
    · exact log_le_log ha (by exact_mod_cast (show t.a ≤ t.c by rw [← t.sum]; omega))
    · exact log_le_log hb (by exact_mod_cast (show t.b ≤ t.c by rw [← t.sum]; omega))
  refine le_trans (firstScalar (A := A) (k := k) (by
    exact div_nonneg (by linarith) (by positivity))
    ((div_le_iff₀ (by positivity : 0 < (r : ℝ)+1)).mpr (by linarith))
    (by exact_mod_cast hk) (by positivity) (log_natCast_nonneg _) hp hw hc) ?_
  have hc' : t.c ≠ 0 := by rw [← t.sum]; exact (Nat.add_pos_left t.a_pos _).ne'
  rw [log_mul ha.ne' hb.ne', tripleRadical, Triple.H]
  unfold A
  linarith only [scoreLower hr t.a_pos.ne' d s, scoreLower hr t.b_pos.ne' d s, scoreLower hr hc' d s]

theorem secondRow (t : Triple) (h : t.a ≤ t.b) (hh : 2 ≤ t.H)
    {k : ℕ} (hk : 4 ≤ k) (κ : ℕ) :
    2*(2*(κ : ℝ)+1)*t.H + 4*t.H/k ≤ (3*(κ : ℝ)+2) * log ((t.b : ℝ)*t.c) := by
  have hb : 0 < (t.b : ℝ) := by exact_mod_cast t.b_pos
  have hhalf : t.H ≤ 2*log t.b := by
    have hbc : (t.c : ℝ) ≤ 2*t.b := by exact_mod_cast (show t.c ≤ 2*t.b by rw [← t.sum]; omega)
    have hlog : t.H ≤ log (2*(t.b : ℝ)) := log_le_log t.c_pos hbc
    rw [log_mul (by norm_num) hb.ne'] at hlog
    linarith [Real.log_two_lt_d9]
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hfee : 4*t.H/k ≤ t.H := (div_le_iff₀ (by linarith : 0 < (k : ℝ))).mpr
    (by nlinarith [mul_le_mul_of_nonneg_right hk' (by linarith : 0 ≤ t.H)])
  rw [log_mul hb.ne' t.c_pos.ne']
  change _ ≤ (3*(κ : ℝ)+2) * (log t.b + t.H)
  nlinarith [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) κ),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) κ) (by linarith : 0 ≤ t.H)]

#print axioms improvement
#print axioms strictImprovement
#print axioms crossFactors
#print axioms logRadical
#print axioms pairwise
#print axioms tripleRadical
#print axioms scoreLower
#print axioms firstRow
#print axioms secondRow
end
end WittABC.Excess
