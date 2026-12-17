import WittABC.Campana.Transfer334
import Mathlib.Data.Nat.Choose.Lucas

/-! Campana Lemma 3.3, coefficient orders at a fixed base variable g.
Writing T for the increment, work in R[T] with any characteristic-p
coefficient ring R, including the ring of all remaining slot variables.
The high side starts at T^p. The output below controls the complementary
range 0 ≤ h < p of (3.4), including every term containing a carry. -/

namespace WittABC.Campana.OneRow

open Polynomial

variable {m : Fin 3 → ℕ} {i : Fin 3} {p e d j b h : ℕ}

private theorem fibre_budget (hm : Signature m) (he : m i ≤ e) :
    e * G m i ≤ 24 * (e - 1) := by
  have hlo := hm.lower i
  have hhi := hm.upper i
  unfold G
  split <;> omega

private theorem base_budget (hd : G m i * p ≤ 24*d)
    (hb : (24-j)*d ≤ b) : (24-j) * (G m i * p) ≤ 24*b := by
  calc
    _ ≤ (24-j)*(24*d) := Nat.mul_le_mul_left _ hd
    _ = 24*((24-j)*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hb

/-- Direct order of a term with b copies of the moving base and j determinants. -/
theorem direct_order (hm : Signature m) (he : m i ≤ e)
    (hd : G m i * p ≤ 24*d) (hj : j ≤ 24) (hb : (24-j)*d ≤ b) :
    e * p * G m i ≤ e * b + j * (p * (e - 1)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 24 by decide)
  calc
    _ = e * ((24-j) * (G m i * p)) + j * p * (e * G m i) := by
      conv_lhs => lhs; rw [← Nat.sub_add_cancel hj]
      ring
    _ ≤ e * (24*b) + j * p * (24*(e-1)) := Nat.add_le_add
      (Nat.mul_le_mul_left _ (base_budget hd hb))
      (Nat.mul_le_mul_left _ (fibre_budget hm he))
    _ = _ := by ring

/-- Carry terms gain p units before coefficient extraction.
The loss of e*h leaves the full last-column exponent. -/
theorem carry_order (hm : Signature m) (he : m i ≤ e)
    (hd : G m i * p ≤ 24*d) (hj : j ≤ 24) (hb : (24-j)*d ≤ b)
    (hh : h < p) :
    p * ((G m i - 1)*e + 1) ≤ e*b + j*(p*(e-1)) + p - e*h := by
  have hG : 1 ≤ G m i := by unfold G; split <;> decide
  have hq := direct_order hm he hd hj hb
  have heh := Nat.mul_le_mul_left e hh.le
  have hid : p * ((G m i - 1)*e + 1) + e*p = e*p*G m i + p := by
    calc
      _ = e * p * (G m i - 1 + 1) + p := by ring
      _ = _ := by rw [Nat.sub_add_cancel hG]
  omega

/-- Without a carry the remainder term only loses j mod m_i. -/
theorem no_carry_order (hm : Signature m) (he : m i ≤ e) (hp : 0 < p)
    (hd : G m i * p ≤ 24*d) (hj : j ≤ 24) (hb : (24-j)*d ≤ b) :
    (G m i - 1)*e + 1 ≤ e*(b/p) + j*(e-1) := by
  have hlo := hm.lower i
  have hhi := hm.upper i
  have hG : 1 ≤ G m i := by unfold G; split <;> decide
  have hfloor : 24 * (G m i + j / m i) ≤ (24-j) * G m i + 24*j := by
    have hc : m i = 3 ∨ m i = 4 := by omega
    rcases hc with h | h <;> simp only [G, h] <;> norm_num <;> omega
  have hdiv : G m i + j / m i ≤ b / p + j := by
    rw [← Nat.add_mul_div_left b j hp, Nat.le_div_iff_mul_le hp]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 24 by decide)
    calc
      _ = 24 * (G m i + j / m i) * p := by ring
      _ ≤ ((24-j) * G m i + 24*j) * p := Nat.mul_le_mul_right _ hfloor
      _ = (24-j) * (G m i * p) + 24 * (p*j) := by ring
      _ ≤ 24*b + 24*(p*j) := Nat.add_le_add_right (base_budget hd hb) _
      _ = _ := by ring
  have hf := Nat.mul_le_mul_left e hdiv
  rw [Nat.mul_add, Nat.mul_add e (b/p)] at hf
  have hsum : j + 1 ≤ e * (j / m i) + e := by
    have h1 := Nat.mod_add_div j (m i)
    have h2 := Nat.mod_lt j (show 0 < m i by omega)
    have h3 := Nat.mul_le_mul_right (j / m i) he
    omega
  have heq : (G m i - 1)*e + e = e * G m i := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hG, Nat.mul_comm]
  have hjq : j*(e-1) + j = e*j := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ e by omega),
      Nat.mul_comm]
  omega

section Low

variable {R : Type*} [CommRing R] {g U : R} {P Q : R[X]} {u v : ℕ}

/-- A lower order bound on all coefficients below the relation cutoff.
The increment has weight e and the base factor g has weight one. -/
def LowOrder (g : R) (e p u : ℕ) (P : R[X]) : Prop :=
  ∀ h, h < p → g ^ (u - e*h) ∣ P.coeff h

theorem LowOrder.weaken (ha : LowOrder g e p u P) (hvu : v ≤ u) :
    LowOrder g e p v P :=
  fun h hh => (pow_dvd_pow g (Nat.sub_le_sub_right hvu _)).trans (ha h hh)

theorem LowOrder.add (ha : LowOrder g e p u P) (hb : LowOrder g e p u Q) :
    LowOrder g e p u (P + Q) := by
  intro h hh
  rw [coeff_add]
  exact (ha h hh).add (hb h hh)

theorem LowOrder.mul (ha : LowOrder g e p u P) (hb : LowOrder g e p v Q) :
    LowOrder g e p (u+v) (P * Q) := by
  intro h hh
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro a hmem
  have heq := Finset.mem_antidiagonal.mp hmem
  have hd := mul_dvd_mul (ha a.1 (by omega)) (hb a.2 (by omega))
  rw [← pow_add] at hd
  apply Dvd.dvd.trans _ hd
  apply pow_dvd_pow
  rw [← heq, Nat.mul_add]
  omega

theorem LowOrder.pow (ha : LowOrder g e p u P) (n : ℕ) :
    LowOrder g e p (n*u) (P ^ n) := by
  induction n with
  | zero =>
    intro h hh
    simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul ha

private theorem moving_power (hu : g ^ e ∣ U) (b : ℕ) :
    LowOrder g e p (e*b) ((X + C U)^b) := by
  intro h hh
  rw [coeff_X_add_C_pow, ← Nat.mul_sub_left_distrib, pow_mul]
  exact (pow_dvd_pow_of_dvd hu _).mul_right _

/-- A low binomial coefficient vanishes if extracting that degree would
borrow from a p-th power. -/
theorem low_binomial_zero [CharP R p] [Fact p.Prime] (hh : h < p)
    (hrem : b % p < h) : (b.choose h : R) = 0 := by
  have hm := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := b) (k := h)
  rw [Nat.mod_eq_of_lt hh, Nat.choose_eq_zero_of_lt hrem, zero_mul] at hm
  exact (CharP.cast_eq_zero_iff R p _).mpr (Nat.modEq_zero_iff_dvd.mp hm)

theorem low_frobenius [CharP R p] [Fact p.Prime] (hu : g ^ e ∣ U) (b : ℕ) :
    LowOrder g 0 p (e * (p*(b/p))) ((X + C U)^b) := by
  intro h hh
  rw [coeff_X_add_C_pow, zero_mul, Nat.sub_zero]
  by_cases hrem : b % p < h
  · rw [low_binomial_zero hh hrem, mul_zero]
    exact dvd_zero _
  have hdiv : p*(b/p) ≤ b - h := by
    have := Nat.mod_add_div b p
    omega
  rw [pow_mul]
  exact ((pow_dvd_pow_of_dvd hu _).trans (pow_dvd_pow U hdiv)).mul_right _

/-- Separate all contributions with at least one carry by subtracting
the identical expression computed with the carry set to zero. -/
theorem LowOrder.carry_difference (hP : LowOrder g e p u P)
    (hQ : LowOrder g e p (u+p) Q) (j : ℕ) :
    LowOrder g e p (j*u + p) ((P+Q)^j - P^j) := by
  have hPQ := hP.add (hQ.weaken (Nat.le_add_right _ _))
  induction j with
  | zero =>
    intro h hh
    simp
  | succ j ih =>
    have he : (P+Q)^(j+1) - P^(j+1) =
        ((P+Q)^j - P^j) * P + (P+Q)^j * Q := by
      rw [pow_succ, pow_succ]
      ring
    rw [he, Nat.succ_mul]
    apply LowOrder.add
    · rw [show j*u+u+p = j*u+p+u by omega]
      exact ih.mul hP
    · rw [Nat.add_assoc]
      exact (hPQ.pow j).mul hQ

/-- Lemma 3.3, (3.4) for one monomial in the sum chart. P is the
carry-free determinant. Q is its correction of lower weight at least ep. -/
theorem low_jet_divisibility [CharP R p] [Fact p.Prime]
    (hm : Signature m) (he : m i ≤ e) (hd : G m i * p ≤ 24*d)
    (hj : j ≤ 24) (hb : (24-j)*d ≤ b) (hh : h < p)
    (hu : g ^ e ∣ U) (hP : LowOrder g 0 p (p*(e-1)) P)
    (hQ : LowOrder g e p (e*p) Q) :
    g ^ (p*((G m i-1)*e+1)) ∣ (((X+C U)^b * (P+Q)^j).coeff h) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hPe : LowOrder g e p (p*(e-1)) P := by
    intro l hl
    have h0 := hP l hl
    rw [zero_mul, Nat.sub_zero] at h0
    exact (pow_dvd_pow g (Nat.sub_le _ _)).trans h0
  have hQe : LowOrder g e p (p*(e-1)+p) Q := by
    have he1 := hm.lower i
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ e by omega),
      Nat.mul_comm]
    exact hQ
  have hcarry := ((moving_power hu b).mul (hPe.carry_difference hQe j)) h hh
  have hplain := ((low_frobenius hu b).mul (hP.pow j)) h hh
  rw [zero_mul, Nat.sub_zero] at hplain
  have hw : p*((G m i-1)*e+1) ≤ e*(p*(b/p)) + j*(p*(e-1)) := by
    apply (Nat.mul_le_mul_left p (no_carry_order hm he hp hd hj hb)).trans
    exact le_of_eq (by ring)
  rw [← Nat.add_assoc] at hcarry
  have hc := (pow_dvd_pow g (carry_order hm he hd hj hb hh)).trans hcarry
  have result := hc.add ((pow_dvd_pow g hw).trans hplain)
  rw [← coeff_add, ← mul_add, sub_add_cancel] at result
  exact result

/-- Write the homogeneous carry evaluated at (U,T) as a polynomial in T.
For the integral carry of Lemma 3.2, a r is the reduced coefficient of X^r.
The order argument works uniformly for every choice of the coefficients. -/
noncomputable def sumCarry (p : ℕ) (U : R) (a : ℕ → R) : R[X] :=
  ∑ l ∈ Finset.range (p+1), C (U ^ (p-l) * a (p-l)) * X ^ l

private theorem scaled_carry (hu : g ^ e ∣ U) (a : ℕ → R) (z : R) :
    LowOrder g e p (e*p) (C z * sumCarry p U a) := by
  intro l hl
  rw [coeff_C_mul]
  apply dvd_mul_of_dvd_right
  unfold sumCarry
  rw [finsetSum_coeff]
  apply Finset.dvd_sum
  intro s _
  rw [coeff_C_mul, coeff_X_pow]
  split
  · subst s
    rw [← Nat.mul_sub_left_distrib, pow_mul, mul_one]
    exact (pow_dvd_pow_of_dvd hu _).mul_right _
  · rw [mul_zero]
    exact dvd_zero _

private theorem fibre_order (hu : g ^ e ∣ U) {U₁ : R}
    (hu₁ : g ^ (p*(e-1)) ∣ U₁) (Y Y₁ : R) :
    g ^ (p*(e-1)) ∣ Y^p * U₁ - U^p * Y₁ := by
  apply (hu₁.mul_left _).sub
  apply dvd_mul_of_dvd_left
  have hd : p*(e-1) ≤ e*p := by
    rw [Nat.mul_comm e]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  apply (pow_dvd_pow _ hd).trans
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd hu _

/-- The two direct columns, term by term in the fibre expansion. -/
theorem direct_column_term (hm : Signature m) (he : m i ≤ e)
    (hd : G m i * p ≤ 24*d) (hj : j ≤ 24) (hb : (24-j)*d ≤ b)
    (hu : g ^ e ∣ U) {U₁ : R} (hu₁ : g ^ (p*(e-1)) ∣ U₁) (Y Y₁ : R) :
    g ^ (e*p*G m i) ∣ U^b * (Y^p * U₁ - U^p * Y₁)^j := by
  apply (pow_dvd_pow g (direct_order hm he hd hj hb)).trans
  rw [pow_add, pow_mul, Nat.mul_comm j, pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hu _) (pow_dvd_pow_of_dvd (fibre_order hu hu₁ Y Y₁) _)

/-- The actual length-two sum-chart determinant, with the carry of U + T
written in homogeneous coordinates. This includes the T^p part of Frobenius.
The conclusion is the power in (3.4) for each individual base factor. -/
theorem sum_column_term [CharP R p] [Fact p.Prime] (hm : Signature m) (he : m 2 ≤ e)
    (hd : G m 2 * p ≤ 24*d) (hj : j ≤ 24) (hb : (24-j)*d ≤ b) (hh : h < p)
    (hu : g ^ e ∣ U) {U₁ : R} (hu₁ : g ^ (p*(e-1)) ∣ U₁)
    (Y Y₁ : R) (a : ℕ → R) :
    g ^ (p*((G m 2-1)*e+1)) ∣
      (((X+C U)^b * (C (Y^p) * (C U₁ - sumCarry p U a) - (X+C U)^p * C Y₁)^j).coeff h) := by
  let P := C (Y^p * U₁ - U^p * Y₁) + X^p * C (-Y₁)
  have hP : LowOrder g 0 p (p*(e-1)) P := by
    intro l hl
    dsimp only [P]
    rw [zero_mul, Nat.sub_zero, coeff_add,
      coeff_X_pow_mul', ite_eq_right hl.not_ge, add_zero, coeff_C]
    split
    · exact fibre_order hu hu₁ Y Y₁
    · exact dvd_zero _
  have expand : C (Y^p) * (C U₁ - sumCarry p U a) - (X+C U)^p * C Y₁ =
      P + C (-(Y^p)) * sumCarry p U a := by
    dsimp only [P]
    rw [add_pow_char]
    simp only [map_sub, map_mul, map_pow, map_neg]
    ring
  rw [expand]
  exact low_jet_divisibility hm he hd hj hb hh hu hP (scaled_carry hu a _)

end Low

#print axioms direct_order
#print axioms carry_order
#print axioms no_carry_order
#print axioms LowOrder.weaken
#print axioms LowOrder.add
#print axioms LowOrder.mul
#print axioms LowOrder.pow
#print axioms low_binomial_zero
#print axioms low_frobenius
#print axioms LowOrder.carry_difference
#print axioms low_jet_divisibility
#print axioms direct_column_term
#print axioms sum_column_term

end WittABC.Campana.OneRow
