import WittABC.Campana.RowsExtra
import WittABC.Campana.Charts334
import WittABC.Campana.Slots334

/-!
S. Pineda Montoya, *A one-row Witt transfer and height bounds for weak
Campana sums of type (3, 3, 4)*, 16 December 2026, Lemma 3.3, (3.2)–(3.4).

The threshold divides the power t in each of the three placements of each row.
This gives the quotient needed for the low jets. The Frobenius and carry
estimates use the same coefficient filtration as the (3,3,4) construction.
-/

noncomputable section
namespace WittABC.Campana.Extra.Assembly
open Polynomial Finset
open ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open OneRow (RingAt base slotOne lifted base_dvd slotOne_dvd hom hom_direct
  sumCarry LowOrder low_frobenius)

variable {r : Row}

section Order
variable {m : Fin 3 → ℕ} {i : Fin 3} {p e d j b h : ℕ}

private theorem row_identities (hm : Signature r m) (i : Fin 3) :
    1 ≤ G r m i ∧ m i * (r.t / m i) = r.t ∧ G r m i + r.t / m i = r.t := by
  cases r <;> rcases hm with rfl | rfl | rfl <;> fin_cases i <;> decide

private theorem fibre_budget (hm : Signature r m) (he : m i ≤ e) :
    e * G r m i ≤ r.t * (e - 1) := by
  obtain ⟨_, hmultiples, hsum⟩ := row_identities hm i
  have h : e * G r m i + r.t ≤ e * r.t := calc
    _ = e * G r m i + m i * (r.t / m i) := by rw [hmultiples]
    _ ≤ e * G r m i + e * (r.t / m i) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
    _ = _ := by rw [← Nat.mul_add, hsum]
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm r.t e]
  omega

private theorem floor_budget (hm : Signature r m) (hj : j ≤ r.t) :
    r.t * (G r m i + j / m i) ≤ (r.t-j) * G r m i + r.t*j := by
  obtain ⟨_, hmultiples, hsum⟩ := row_identities hm i
  have h : r.t * (j / m i) ≤ j * (r.t / m i) := calc
    _ = m i * (r.t / m i) * (j / m i) := by rw [hmultiples]
    _ = m i * (j / m i) * (r.t / m i) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
  rw [Nat.mul_add]
  refine (Nat.add_le_add_left h _).trans (le_of_eq ?_)
  calc
    _ = (r.t-j+j) * G r m i + j * (r.t / m i) := by rw [Nat.sub_add_cancel hj]
    _ = (r.t-j) * G r m i + (G r m i + r.t / m i) * j := by ring
    _ = _ := by rw [hsum]

private theorem base_budget (hd : G r m i * p ≤ r.t*d)
    (hb : (r.t-j)*d ≤ b) : (r.t-j) * (G r m i * p) ≤ r.t*b := by
  calc
    _ ≤ (r.t-j)*(r.t*d) := Nat.mul_le_mul_left _ hd
    _ = r.t*((r.t-j)*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hb

/-- Direct order of a term with b copies of the moving base and j determinants. -/
private theorem direct_order (hm : Signature r m) (he : m i ≤ e)
    (hd : G r m i * p ≤ r.t*d) (hj : j ≤ r.t) (hb : (r.t-j)*d ≤ b) :
    e * p * G r m i ≤ e * b + j * (p * (e - 1)) := by
  apply Nat.le_of_mul_le_mul_left _ r.t_pos
  calc
    _ = e * ((r.t-j) * (G r m i * p)) + j * p * (e * G r m i) := by
      conv_lhs => lhs; rw [← Nat.sub_add_cancel hj]
      ring
    _ ≤ e * (r.t*b) + j * p * (r.t*(e-1)) := Nat.add_le_add
      (Nat.mul_le_mul_left _ (base_budget hd hb))
      (Nat.mul_le_mul_left _ (fibre_budget hm he))
    _ = _ := by ring

/-- Carry terms gain p units before coefficient extraction.
The loss of e*h leaves the full last-column exponent. -/
private theorem carry_order (hm : Signature r m) (he : m i ≤ e)
    (hd : G r m i * p ≤ r.t*d) (hj : j ≤ r.t) (hb : (r.t-j)*d ≤ b)
    (hh : h < p) :
    p * ((G r m i - 1)*e + 1) ≤ e*b + j*(p*(e-1)) + p - e*h := by
  have hG := (row_identities hm i).1
  have hq := direct_order hm he hd hj hb
  have heh := Nat.mul_le_mul_left e hh.le
  have hid : p * ((G r m i - 1)*e + 1) + e*p = e*p*G r m i + p := by
    calc
      _ = e * p * (G r m i - 1 + 1) + p := by ring
      _ = _ := by rw [Nat.sub_add_cancel hG]
  omega

/-- Without a carry the remainder term only loses j mod m_i. -/
private theorem no_carry_order (hm : Signature r m) (he : m i ≤ e) (hp : 0 < p)
    (hd : G r m i * p ≤ r.t*d) (hj : j ≤ r.t) (hb : (r.t-j)*d ≤ b) :
    (G r m i - 1)*e + 1 ≤ e*(b/p) + j*(e-1) := by
  have hlo := hm.lower i
  have hG := (row_identities hm i).1
  have hfloor := floor_budget (i := i) hm hj
  have hdiv : G r m i + j / m i ≤ b / p + j := by
    rw [← Nat.add_mul_div_left b j hp, Nat.le_div_iff_mul_le hp]
    apply Nat.le_of_mul_le_mul_left _ r.t_pos
    calc
      _ = r.t * (G r m i + j / m i) * p := by ring
      _ ≤ ((r.t-j) * G r m i + r.t*j) * p := Nat.mul_le_mul_right _ hfloor
      _ = (r.t-j) * (G r m i * p) + r.t * (p*j) := by ring
      _ ≤ r.t*b + r.t*(p*j) := Nat.add_le_add_right (base_budget hd hb) _
      _ = _ := by ring
  have hf := Nat.mul_le_mul_left e hdiv
  rw [Nat.mul_add, Nat.mul_add e (b/p)] at hf
  have hsum : j + 1 ≤ e * (j / m i) + e := by
    have h1 := Nat.mod_add_div j (m i)
    have h2 := Nat.mod_lt j (show 0 < m i by omega)
    have h3 := Nat.mul_le_mul_right (j / m i) he
    omega
  have heq : (G r m i - 1)*e + e = e * G r m i := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hG, Nat.mul_comm]
  have hjq : j*(e-1) + j = e*j := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ e by omega),
      Nat.mul_comm]
  omega

variable {R : Type*} [CommRing R] {g U : R} {P Q : R[X]}

private theorem moving_power (hu : g ^ e ∣ U) (b : ℕ) :
    LowOrder g e p (e*b) ((X + C U)^b) := by
  intro h hh
  rw [coeff_X_add_C_pow, ← Nat.mul_sub_left_distrib, pow_mul]
  exact (pow_dvd_pow_of_dvd hu _).mul_right _

/-- Lemma 3.3, (3.4) for one monomial in the sum chart. P is the
carry-free determinant. Q is its correction of lower weight at least ep. -/
private theorem low_jet_divisibility [CharP R p] [Fact p.Prime]
    (hm : Signature r m) (he : m i ≤ e) (hd : G r m i * p ≤ r.t*d)
    (hj : j ≤ r.t) (hb : (r.t-j)*d ≤ b) (hh : h < p)
    (hu : g ^ e ∣ U) (hP : LowOrder g 0 p (p*(e-1)) P)
    (hQ : LowOrder g e p (e*p) Q) :
    g ^ (p*((G r m i-1)*e+1)) ∣ (((X+C U)^b * (P+Q)^j).coeff h) := by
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
  have hw : p*((G r m i-1)*e+1) ≤ e*(p*(b/p)) + j*(p*(e-1)) := by
    apply (Nat.mul_le_mul_left p (no_carry_order hm he hp hd hj hb)).trans
    exact le_of_eq (by ring)
  rw [← Nat.add_assoc] at hcarry
  have hc := (pow_dvd_pow g (carry_order hm he hd hj hb hh)).trans hcarry
  have result := hc.add ((pow_dvd_pow g hw).trans hplain)
  rw [← coeff_add, ← mul_add, sub_add_cancel] at result
  exact result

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
private theorem direct_column_term (hm : Signature r m) (he : m i ≤ e)
    (hd : G r m i * p ≤ r.t*d) (hj : j ≤ r.t) (hb : (r.t-j)*d ≤ b)
    (hu : g ^ e ∣ U) {U₁ : R} (hu₁ : g ^ (p*(e-1)) ∣ U₁) (Y Y₁ : R) :
    g ^ (e*p*G r m i) ∣ U^b * (Y^p * U₁ - U^p * Y₁)^j := by
  apply (pow_dvd_pow g (direct_order hm he hd hj hb)).trans
  rw [pow_add, pow_mul, Nat.mul_comm j, pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hu _) (pow_dvd_pow_of_dvd (fibre_order hu hu₁ Y Y₁) _)

/-- The actual length-two sum-chart determinant, with the carry of U + T
written in homogeneous coordinates. This includes the T^p part of Frobenius.
The conclusion is the power in (3.4) for each individual base factor. -/
private theorem sum_column_term [CharP R p] [Fact p.Prime] (hm : Signature r m) (he : m 2 ≤ e)
    (hd : G r m 2 * p ≤ r.t*d) (hj : j ≤ r.t) (hb : (r.t-j)*d ≤ b) (hh : h < p)
    (hu : g ^ e ∣ U) {U₁ : R} (hu₁ : g ^ (p*(e-1)) ∣ U₁)
    (Y Y₁ : R) (a : ℕ → R) :
    g ^ (p*((G r m 2-1)*e+1)) ∣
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

end Order

private theorem power_terms {R : Type} [CommRing R] (t d : ℕ) (U A B L : R) :
    (U^d * A + B*L)^t =
      ∑ j ∈ range (t+1), U^((t-j)*d) * L^j * (B^j * A^(t-j) * t.choose j) := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.mul_comm (t-j), pow_mul, mul_pow, mul_pow]
  ac_rfl

private theorem direct_power {R : Type} [CommRing R] {m : Fin 3 → ℕ} {i : Fin 3}
    {p e d : ℕ} (hm : Signature r m) (he : m i ≤ e) (hd : G r m i * p ≤ r.t*d)
    {g U U₁ : R} (hu : g ^ e ∣ U) (hu₁ : g ^ (p*(e-1)) ∣ U₁) (Y Y₁ A B : R) :
    g ^ (e*p*G r m i) ∣ (U^d * A + B * (Y^p * U₁ - U^p * Y₁))^r.t := by
  rw [power_terms]
  apply Finset.dvd_sum
  intro j hj
  exact (direct_column_term hm he hd (Nat.le_of_lt_succ (mem_range.mp hj)) le_rfl
    hu hu₁ Y Y₁).mul_right _

theorem direct_dvd {m : Fin 3 → ℕ} {p : ℕ} [Fact p.Prime] {e d₀ d₁ : ℕ}
    {A B : (PrimeFieldClosure p)[X]} (hm : Signature r m) (hd : d₀+d₁ ≤ e)
    (ha : A.natDegree ≤ e-d₁) (hx : X^d₀ ∣ A)
    (h0 : G r m 0*p ≤ r.t*d₀) (h1 : G r m 1*p ≤ r.t*d₁) (i : Fin 3) (hi : i ≠ 2)
    (j : Fin (m i)) :
    (MvPolynomial.X (⟨(⟨i,j⟩,0),Nat.zero_lt_succ 1⟩ : elimInr (fun _ : Slot m => 2)) :
      RingAt m p) ^ ((m i+j.val)*p*G r m i) ∣ lifted m p e A B ^ r.t := by
  obtain ⟨Q,_,hQ⟩ := hom_direct hd ha hx
  let x := base m p 0
  let y := base m p 1
  let x₁ := slotOne m p 0
  let y₁ := slotOne m p 1
  let a := hom (e-d₀-d₁) Q x y
  let b := hom (e-2*p) B x y
  change _ ∣ (hom e A x y + b*(y^p*x₁ - x^p*y₁))^r.t
  rw [hQ x y]
  change _ ∣ (x^d₀*y^d₁*a + b*(y^p*x₁ - x^p*y₁))^r.t
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl|rfl
  · rw [mul_assoc (x^d₀)]
    exact direct_power hm (Nat.le_add_right _ j.val) h0 (base_dvd m p 0 j)
      (slotOne_dvd m p 0 j) y y₁ (y^d₁*a) b
  · rw [show x^d₀*y^d₁*a + b*(y^p*x₁ - x^p*y₁) =
      y^d₁*(x^d₀*a) + (-b)*(x^p*y₁ - y^p*x₁) by ring]
    exact direct_power hm (Nat.le_add_right _ j.val) h1 (base_dvd m p 1 j)
      (slotOne_dvd m p 1 j) x x₁ (x^d₀*a) (-b)

theorem sum_dvd {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    {m : Fin 3 → ℕ} {e d h : ℕ} (hm : Signature r m) (he : m 2 ≤ e)
    (hd : G r m 2 * p ≤ r.t*d) (hh : h < p) {g U U₁ : R} (hu : g ^ e ∣ U)
    (hu₁ : g ^ (p*(e-1)) ∣ U₁) (Y Y₁ : R) (a : ℕ → R) (A B : R) :
    g^(p*((G r m 2-1)*e+1)) ∣ ((((X+C U)^d * C A + C B *
      (C (Y^p) * (C U₁ - sumCarry p U a) - (X+C U)^p * C Y₁))^r.t).coeff h) := by
  rw [power_terms, finsetSum_coeff]
  apply Finset.dvd_sum
  intro j hj
  let z := B^j * A^(r.t-j) * r.t.choose j
  have hz : C B^j * C A^(r.t-j) * r.t.choose j = C z := by
    simp [z]
  rw [hz, coeff_mul_C]
  exact (sum_column_term hm he hd (Nat.le_of_lt_succ (mem_range.mp hj))
    le_rfl hh hu hu₁ Y Y₁ a).mul_right _

#print axioms direct_dvd
#print axioms sum_dvd

end WittABC.Campana.Extra.Assembly
