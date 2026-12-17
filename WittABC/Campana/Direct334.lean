import WittABC.Campana.Charts334
import WittABC.Campana.Slots334

/-! Campana, Lemma 3.3, equations (3.2)–(3.4).
The binomial expansion isolates the moving powers and determinants
in each chart. Apply the order lemmas at every base variable. -/
noncomputable section
namespace WittABC.Campana.OneRow
open Polynomial Finset
open ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private theorem power_terms {R : Type} [CommRing R] (d : ℕ) (U A B L : R) :
    (U^d * A + B*L)^24 =
      ∑ j ∈ range (24+1), U^((24-j)*d) * L^j * (B^j * A^(24-j) * (24:ℕ).choose j) := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.mul_comm (24-j), pow_mul, mul_pow, mul_pow]
  ac_rfl

private theorem direct_power {R : Type} [CommRing R] {m : Fin 3 → ℕ} {i : Fin 3}
    {p e d : ℕ} (hm : Signature m) (he : m i ≤ e) (hd : G m i * p ≤ 24*d)
    {g U U₁ : R} (hu : g ^ e ∣ U) (hu₁ : g ^ (p*(e-1)) ∣ U₁) (Y Y₁ A B : R) :
    g ^ (e*p*G m i) ∣ (U^d * A + B * (Y^p * U₁ - U^p * Y₁))^24 := by
  rw [power_terms]
  apply Finset.dvd_sum
  intro j hj
  exact (direct_column_term hm he hd (Nat.le_of_lt_succ (mem_range.mp hj)) le_rfl
    hu hu₁ Y Y₁).mul_right _

theorem direct_dvd {m : Fin 3 → ℕ} {p : ℕ} [Fact p.Prime] {e d₀ d₁ : ℕ}
    {A B : (PrimeFieldClosure p)[X]} (hm : Signature m) (hd : d₀+d₁ ≤ e)
    (ha : A.natDegree ≤ e-d₁) (hx : X^d₀ ∣ A)
    (h0 : G m 0*p ≤ 24*d₀) (h1 : G m 1*p ≤ 24*d₁) (i : Fin 3) (hi : i ≠ 2)
    (j : Fin (m i)) :
    (MvPolynomial.X (⟨(⟨i,j⟩,0),Nat.zero_lt_succ 1⟩ : elimInr (fun _ : Slot m => 2)) :
      RingAt m p) ^ ((m i+j.val)*p*G m i) ∣ lifted m p e A B ^ 24 := by
  obtain ⟨Q,_,hQ⟩ := hom_direct hd ha hx
  let x := base m p 0
  let y := base m p 1
  let x₁ := slotOne m p 0
  let y₁ := slotOne m p 1
  let a := hom (e-d₀-d₁) Q x y
  let b := hom (e-2*p) B x y
  change _ ∣ (hom e A x y + b*(y^p*x₁ - x^p*y₁))^24
  rw [hQ x y]
  change _ ∣ (x^d₀*y^d₁*a + b*(y^p*x₁ - x^p*y₁))^24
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
    {m : Fin 3 → ℕ} {e d h : ℕ} (hm : Signature m) (he : m 2 ≤ e)
    (hd : G m 2 * p ≤ 24*d) (hh : h < p) {g U U₁ : R} (hu : g ^ e ∣ U)
    (hu₁ : g ^ (p*(e-1)) ∣ U₁) (Y Y₁ : R) (a : ℕ → R) (A B : R) :
    g^(p*((G m 2-1)*e+1)) ∣ ((((X+C U)^d * C A + C B *
      (C (Y^p) * (C U₁ - sumCarry p U a) - (X+C U)^p * C Y₁))^24).coeff h) := by
  rw [power_terms, finsetSum_coeff]
  apply Finset.dvd_sum
  intro j hj
  let z := B^j * A^(24-j) * (24:ℕ).choose j
  have hz : C B^j * C A^(24-j) * (24:ℕ).choose j = C z := by
    simp [z]
  rw [hz, coeff_mul_C]
  exact (sum_column_term hm he hd (Nat.le_of_lt_succ (mem_range.mp hj))
    le_rfl hh hu hu₁ Y Y₁ a).mul_right _

#print axioms direct_dvd
#print axioms sum_dvd

end WittABC.Campana.OneRow
