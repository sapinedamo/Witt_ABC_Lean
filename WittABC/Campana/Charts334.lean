import WittABC.Campana.Jets334
import WittABC.Campana.LowOrders334
import Mathlib.Algebra.BigOperators.Intervals

/-! Campana §§3.2–3.3. Homogeneous chart identities for each coefficient
pair and the actual integral carry. No localization is used in the
polynomial ring of the slots. -/
noncomputable section
namespace WittABC.Campana.OneRow
open Polynomial Finset

section Eval
variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]

def hom (n : ℕ) (P : K[X]) (x y : R) : R :=
  MvPolynomial.aeval ![x,y] (P.homogenize n)

theorem hom_eq_sum (n : ℕ) (P : K[X]) (x y : R) :
    hom n P x y = ∑ j ∈ range (n+1), algebraMap K R (P.coeff j) * x^j * y^(n-j) := by
  simp only [hom, homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum]
  refine sum_congr rfl fun j hj => ?_
  simp [MvPolynomial.aeval_monomial, Finsupp.update_eq_add_single, mul_assoc]

theorem eval_sumCarry (p : ℕ) (P : K[X]) (x y : R) :
    (sumCarry p x (fun j => algebraMap K R (P.coeff j))).eval y = hom p P x y := by
  rw [sumCarry, hom_eq_sum, ← sum_range_reflect (fun j => algebraMap K R (P.coeff j) *
    x^j * y^(p-j)), eval_finsetSum]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ p := Nat.le_of_lt_succ (mem_range.mp hj)
  simp [Nat.sub_sub_self hj', mul_comm]

theorem hom_mul {a b : ℕ} {P Q : K[X]} (ha : P.natDegree ≤ a) (hb : Q.natDegree ≤ b)
    (x y : R) : hom (a+b) (P*Q) x y = hom a P x y * hom b Q x y := by
  rw [hom, homogenize_mul _ _ ha hb, map_mul]
  rfl

theorem hom_raise {a : ℕ} {P : K[X]} (ha : P.natDegree ≤ a) (b : ℕ) (x y : R) :
    hom (a+b) P x y = hom a P x y * y^b := by
  have h := hom_mul ha (show (1 : K[X]).natDegree ≤ b by simp) x y
  simpa [hom] using h

private theorem hom_add_one_pow (n : ℕ) (x y : R) :
    hom n ((X+1)^n : K[X]) x y = (x+y)^n := by
  have h : ((X+1)^n : K[X]).homogenize n =
      (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1)^n := by
    refine homogenize_eq_of_isHomogeneous ?_ (by simp)
    simpa only [one_mul] using
      ((MvPolynomial.isHomogeneous_X K (0 : Fin 2)).add
        (MvPolynomial.isHomogeneous_X K 1)).pow n
  rw [hom, h]
  simp

end Eval

theorem carry_degree {p : ℕ} (hp : 0 < p) {T : ℤ[X]}
    (hT : (X + 1)^p - X^p - 1 = C (p:ℤ) * T) (K : Type) [CommRing K] :
    (T.map (Int.castRingHom K)).natDegree ≤ p := by
  refine natDegree_map_le.trans ?_
  rw [← natDegree_C_mul (p := T) (Int.ofNat_ne_zero.mpr hp.ne'), ← hT]
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
  · simp
  · simp
  · simp

section Charts
variable {K : Type} [Field K] {e p d₀ d₁ d₂ : ℕ} {A B c : K[X]}

private theorem degree_factor {P Q : K[X]} {d n : ℕ} (hP : P ≠ 0) (hd : P.natDegree = d)
    (h : (P * Q).natDegree ≤ n) : Q.natDegree ≤ n-d := by
  by_cases hQ : Q = 0
  · simp [hQ]
  rw [natDegree_mul hP hQ, hd] at h
  omega

theorem hom_direct (hd : d₀+d₁ ≤ e) (ha : A.natDegree ≤ e-d₁) (hx : X^d₀ ∣ A) :
    ∃ Q : K[X], Q.natDegree ≤ e-d₀-d₁ ∧
      ∀ {R : Type} [CommRing R] [Algebra K R] (x y : R),
        hom e A x y = x^d₀*y^d₁*hom (e-d₀-d₁) Q x y := by
  obtain ⟨Q, rfl⟩ := hx
  have hq : Q.natDegree ≤ e-d₀-d₁ := by
    rw [Nat.sub_right_comm]
    exact degree_factor (pow_ne_zero _ X_ne_zero) (natDegree_X_pow _) ha
  refine ⟨Q,hq,?_⟩
  intro R _ _ x y
  have h := hom_mul (show (X^d₀ : K[X]).natDegree ≤ d₀ by simp) hq x y
  rw [show d₀+(e-d₀-d₁)=e-d₁ by omega] at h
  have h' := hom_raise ha d₁ x y
  rw [Nat.sub_add_cancel (by omega), h] at h'
  have hX : hom d₀ (X^d₀ : K[X]) x y = x^d₀ := by
    simp [hom, homogenize_X_pow le_rfl]
  rw [h', hX]
  ring

theorem hom_sum (hp : 2*p ≤ e) (hd1 : d₁ ≤ p) (hdd : d₂+d₁ ≤ e)
    (ha : A.natDegree ≤ e-d₁) (hb : B.natDegree ≤ e-2*p) (hc : c.natDegree ≤ p)
    (hz : (X+1)^d₂ ∣ A + c*B) :
    ∃ Q : K[X], Q.natDegree ≤ e-d₂-d₁ ∧
      ∀ {R : Type} [CommRing R] [Algebra K R] (x y : R),
        hom e A x y + hom (e-2*p) B x y * y^p * hom p c x y =
          (x+y)^d₂ * y^d₁ * hom (e-d₂-d₁) Q x y := by
  have hcb := natDegree_mul_le.trans (Nat.add_le_add hc hb)
  have hA := (natDegree_add_le _ _).trans (max_le ha (hcb.trans (show p+(e-2*p) ≤ e-d₁ by omega)))
  obtain ⟨Q,hQ⟩ := hz
  have hX : (X+1 : K[X]).natDegree = 1 := by simp
  have hX' : (X+1 : K[X]) ≠ 0 := by intro h; simp [h] at hX
  have hXd : ((X+1)^d₂ : K[X]).natDegree = d₂ := by rw [natDegree_pow, hX, mul_one]
  have hq : Q.natDegree ≤ e-d₂-d₁ := by
    rw [Nat.sub_right_comm]
    rw [hQ] at hA
    exact degree_factor (pow_ne_zero _ hX') hXd hA
  refine ⟨Q,hq,?_⟩
  intro R _ _ x y
  have hc' := hom_raise hcb p x y
  rw [show p+(e-2*p)+p = e by omega, hom_mul hc hb] at hc'
  have h := hom_mul hXd.le hq x y
  rw [show d₂+(e-d₂-d₁)=e-d₁ by omega, hom_add_one_pow] at h
  have h' := hom_raise hA d₁ x y
  rw [Nat.sub_add_cancel (by omega), hQ, h] at h'
  rw [← hQ] at h'
  have hsum : hom e (A + c*B) x y = hom e A x y + hom e (c*B) x y := by simp [hom]
  rw [hsum, hc'] at h'
  convert h' using 1 <;> ring

end Charts
#print axioms hom_eq_sum
#print axioms eval_sumCarry
#print axioms hom_mul
#print axioms hom_raise
#print axioms carry_degree
#print axioms hom_direct
#print axioms hom_sum

end WittABC.Campana.OneRow
