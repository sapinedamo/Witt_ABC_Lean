import WittABC.Campana.Jets334
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Coprime.Lemmas

/-! Campana §3.3. The divisors multiply in the slot polynomial ring.
The quotient stays within the same upper bound. -/
noncomputable section
namespace WittABC.Campana.OneRow.Assembly
open ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Finset

variable {m : Fin 3 → ℕ} {p : ℕ} [Fact p.Prime]

open MvPolynomial

def index (i : Fin 3) (j : Fin (m i)) : elimInr (fun _ : Slot m => 2) :=
  ⟨(⟨i,j⟩,0), Nat.zero_lt_succ 1⟩

def factor (p : ℕ) [Fact p.Prime] (i : Fin 3) (j : Fin (m i)) : RingAt m p :=
  X (index i j)

def exponent (m : Fin 3 → ℕ) (p : ℕ) (i : Fin 3) (j : Fin (m i)) :=
  if i = 2 then p*((G m 2-1)*(m i+j.val)+1) else (m i+j.val)*p*G m i

def gen (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime] (i : Fin 3) : RingAt m p :=
  grpOver p _ (PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _) (column m (G m 2) i)) ^
    (if i = 2 then 1 else G m i)

theorem gen_eq (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime] (i : Fin 3) :
    gen m p i = ∏ j, factor p i j ^ exponent m p i j := by
  by_cases hi : i = 2
  · subst i
    simp only [gen, column, exponent, ite_true, pow_one, mono, map_mul, map_pow, map_prod,
      MvPolynomial.map_X, grpOver, aeval_X, aevalIdentity, WittVector.coeff_mk,
      dite_eq_left (Nat.zero_lt_succ 1), show (2:ℕ)-1=1 from rfl, pow_one, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    change ((factor p 2 j ^ p) ^ (m 2+j.val)) ^ (G m 2 - 1) * factor p 2 j ^ p = _
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  · simp only [gen, column, exponent, ite_eq_right hi, mono, map_pow, map_prod,
      MvPolynomial.map_X, grpOver, aeval_X, aevalIdentity, WittVector.coeff_mk,
      dite_eq_left (Nat.zero_lt_succ 1), show (2:ℕ)-1=1 from rfl, pow_one, ← Finset.prod_pow]
    refine prod_congr rfl fun j _ => ?_
    change ((factor p i j ^ p) ^ (m i+j.val)) ^ G m i = _
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring

theorem gen_dvd (i : Fin 3) {P : RingAt m p}
    (h : ∀ j : Fin (m i), factor p i j ^ exponent m p i j ∣ P) : gen m p i ∣ P := by
  rw [gen_eq]
  refine Fintype.prod_dvd_of_isRelPrime ?_ h
  intro j l hj
  apply IsRelPrime.pow
  unfold factor
  apply X_prime.irreducible.isRelPrime_iff_not_dvd.mpr
  rw [X_dvd_X]
  intro he
  have hs := congrArg (fun v : elimInr (fun _ : Slot m => 2) => v.val.1) he
  exact hj (by simpa [index] using hs)

private theorem prod_form {σ R α : Type} [CommRing R] (s : Finset α) (f : α → σ) (e : α → ℕ) :
    ∃ d : σ →₀ ℕ, (∏ j ∈ s, (X (f j) : MvPolynomial σ R)^e j) = monomial d 1 := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨_, by rw [prod_insert ha, hd, X_pow_eq_monomial, monomial_mul_monomial, one_mul]⟩

theorem quotient {P : RingAt m p} (i : Fin 3)
    (hp : P ∈ submoduleDep p _ _ 1 930) (h : gen m p i ∣ P) :
    ∃ Q ∈ submoduleDep p _ (PrimeFieldClosure p) 1 930, P = gen m p i * Q := by
  obtain ⟨Q,rfl⟩ := h
  refine ⟨Q,?_,rfl⟩
  rw [gen_eq] at hp
  obtain ⟨d,hd⟩ := prod_form (R := PrimeFieldClosure p) univ
    (index (m := m) i) (exponent m p i)
  unfold factor at hp
  rw [hd] at hp
  intro a ha
  have hs : d+a ∈ (monomial d 1 * Q).support := by
    rw [mem_support_iff, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp ha
  have hda : asIdealEqP p 1 (d+a) ≤ 930 := hp hs
  change asIdealEqP p 1 a ≤ 930
  unfold asIdealEqP at hda ⊢
  rw [map_add] at hda
  apply le_trans _ hda
  apply le_add_of_nonneg_left
  rw [Finsupp.weight_apply, Finsupp.sum]
  apply sum_nonneg
  intro v _
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul, natDegreeBound]
  positivity

#print axioms gen_eq
#print axioms gen_dvd
#print axioms quotient
end WittABC.Campana.OneRow.Assembly
