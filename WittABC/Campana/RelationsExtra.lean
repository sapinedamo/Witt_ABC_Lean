import WittABC.Campana.Products334
import WittABC.Campana.Slots334
import WittABC.Campana.MovingExtra
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Coprime.Lemmas

/-! Campana §3.3. The divisors multiply in the slot polynomial ring.
The quotient stays within the same upper bound. -/
noncomputable section
namespace WittABC.Campana.Extra.Assembly
open OneRow (RingAt Wt relVec)
open OneRow.Assembly (index factor)
open ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Finset

variable {r : Row} {m : Fin 3 → ℕ} {p : ℕ} [Fact p.Prime]

open MvPolynomial

def exponent (r : Row) (m : Fin 3 → ℕ) (p : ℕ) (i : Fin 3) (j : Fin (m i)) :=
  if i = 2 then p*((G r m 2-1)*(m i+j.val)+1) else (m i+j.val)*p*G r m i

def gen (r : Row) (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime] (i : Fin 3) : RingAt m p :=
  grpOver p _ (PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _) (column m (G r m 2) i)) ^
    (if i = 2 then 1 else G r m i)

theorem gen_eq (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime] (i : Fin 3) :
    gen r m p i = ∏ j, factor p i j ^ exponent r m p i j := by
  by_cases hi : i = 2
  · subst i
    simp only [gen, column, exponent, ite_true, pow_one, mono, map_mul, map_pow, map_prod,
      MvPolynomial.map_X, grpOver, aeval_X, aevalIdentity, WittVector.coeff_mk,
      dite_eq_left (Nat.zero_lt_succ 1), show (2:ℕ)-1=1 from rfl, pow_one, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    change ((factor p 2 j ^ p) ^ (m 2+j.val)) ^ (G r m 2 - 1) * factor p 2 j ^ p = _
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  · simp only [gen, column, exponent, ite_eq_right hi, mono, map_pow, map_prod,
      MvPolynomial.map_X, grpOver, aeval_X, aevalIdentity, WittVector.coeff_mk,
      dite_eq_left (Nat.zero_lt_succ 1), show (2:ℕ)-1=1 from rfl, pow_one, ← Finset.prod_pow]
    refine prod_congr rfl fun j _ => ?_
    change ((factor p i j ^ p) ^ (m i+j.val)) ^ G r m i = _
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring

theorem gen_dvd (i : Fin 3) {P : RingAt m p}
    (h : ∀ j : Fin (m i), factor p i j ^ exponent r m p i j ∣ P) : gen r m p i ∣ P := by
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
    (hp : P ∈ submoduleDep p _ _ 1 r.k) (h : gen r m p i ∣ P) :
    ∃ Q ∈ submoduleDep p _ (PrimeFieldClosure p) 1 r.k, P = gen r m p i * Q := by
  obtain ⟨Q,rfl⟩ := h
  refine ⟨Q,?_,rfl⟩
  rw [gen_eq] at hp
  obtain ⟨d,hd⟩ := prod_form (R := PrimeFieldClosure p) univ
    (index (m := m) i) (exponent r m p i)
  unfold factor at hp
  rw [hd] at hp
  intro a ha
  have hs : d+a ∈ (monomial d 1 * Q).support := by
    rw [mem_support_iff, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp ha
  have hda : asIdealEqP p 1 (d+a) ≤ r.k := hp hs
  change asIdealEqP p 1 a ≤ r.k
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

abbrev rel (r : Row) (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime] :=
  Arithmetic.submoduleInProof_15 p (PrimeFieldClosure p) 2 r.k
    (fun _ : Unit => relVec m p)

abbrev test (r : Row) (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime] (i : Fin 3) :=
  (Submodule.span (PrimeFieldClosure p) {gen r m p i} ⊔ rel r m p) *
    submoduleDep p _ (PrimeFieldClosure p) 1 r.k

theorem column_mem {P : RingAt m p} (i : Fin 3) (hw : Wt p 1 r.k P)
    (h : gen r m p i ∣ P) : P ∈ test r m p i := by
  obtain ⟨Q,hQ,hP⟩ := quotient i hw h
  rw [hP]
  exact Submodule.mul_mem_mul (Submodule.mem_sup_left
    (Submodule.subset_span (Set.mem_singleton _))) hQ

private theorem formal {j n : ℕ} (hj : j < 2)
    (hn : (n:ℝ) * ((p:ℝ)^(j+1) / (p:ℝ)^2) = 1) :
    (relVec m p).coeff j ^ n ∈ rel r m p := by
  let v : elimInr (fun _ : Unit => 2) := ⟨((),j),hj⟩
  refine ⟨X v ^ n,?_,?_⟩
  · have h : asIdealEqP p 1 (Finsupp.single v n) = 1 := by
      rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul]
      exact hn
    change X v ^ n ∈ submoduleDep_3 p _ (PrimeFieldClosure p) 1 1 ⊓ submoduleDep p _ _ 1 (↑(r.k:ℕ))
    rw [X_pow_eq_monomial, Submodule.mem_inf, submoduleDep_3, submoduleDep,
      monomial_mem_restrictSupport, monomial_mem_restrictSupport]
    exact ⟨Or.inl h.ge, Or.inl (h.le.trans (by exact_mod_cast (show 1 ≤ r.k from r.k_pos)))⟩
  · change ev (PrimeFieldClosure p) (fun _ : Unit => 2) (fun _ => relVec m p) (X v ^ n) = _
    rw [map_pow, ev, aeval_X]

theorem high_base (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime] :
    (relVec m p).coeff 0 ^ p ∈ rel r m p := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply formal (by decide)
  field_simp
  ring

theorem high_slot (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime] :
    (relVec m p).coeff 1 ∈ rel r m p := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← pow_one ((relVec m p).coeff 1)]
  apply formal (by decide)
  norm_num [div_self (show (p:ℝ)^2 ≠ 0 by positivity)]

theorem split_base {P : Polynomial (RingAt m p)}
    (hw : Moving r r.k P) (ht : Wt p 1 ((r.deg:ℝ)/p) ((relVec m p).coeff 0))
    (hlow : ∀ h < p, gen r m p 2 ∣ P.coeff h) :
    P.eval ((relVec m p).coeff 0) ∈ test r m p 2 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  apply Submodule.sum_mem
  intro h _
  let t := (relVec m p).coeff 0
  by_cases hh : h < p
  · exact column_mem 2 (((hw h).mul (ht.pow h)).mono (by linarith))
      (dvd_mul_of_dvd_left (hlow h hh) _)
  · have he : P.coeff h * t^h = t^p * (P.coeff h * t^(h-p)) := by
      rw [← mul_assoc, mul_comm (t^p), mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
    rw [he]
    apply Submodule.mul_mem_mul (Submodule.mem_sup_right (high_base m p))
    exact ((hw h).mul (ht.pow (h-p))).mono (by
      rw [Nat.cast_sub (by omega : p ≤ h)]
      nlinarith [show 0 ≤ (p:ℝ)*((r.deg:ℝ)/p) by positivity])

theorem split_slot {F V A : RingAt m p} {w : ℝ}
    (hf : Wt p 1 w F) (hv : Wt p 1 w V) (ha : Wt p 1 w A)
    (he : F = V + (relVec m p).coeff 1 * A)
    (hw : r.t*w ≤ r.k) (hV : V^r.t ∈ test r m p 2) : F^r.t ∈ test r m p 2 := by
  have aux (n : ℕ) : ∃ Q : RingAt m p, Wt p 1 (n*w) Q ∧
      F^n = V^n + (relVec m p).coeff 1 * Q := by
    induction n with
    | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
    | succ n ih =>
      obtain ⟨Q,hQ,h⟩ := ih
      refine ⟨Q*F+V^n*A,?_,?_⟩
      · rw [Nat.cast_succ, add_mul, one_mul]
        exact (hQ.mul hf).add ((hv.pow n).mul ha)
      · rw [pow_succ, h, pow_succ, he]
        ring
  obtain ⟨Q,hQ,h⟩ := aux r.t
  rw [h]
  exact Submodule.add_mem _ hV (Submodule.mul_mem_mul (Submodule.mem_sup_right (high_slot m p))
    (hQ.mono (by simpa using hw)))

#print axioms column_mem
#print axioms high_base
#print axioms high_slot
#print axioms split_base
#print axioms split_slot
end WittABC.Campana.Extra.Assembly
