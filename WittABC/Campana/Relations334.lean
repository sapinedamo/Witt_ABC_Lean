import WittABC.Campana.Products334
import WittABC.Campana.Slots334
import WittABC.Campana.Moving334

/-! Lemma 3.3. Coefficients of order at least p and the first Witt
correction lie in the formal relation summand of the column test. -/
noncomputable section
namespace WittABC.Campana.OneRow.Assembly
open ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Finset

variable {m : Fin 3 → ℕ} {p : ℕ} [Fact p.Prime]

open MvPolynomial

abbrev rel (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime] :=
  Arithmetic.submoduleInProof_15 p (PrimeFieldClosure p) 2 930
    (fun _ : Unit => relVec m p)

abbrev test (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime] (i : Fin 3) :=
  (Submodule.span (PrimeFieldClosure p) {gen m p i} ⊔ rel m p) *
    submoduleDep p _ (PrimeFieldClosure p) 1 930

theorem column_mem {P : RingAt m p} (i : Fin 3) (hw : Wt p 1 930 P)
    (h : gen m p i ∣ P) : P ∈ test m p i := by
  obtain ⟨Q,hQ,hP⟩ := quotient i hw h
  rw [hP]
  exact Submodule.mul_mem_mul (Submodule.mem_sup_left
    (Submodule.subset_span (Set.mem_singleton _))) hQ

private theorem formal {j n : ℕ} (hj : j < 2)
    (hn : (n:ℝ) * ((p:ℝ)^(j+1) / (p:ℝ)^2) = 1) :
    (relVec m p).coeff j ^ n ∈ rel m p := by
  let v : elimInr (fun _ : Unit => 2) := ⟨((),j),hj⟩
  refine ⟨X v ^ n,?_,?_⟩
  · have h : asIdealEqP p 1 (Finsupp.single v n) = 1 := by
      rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul]
      exact hn
    change X v ^ n ∈ submoduleDep_3 p _ (PrimeFieldClosure p) 1 1 ⊓ submoduleDep p _ _ 1 (↑(930:ℕ))
    rw [X_pow_eq_monomial, Submodule.mem_inf, submoduleDep_3, submoduleDep,
      monomial_mem_restrictSupport, monomial_mem_restrictSupport]
    exact ⟨Or.inl h.ge, Or.inl (h.le.trans (by norm_num))⟩
  · change ev (PrimeFieldClosure p) (fun _ : Unit => 2) (fun _ => relVec m p) (X v ^ n) = _
    rw [map_pow, ev, aeval_X]

theorem high_base (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime] :
    (relVec m p).coeff 0 ^ p ∈ rel m p := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply formal (by decide)
  field_simp
  ring

theorem high_slot (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime] :
    (relVec m p).coeff 1 ∈ rel m p := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← pow_one ((relVec m p).coeff 1)]
  apply formal (by decide)
  norm_num [div_self (show (p:ℝ)^2 ≠ 0 by positivity)]

theorem split_base {P : Polynomial (RingAt m p)}
    (hw : Moving 930 P) (ht : Wt p 1 (22/p) ((relVec m p).coeff 0))
    (hlow : ∀ h < p, gen m p 2 ∣ P.coeff h) :
    P.eval ((relVec m p).coeff 0) ∈ test m p 2 := by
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
      nlinarith [show 0 ≤ (p:ℝ)*(22/p) by positivity])

theorem split_slot {F V A : RingAt m p} {w : ℝ}
    (hf : Wt p 1 w F) (hv : Wt p 1 w V) (ha : Wt p 1 w A)
    (he : F = V + (relVec m p).coeff 1 * A)
    (hw : 24*w ≤ 930) (hV : V^24 ∈ test m p 2) : F^24 ∈ test m p 2 := by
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
  obtain ⟨Q,hQ,h⟩ := aux 24
  rw [h]
  exact Submodule.add_mem _ hV (Submodule.mul_mem_mul (Submodule.mem_sup_right (high_slot m p))
    (hQ.mono (by simpa using hw)))

#print axioms column_mem
#print axioms high_base
#print axioms high_slot
#print axioms split_base
#print axioms split_slot
end WittABC.Campana.OneRow.Assembly
