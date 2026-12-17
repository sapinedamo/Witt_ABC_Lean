import WittABC.AuxiliaryForms.Prescribed
import WittABC.AuxiliaryForms.SimultaneousCovariance
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
Transport, Appendix A, thm:span-affine. Exact order form for irreducible
parameter polynomials. The prime threshold precedes all field, polynomial,
test and point choices. Every occurrence of a natural multiplicity is on
a nonzero image at an irreducible or prime element.
-/
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt MvPolynomial Filter
noncomputable section

variable {K σ : Type} [Field K]

theorem baseOrderExact {τ d : MvPolynomial σ K} (ht : Irreducible τ) (hd : d ≠ 0)
    (v : Type) :
    ((C τ : MvPolynomial v (MvPolynomial σ K)) ^ multiplicity τ d ∣ C d) ∧
    ¬ (C τ : MvPolynomial v (MvPolynomial σ K)) ^ (multiplicity τ d + 1) ∣ C d := by
  have hf := FiniteMultiplicity.of_not_isUnit ht.not_isUnit hd
  rw [← map_pow, ← map_pow]
  refine ⟨_root_.map_dvd C (pow_multiplicity_dvd τ d), fun h => ?_⟩
  have h' := (C_dvd_iff_dvd_coeff _ _).mp h 0
  rw [coeff_zero_C] at h'
  exact hf.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) h'

variable {s p : ℕ} [Fact p.Prime] [NeZero s] [CharP K p]

theorem affineOrderFinite (M : MatW p s (MvPolynomial σ K))
    (b : Fin 2 → W p s (MvPolynomial σ K)) {τ : MvPolynomial σ K}
    (ht : Irreducible τ) (hd : detBase M ≠ 0) {f : WP (Fin 2) s K} (hf : f ≠ 0) :
    FiniteMultiplicity (C τ) (affine M b f) := by
  apply FiniteMultiplicity.of_prime_left ((MvPolynomial.prime_C_iff _).mpr ht.prime)
  exact fun hz => hf (affine_injective M b hd (hz.trans (map_zero _).symm))

set_option maxHeartbeats 1000000 in
theorem transportEvaluation (s U₀ : ℕ) [NeZero s] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {D₀ : ℕ} {E₀ : ℝ} (F : WP (Fin 2) s K), F ≠ 0 →
    D₀ ≤ U₀ * p^(s-1) → Homog (wt p) D₀ F → Deg (energy p) E₀ F →
    ∀ {ι : Type} {σ : ι → Type} (M : ∀ i, MatW p s (MvPolynomial (σ i) K))
      (b : ∀ i, Fin 2 → W p s (MvPolynomial (σ i) K))
      (τ : ∀ i, MvPolynomial (σ i) K),
      (∀ i, Irreducible (τ i)) → (∀ i, detBase (M i) ≠ 0) →
      ∀ S : Finset (Fin 2 → W p s K), S.Nonempty → (Finite K → S.card ≤ Nat.card K) →
      (∀ z ∈ S, (z 1).slot 0 ≠ 0) →
      (∀ z ∈ S, ∀ i, ¬ C (τ i) ∣ affine (M i) (b i) (line s (slope z))) →
      ∀ D : ℕ, (D₀:ℝ) + ε*(p:ℝ)^(s-1) ≤ D →
        ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Deg (wt p) D f ∧
          Deg (energy p) (E₀+ε*(p:ℝ)^(s-1)) f ∧ (∀ z ∈ S, waeval z f ≠ 0) ∧
          ∀ i, (multiplicity (C (τ i)) (affine (M i) (b i) F) : ℝ) -
            (1+ε)*multiplicity (τ i) (detBase (M i))*(p:ℝ)^(s-1) ≤
              (multiplicity (C (τ i)) (affine (M i) (b i) f) : ℝ) := by
  filter_upwards [prescribed_eval_of_covariance s U₀ ε hε] with p hp
  intro inst K _ _ _ D₀ E₀ F hn hd hw he ι σ M b τ ht hdet S hS size hz adm D hD
  let e (i : ι) := multiplicity (τ i) (detBase (M i))
  let u (i : ι) := multiplicity (C (τ i)) (affine (M i) (b i) F)
  obtain ⟨f, fw, fe, fo, fnz⟩ := hp F hn hd hw he M b τ e u
    (fun i => (MvPolynomial.prime_C_iff _).mpr (ht i).prime)
    (fun i => baseOrderExact (ht i) (hdet i) _) (fun i => pow_multiplicity_dvd _ _)
    (fun i => affineCovariance (M i) (b i)) S size hz adm D hD
  have hf : f ≠ 0 := by
    obtain ⟨z, h⟩ := hS
    exact fun h₀ => fnz z h (by rw [h₀, map_zero])
  refine ⟨f, hf, fw, fe, fnz, fun i => Nat.ceil_le.mp ?_⟩
  exact le_of_not_gt fun h =>
    (affineOrderFinite (M i) (b i) (ht i) (hdet i) hf).not_pow_dvd_of_multiplicity_lt h (fo i)

#print axioms baseOrderExact
#print axioms affineOrderFinite
#print axioms transportEvaluation
end
end WittABC.Generic
