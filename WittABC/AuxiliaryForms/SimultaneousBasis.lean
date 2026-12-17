import WittABC.AuxiliaryForms.SimultaneousDescent
import Mathlib.RingTheory.MvPolynomial.Expand

/-! Transport A.3, Step 4. Reduction of the linear covariance identity
to monic monomials with each exponent strictly smaller than p. -/
noncomputable section
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt MvPolynomial Finset
variable {σ R K : Type*} [Fintype σ] [CommRing R] [Field K] {p : ℕ}

theorem keepResidue (p : ℕ) (I : σ →₀ ℕ) (f h : MvPolynomial σ R)
    (hf : ∀ m ∈ f.support, ∀ i, p ∣ m i) :
    keep (fun m => residue p m = I) (f*h) =
      f * keep (fun m => residue p m = I) h := by
  classical
  let P (m : σ →₀ ℕ) := residue p m = I
  have shift (m n : σ →₀ ℕ) (hm : ∀ i, p ∣ m i) :
      residue p (m+n) = residue p n := by
    ext i
    rw [residue_apply, residue_apply, Finsupp.add_apply]
    exact Nat.add_modEq_right_iff.mpr (hm i)
  have hg : OnSupp P (f * keep P h) := by
    refine OnSupp.mul (P := fun m => ∀ i, p ∣ m i) hf (onSupp_keep P h) ?_
    intro m n hm hn
    unfold P
    rw [shift m n hm]
    exact hn
  have hb : OnSupp (fun m => ¬ P m) (f * (h - keep P h)) := by
    refine OnSupp.mul (P := fun m => ∀ i, p ∣ m i) hf (onSupp_sub_keep P h) ?_
    intro m n hm hn
    unfold P
    rw [shift m n hm]
    exact hn
  have h₁ : keep P (f * keep P h) = f * keep P h := by
    ext m
    rw [coeff_keep]
    split
    · rfl
    · exact (hg.coeff_eq_zero ‹¬ P m›).symm
  have h₂ : keep P (f * (h - keep P h)) = 0 := by
    ext m
    rw [coeff_keep]
    split
    · exact hb.coeff_eq_zero (not_not.mpr ‹P m›)
    · rfl
  rw [mul_sub, map_sub, h₁, sub_eq_zero] at h₂
  exact h₂

theorem projectPower [Fact p.Prime] [CharP R p] [IsDomain R]
    {I : σ →₀ ℕ} (hi : ∀ i, I i < p) (g h : MvPolynomial σ R) :
    project p I (g^p * h) = g^p * project p I h := by
  classical
  have hd (m : σ →₀ ℕ) (hm : m ∈ (g^p).support) (i : σ) : p ∣ m i := by
    by_contra hbad
    apply mem_support_iff.mp hm
    rw [← map_frobenius_expand, coeff_map, coeff_expand_of_not_dvd g hbad, map_zero]
  have hne : monomial I (1 : R) ≠ 0 := by simp
  apply mul_left_cancel₀ hne
  rw [restoreProject hi, mul_left_comm _ (g^p), restoreProject hi, keepResidue _ _ _ _ hd]

theorem indexSplit (p : ℕ) (m : σ →₀ ℕ) :
    ∃ H : σ →₀ ℕ, m = p • H + residue p m := by
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i => m i / p), ?_⟩
  ext i
  simpa using (Nat.div_add_mod (m i) p).symm

theorem lastBound (hp : 0 < p) (i : σ) : lastResidue p i < p := by
  rw [lastResidue_apply]
  omega

theorem covariantBasis [Fact p.Prime] [CharP K p] [CharP R p] [IsDomain R] [Algebra K R]
    (ψ : MvPolynomial σ K →ₐ[K] MvPolynomial σ R) (d : MvPolynomial σ R)
    (h : ∀ I : σ →₀ ℕ, (∀ i, I i < p) →
      project p (lastResidue p) (ψ (monomial I 1)) =
        d * ψ (project p (lastResidue p) (monomial I 1))) :
    Covariant p ψ.toRingHom d := by
  classical
  have hp := (Fact.out (p := p.Prime)).pos
  intro f
  change project p (lastResidue p) (ψ f) = d * ψ (project p (lastResidue p) f)
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, hf, hg, mul_add]
  | monomial m c =>
    obtain ⟨H, hm⟩ := indexSplit p m
    have he : (monomial m c : MvPolynomial σ K) =
        c • ((monomial H 1)^p * monomial (residue p m) 1) := by
      rw [monomial_pow, monomial_mul_monomial, smul_monomial, one_pow, one_mul,
        smul_eq_mul, mul_one, ← hm]
    have hi : ∀ i, residue p m i < p := fun i => by
      rw [residue_apply]
      exact Nat.mod_lt _ hp
    have hs (x : MvPolynomial σ R) : c • x = algebraMap K R c • x := by
      rw [Algebra.smul_def c, Algebra.smul_def (algebraMap K R c),
        IsScalarTower.algebraMap_apply K R]
    rw [he, map_smul, hs, map_smul, map_smul, map_smul, hs, map_mul, map_pow,
      projectPower (lastBound hp), projectPower (lastBound hp), h _ hi,
      map_mul, map_pow, mul_smul_comm, mul_left_comm _ d]

#print axioms keepResidue
#print axioms projectPower
#print axioms indexSplit
#print axioms lastBound
#print axioms covariantBasis
end WittABC.Generic
end
