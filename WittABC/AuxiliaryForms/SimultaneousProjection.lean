import OAI.NumberTheory.ABC.Zero.Root
import OAI.NumberTheory.ABC.Witt.AxisPowers
import OAI.NumberTheory.ABC.Witt.Determinant
import Mathlib.Data.Nat.ModEq

/-!
Transport, thm:span-affine, Steps 4 and 5. Coefficient projection over
an arbitrary commutative ring, the decomposition into residue classes and
the perfect-field root of each projected polynomial.
-/
noncomputable section
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt MvPolynomial Finset
variable {σ R : Type*} [CommRing R] {p : ℕ}

/-- Select the coefficients at I + pH and return them at pH. -/
def project (p : ℕ) (I : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R where
  toFun h := keep (fun m => ∀ i, p ∣ m i) (divMonomial h I)
  map_add' f g := by rw [add_divMonomial, map_add]
  map_smul' c f := by
    have he : divMonomial (c • f) I = c • divMonomial f I := by
      ext m
      rw [coeff_divMonomial, coeff_smul, coeff_smul, coeff_divMonomial]
    rw [he, map_smul]
    rfl

theorem projectCoeff (p : ℕ) (I m : σ →₀ ℕ) (h : MvPolynomial σ R)
    [Decidable (∀ i, p ∣ m i)] :
    (project p I h).coeff m = if ∀ i, p ∣ m i then h.coeff (I+m) else 0 :=
  coeff_keep (fun n => ∀ i, p ∣ n i) (divMonomial h I) m

theorem projectCoeffScale (p : ℕ) (I H : σ →₀ ℕ) (h : MvPolynomial σ R) :
    (project p I h).coeff (p • H) = h.coeff (I + p • H) := by
  classical
  rw [projectCoeff, ite_eq_left (by intro i; simp)]

theorem projectDvd (p : ℕ) (I : σ →₀ ℕ) (u : R) (h : MvPolynomial σ R)
    (hd : C u ∣ h) : C u ∣ project p I h := by
  obtain ⟨g, rfl⟩ := hd
  exact ⟨project p I g, by rw [C_mul', map_smul, C_mul']⟩

theorem projectDeg (p : ℕ) (I : σ →₀ ℕ) {w : σ → ℝ} {d : ℝ}
    (hw : ∀ i, 0 ≤ w i) {h : MvPolynomial σ R} (hd : Deg w d h) :
    Deg w d (project p I h) :=
  ((hd.divMonomial I).keep _).mono (sub_le_self _ (weight_nonneg hw I))

variable [Fintype σ]

/-- The distinguished residue has every component p - 1. -/
def lastResidue (p : ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => p-1)

def residue (p : ℕ) (m : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m i % p)

@[simp] theorem residue_apply (p : ℕ) (m : σ →₀ ℕ) (i : σ) :
    residue p m i = m i % p := by simp [residue]

@[simp] theorem lastResidue_apply (p : ℕ) (i : σ) :
    lastResidue p i = p-1 := by simp [lastResidue]

theorem complementProject (p : ℕ) {I : σ →₀ ℕ} (hi : ∀ i, I i < p)
    (h : MvPolynomial σ R) :
    project p (lastResidue p) (monomial (lastResidue p-I) 1 * h) = project p I h := by
  have hle : I ≤ lastResidue p := fun i => by
    rw [lastResidue_apply]
    exact Nat.le_sub_one_of_lt (hi i)
  have he : divMonomial (monomial (lastResidue p-I) 1 * h) (lastResidue p) =
      divMonomial h I := by
    calc
      _ = divMonomial (monomial (lastResidue p-I) 1 * h) (lastResidue p-I+I) := by
        rw [tsub_add_cancel_of_le hle]
      _ = _ := by rw [divMonomial_add, divMonomial_monomial_mul]
  change keep _ (divMonomial _ _) = keep _ (divMonomial _ _)
  rw [he]

theorem residue_iff {I m : σ →₀ ℕ} (hi : ∀ i, I i < p) :
    residue p m = I ↔ I ≤ m ∧ ∀ i, p ∣ (m-I) i := by
  have hmod (i : σ) (hle : I i ≤ m i) :
      m i % p = I i ↔ p ∣ (m-I) i := by
    rw [Finsupp.tsub_apply, ← Nat.add_modEq_left_iff, Nat.add_sub_of_le hle,
      Nat.ModEq, Nat.mod_eq_of_lt (hi i)]
  constructor
  · intro h
    have he (i : σ) : m i % p = I i := by rw [← residue_apply, h]
    have hle : I ≤ m := fun i => (he i).symm.le.trans (Nat.mod_le _ _)
    exact ⟨hle, fun i => (hmod i (hle i)).mp (he i)⟩
  · rintro ⟨hle, hd⟩
    ext i
    rw [residue_apply]
    exact (hmod i (hle i)).mpr (hd i)

theorem restoreProject {I : σ →₀ ℕ} (hi : ∀ i, I i < p) (h : MvPolynomial σ R) :
    monomial I 1 * project p I h = keep (fun m => residue p m = I) h := by
  classical
  ext m
  rw [coeff_monomial_mul', projectCoeff, one_mul, coeff_keep]
  simp only [residue_iff hi]
  by_cases hm : I ≤ m
  · simp only [hm, ite_true, true_and, add_tsub_cancel_of_le hm]
  · simp [hm]

open Classical in
theorem residueSum (hp : 0 < p) (h : MvPolynomial σ R) :
    h = ∑ I ∈ h.support.image (residue p), monomial I 1 * project p I h := by
  classical
  have split : ∀ I ∈ h.support.image (residue p),
      monomial I 1 * project p I h = keep (fun m => residue p m = I) h := by
    intro I hi
    obtain ⟨k, _, rfl⟩ := mem_image.mp hi
    exact restoreProject (fun i => by rw [residue_apply]; exact Nat.mod_lt _ hp) h
  rw [sum_congr rfl split]
  ext m
  rw [coeff_sum]
  simp only [coeff_keep, Finset.sum_ite_eq]
  by_cases hm : m ∈ h.support
  · rw [ite_eq_left (mem_image_of_mem _ hm)]
  · simp [notMem_support_iff.mp hm]

/-- Some residue class retains the prescribed nonzero evaluation. -/
theorem nonvanishingProject (hp : 0 < p) {h : MvPolynomial σ R}
    (ρ : MvPolynomial σ R →ₐ[R] R) (hn : ρ h ≠ 0) :
    ∃ I : σ →₀ ℕ, (∀ i, I i < p) ∧ ρ (project p I h) ≠ 0 := by
  classical
  by_contra! hz
  apply hn
  conv_lhs => rw [residueSum hp h]
  rw [map_sum]
  refine sum_eq_zero fun I hi => ?_
  obtain ⟨k, _, rfl⟩ := mem_image.mp hi
  rw [map_mul, hz _ (fun i => by rw [residue_apply]; exact Nat.mod_lt _ hp), mul_zero]

variable {K : Type*} [Field K] [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem projectRoot (I : σ →₀ ℕ) (h : MvPolynomial σ K) :
    ∃ g : MvPolynomial σ K, g^p = project p I h := by
  classical
  apply OAI.NumberTheory.ABC.Zero.root_of_pderiv
  intro i
  ext m
  rw [coeff_pderiv, projectCoeff]
  split
  · rename_i hd
    have hx := hd i
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hx
    rw [← Nat.cast_add_one, (CharP.cast_eq_zero_iff K p _).mpr hx, mul_zero]
    rfl
  · rw [zero_mul]
    rfl

omit [Fintype σ] [PerfectRing K p] in
/-- Perfection gives the p-th roots, and the extraction formula forces
their uniqueness. -/
theorem uniqueRoot {f g : MvPolynomial σ K} (h : f^p = g^p) : f = g := by
  exact (frobenius_inj (MvPolynomial σ K) p) h

#print axioms projectCoeff
#print axioms projectCoeffScale
#print axioms projectDvd
#print axioms projectDeg
#print axioms residue_apply
#print axioms lastResidue_apply
#print axioms complementProject
#print axioms residue_iff
#print axioms restoreProject
#print axioms residueSum
#print axioms nonvanishingProject
#print axioms projectRoot
#print axioms uniqueRoot
end WittABC.Generic
end
