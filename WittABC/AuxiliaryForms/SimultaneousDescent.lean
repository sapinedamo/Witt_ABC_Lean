import WittABC.AuxiliaryForms.SimultaneousProjection
import WittABC.AuxiliaryForms.SimultaneousOrders
import WittABC.AuxiliaryForms.SimultaneousPoint

/-!
Transport, thm:span-affine, Steps 4 and 5. Relative to the explicit
projection covariance identity, one source residue works for every test
at a given prescribed pair. All iterative bounds are on integer exponents.
-/
noncomputable section
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K R : Type*} [Fintype σ] [Field K] [CommRing R] {p : ℕ}

/-- The coefficient identity in eq:span-project, with its multiplier.
The definition also applies over the parameter algebra before or after
scalar extension. -/
def Covariant {B : Type*} [CommRing B] (p : ℕ)
    (ψ : MvPolynomial σ B →+* MvPolynomial σ R) (u : MvPolynomial σ R) : Prop :=
  ∀ h, project p (lastResidue p) (ψ h) = u * ψ (project p (lastResidue p) h)

theorem projectOrder [IsDomain R] [Algebra K R] (hp : 0 < p)
    (ψ : MvPolynomial σ K →ₐ[K] MvPolynomial σ R) {τ : R} {δ : MvPolynomial σ R}
    {e b n : ℕ} (prime : Prime (C τ : MvPolynomial σ R))
    (det : C τ ^ e ∣ δ ∧ ¬ C τ ^ (e+1) ∣ δ)
    (cov : Covariant p ψ.toRingHom (δ^b))
    {h g : MvPolynomial σ K} {I : σ →₀ ℕ} (hi : ∀ i, I i < p)
    (hg : g ^ p = project p I h) (ho : C τ ^ n ∣ ψ h) :
    C τ ^ nextOrder n (e*b) p ∣ ψ g := by
  let Q := monomial (lastResidue p-I) 1 * h
  have hQ : C τ ^ n ∣ ψ Q := by
    unfold Q
    rw [map_mul]
    exact dvd_mul_of_dvd_right ho _
  have hd : C τ ^ n ∣ project p (lastResidue p) (ψ Q) := by
    rw [← map_pow] at hQ ⊢
    exact projectDvd _ _ _ _ hQ
  have he : project p (lastResidue p) (ψ Q) =
      δ ^ b * ψ (project p (lastResidue p) Q) := cov Q
  have hproj : project p (lastResidue p) Q = g^p :=
    (complementProject p hi h).trans hg.symm
  rw [he, hproj, map_pow] at hd
  exact peelOrder prime hp det.1 det.2 hd

variable [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {s : ℕ} {ι : Type*} {A : ι → Type*}
  [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)] [∀ i, Algebra K (A i)]

/-- The output order tᵢ satisfies
(p-1)nᵢ ≤ p^ν (p-1)tᵢ + (p^ν-1)eᵢ(p^s-1).
No arbitrary rounding choices are made for the intermediate valuations. -/
theorem descendPair (ψ : ∀ i, WP (Fin 2) s K →ₐ[K] WP (Fin 2) s (A i))
    (τ : ∀ i, A i) (δ : ∀ i, WP (Fin 2) s (A i)) (e : ι → ℕ)
    (prime : ∀ i, Prime (C (τ i) : WP (Fin 2) s (A i)))
    (det : ∀ i, C (τ i) ^ e i ∣ δ i ∧ ¬ C (τ i) ^ (e i+1) ∣ δ i)
    (cov : ∀ i, Covariant p (ψ i).toRingHom (δ i ^ (p^s-1)))
    (z : Fin 2 → W p s K) (D E : ℝ) (ν : ℕ) (n : ι → ℕ)
    (h : WP (Fin 2) s K) (hn : waeval z h ≠ 0)
    (hd : Deg (wt p) ((p : ℝ)^ν * D) h)
    (he : Deg (energy p) ((p : ℝ)^ν * E) h)
    (ho : ∀ i, C (τ i) ^ n i ∣ ψ i h) :
    ∃ (f : WP (Fin 2) s K) (t : ι → ℕ), waeval z f ≠ 0 ∧
      Deg (wt p) D f ∧ Deg (energy p) E f ∧
      (∀ i, C (τ i) ^ t i ∣ ψ i f) ∧
      ∀ i, (p-1)*n i ≤ p^ν*((p-1)*t i) + (p^ν-1)*(e i*(p^s-1)) := by
  have hp := (Fact.out (p := p.Prime)).one_lt
  induction ν generalizing n h with
  | zero =>
    refine ⟨h, n, hn, by simpa using hd, by simpa using he, ho, ?_⟩
    intro i
    simp
  | succ ν ih =>
    obtain ⟨I, hi, hI⟩ := nonvanishingProject (Nat.zero_lt_of_lt hp) (waeval z) hn
    obtain ⟨g, hg⟩ := projectRoot (p := p) I h
    have gn : waeval z g ≠ 0 := by
      rw [← hg, map_pow] at hI
      exact fun hz => hI (by rw [hz, zero_pow (by omega : p ≠ 0)])
    have gd : Deg (wt p) ((p : ℝ)^ν*D) g := by
      apply Deg.of_frobenius (p := p)
      rw [hg, ← mul_assoc, ← pow_succ']
      exact projectDeg p I (by intro i; unfold wt; positivity) hd
    have ge : Deg (energy p) ((p : ℝ)^ν*E) g := by
      apply Deg.of_frobenius (p := p)
      rw [hg, ← mul_assoc, ← pow_succ']
      exact projectDeg p I (by intro i; unfold energy wt; positivity) he
    let k (i : ι) := nextOrder (n i) (e i*(p^s-1)) p
    have go : ∀ i, C (τ i) ^ k i ∣ ψ i g := fun i =>
      projectOrder (Nat.zero_lt_of_lt hp) (ψ i) (prime i) (det i) (cov i) hi hg (ho i)
    obtain ⟨f, t, fn₀, fd, fe, fo, ft⟩ := ih k g gn gd ge go
    exact ⟨f, t, fn₀, fd, fe, fo, fun i =>
      descentRecurrence hp (nextOrder_bound _ _ (Nat.zero_lt_of_lt hp)) (ft i)⟩

#print axioms projectOrder
#print axioms descendPair
end WittABC.Generic
end
