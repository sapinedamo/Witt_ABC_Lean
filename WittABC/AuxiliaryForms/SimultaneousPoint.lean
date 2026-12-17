import WittABC.AuxiliaryForms.SimultaneousDivision

/-!
Transport A.3, composition of Step 3 with Step 6 at the amplified
weight. The denominator of each slope is the second zeroth slot.
-/
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Effective.Line
noncomputable section
variable {K : Type*} [Field K] {s p : ℕ} [NeZero s]

def slope (z : Fin 2 → W p s K) : K := (z 0).slot 0 / (z 1).slot 0

theorem lineAtPair (z : Fin 2 → W p s K) (hz : (z 1).slot 0 ≠ 0) :
    waeval z (line s (slope z)) = (0 : K) := by
  simp [waeval, line, baseX, baseY, slope, div_mul_cancel₀ _ hz]

variable {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
    [∀ i, IsDomain (A i)]

/-- The only span requirement is the base intersection supplied by Step 2.
The polynomial at the prescribed point is produced by the division argument. -/
theorem amplifiedPoint (D E : ℝ) (ψ : ∀ i, WP (Fin 2) s K →ₐ[K] A i)
    (τ : ∀ i, A i) (n : ι → ℕ) (prime : ∀ i, Prime (τ i))
    (inter : ∃ h : WP (Fin 2) s K, h ≠ 0 ∧ h ∈ Span.base (Fin 2) s K ∧
      h ∈ overBase (amplified p D E ψ τ n))
    (z : Fin 2 → W p s K) (hz : (z 1).slot 0 ≠ 0)
    (adm : ∀ i, ¬ τ i ∣ ψ i (line s (slope z))) :
    ∃ f ∈ amplified p D E ψ τ n, waeval z f ≠ 0 := by
  refine evaluateOne p (slope z) D (waeval z) ?_ (lineAtPair z hz) ?_
    (replaceLine p D E ψ τ n prime (slope z) adm) inter
  · simpa [waeval, baseY] using hz
  · exact fun f hf => ((amplified_mem p D E ψ τ n f).mp hf).1

/-- One homogeneous polynomial already suffices at the amplified scale.
Step 5 can instead descend separately at each point before combining. -/
theorem amplifiedAll (D E : ℝ) (ψ : ∀ i, WP (Fin 2) s K →ₐ[K] A i)
    (τ : ∀ i, A i) (n : ι → ℕ) (prime : ∀ i, Prime (τ i))
    (inter : ∃ h : WP (Fin 2) s K, h ≠ 0 ∧ h ∈ Span.base (Fin 2) s K ∧
      h ∈ overBase (amplified p D E ψ τ n))
    (S : Finset (Fin 2 → W p s K)) (size : Finite K → S.card ≤ Nat.card K)
    (hz : ∀ z ∈ S, (z 1).slot 0 ≠ 0)
    (adm : ∀ z ∈ S, ∀ i, ¬ τ i ∣ ψ i (line s (slope z))) :
    ∃ f : WP (Fin 2) s K, Homog (wt p) D f ∧ Deg (energy p) E f ∧
      (∀ i, τ i ^ n i ∣ ψ i f) ∧ ∀ z ∈ S, waeval z f ≠ 0 := by
  let l (z : Fin 2 → W p s K) : WP (Fin 2) s K →ₗ[K] K := (waeval z).toLinearMap
  obtain ⟨f, hf, hn⟩ := simultaneous (amplified p D E ψ τ n) S l size
    (fun z h => amplifiedPoint D E ψ τ n prime inter z (hz z h) (adm z h))
  obtain ⟨hw, he, ht⟩ := (amplified_mem p D E ψ τ n f).mp hf
  exact ⟨f, hw, he, ht, hn⟩

#print axioms lineAtPair
#print axioms amplifiedPoint
#print axioms amplifiedAll
end
end WittABC.Generic
