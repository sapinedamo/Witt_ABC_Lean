import WittABC.H16.FormsPartition

/-! H16. Two interfaces from the filtered comparison. The order of the
quantifiers on p is inherited from the simultaneous evaluation theorems. -/
noncomputable section
namespace WittABC.H16
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial Filter
open WittABC.Generic WittABC.Powers Real
set_option maxHeartbeats 1500000

def estimated {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
    (Γ : Fin 3 → MatW p s K) (D : ℕ) :=
  ∀ i, 0.000001 * normalizer p s (D/3) ≤ signedH16 Γ (D/3) i

theorem homogeneousH16 {p s D : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
    (Γ : Fin 3 → MatW p s K) (hs : 10^5 ≤ s) (hD : 3*s^6 ≤ D) (h : estimated Γ D) :
    ∃ F, initial Γ D F :=
  initial_of_bounds Γ hs hD (tail_estimate p K hs (show s^6 ≤ D/3 by omega)) h

theorem prescribedH16 (s T : ℕ) [NeZero s] (hs : 10^5 ≤ s) (hT : 3*s^6+2 ≤ T)
    (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    (Γ : Fin 3 → MatW p s K), (∀ i, detBase (Γ i) ≠ 0) →
    estimated Γ (inputDegree T (p^(s-1)) η) →
    ∀ {κ : Type} (n : κ → ℕ), (∀ j, 1 ≤ n j ∧ n j < p) →
      ∀ S : Finset (Fin 2 → W p s K), S.Nonempty → (Finite K → S.card ≤ Nat.card K) →
      (∀ z ∈ S, (z 1).slot 0 ≠ 0) →
      (∀ z ∈ S, ∀ i, W.base (Γ i 0 1) - WittABC.Generic.slope z * W.base (Γ i 1 1) ≠ 0) →
        ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Deg (wt p) ((T*p^(s-1):ℕ):ℝ) f ∧
          Deg (energy p) (energyCap s (T*p^(s-1))) f ∧ (∀ z ∈ S, waeval z f ≠ 0) ∧
          (∀ i, Low (xWt p) ((1/2-1.074/(2*scale s)) * ((T*p^(s-1):ℕ):ℝ) -
            (1+η) * (p:ℝ)^(s-1)) (pull (Γ i) f)) ∧
          ∀ i j, Low gBase (rowGamma 1.2681443 1.2681443 (scale s) (n j) *
            ((T*p^(s-1):ℕ):ℝ) - (1+η) * n j * (p:ℝ)^(s-1))
              (multiplied p (n j) (pull (Γ i) f)) := by
  have hh : s^6+2 ≤ T := by omega
  filter_upwards [localFromFourpairs s T (by omega) hh η hη hη'] with p hp
  intro inst K _ _ _ Γ hΓ h
  have hT' : 3*s^6 ≤ inputDegree T (p^(s-1)) η := by
    have ht : 3*s^6+2 ≤ T := hT
    have h1 : 1 ≤ p^(s-1) := Nat.one_le_pow _ _ (Fact.out (p := p.Prime)).pos
    unfold inputDegree
    apply Nat.le_floor
    have h2 : 3*(s:ℝ)^6 + 2 ≤ T := by exact_mod_cast ht
    have h3 : 1 ≤ ((p^(s-1):ℕ):ℝ) := by exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    exact le_trans (by linarith : (3:ℝ)*s^6 ≤ T - η/2)
      (le_mul_of_one_le_right (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) s) 6]) h3)
  obtain ⟨F,hn,hw,he,hd,hq⟩ := homogeneousH16 Γ hs hT' h
  obtain ⟨h₁,h₂⟩ := scale_bounds hs
  intro κ n
  exact hp (a := 1.074) (ρ := 1.2681443) (t := 1.2681443) h₁ h₂
    (by norm_num) (by norm_num) (by norm_num) F hn hw he Γ hΓ hd hq n

/-- The earlier degree D₋ used in Transport §6. The power bounds on the
input hold for every n ≥ 2, before the final tame specialization. -/
theorem minusForm {p s T : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
    (hs : 10^5 ≤ s) (hT : 3*s^6+2 ≤ T) (Γ : Fin 3 → MatW p s K)
    (h : estimated Γ ((T-2)*p^(s-1))) :
    ∃ F, initial Γ ((T-2)*p^(s-1)) F := by
  have hp := (Fact.out (p := p.Prime)).pos
  have hD : 3*s^6 ≤ (T-2)*p^(s-1) :=
    (show 3*s^6 ≤ T-2 by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos hp _))
  exact homogeneousH16 _ hs hD h

#print axioms homogeneousH16
#print axioms prescribedH16
#print axioms minusForm
end WittABC.H16
