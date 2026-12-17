import WittABC.AuxiliaryForms.SimultaneousChart
import WittABC.AuxiliaryForms.TransportEvaluation

/-! Transport, cor:span-transport. Directional and power tests share
the same family of points. The prime threshold is independent of the
number of charts and the power list. -/
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial Filter
open WittABC.Powers
noncomputable section

set_option maxHeartbeats 1500000 in
theorem transportWithMultiplier (s T : ℕ) [NeZero s] (hT : 3 ≤ T) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {E₀ : ℝ} (F : WP (Fin 2) s K), F ≠ 0 →
    Homog (wt p) (((T-2)*p^(s-1) : ℕ) : ℝ) F → Deg (energy p) E₀ F →
    ∀ {ι ρ : Type} (Γ : ι → MatW p s K) (n : ρ → ℕ) (α : ι → ℝ) (γ : ι → ρ → ℝ),
      (∀ i, detBase (Γ i) ≠ 0) → (∀ j, 0 < n j) →
      (∀ i, α i ≤ 1/2) → (∀ i j, γ i j ≤ (n j:ℝ)/2) →
      (∀ i, Low (xWt p) (α i * (((T-2)*p^(s-1):ℕ):ℝ)) (pull (Γ i) F)) →
      (∀ i j, Low gBase (γ i j * (((T-2)*p^(s-1):ℕ):ℝ))
        (multiplied p (n j) (pull (Γ i) F))) →
      ∀ S : Finset (Fin 2 → W p s K), S.Nonempty → (Finite K → S.card ≤ Nat.card K) →
      (∀ z ∈ S, (z 1).slot 0 ≠ 0) →
      (∀ z ∈ S, ∀ i, W.base (Γ i 0 1) - slope z * W.base (Γ i 1 1) ≠ 0) →
        ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Deg (wt p) ((T*p^(s-1):ℕ):ℝ) f ∧
          Deg (energy p) (E₀+1/2*(p:ℝ)^(s-1)) f ∧ (∀ z ∈ S, waeval z f ≠ 0) ∧
          (∀ i, Low (xWt p) (α i * ((T*p^(s-1):ℕ):ℝ) - 5/2 * (p:ℝ)^(s-1))
            (pull (Γ i) f)) ∧
          (∀ i j, Low xBase (γ i j * ((T*p^(s-1):ℕ):ℝ) - 5/2 * n j * (p:ℝ)^(s-1))
            (powX p (n j) (pull (Γ i) f))) ∧
          ∀ i j, Low gBase (γ i j * ((T*p^(s-1):ℕ):ℝ) - 5/2 * n j * (p:ℝ)^(s-1))
            (multiplied p (n j) (pull (Γ i) f)) := by
  filter_upwards [transport_orders s T hT] with p hp
  intro inst K _ _ _ E₀ F hf hw he ι ρ Γ n α γ hΓ hn ha hc hd hm S hS size hz adm
  let g : Option ρ → W p s (Parameters s K)
    | none => directionalScalar p s K
    | some j => freeScalar p s K ^ n j
  let e : Option ρ → ℕ
    | none => 1
    | some j => n j
  let a : ι × Option ρ → ℝ
    | (i, none) => α i
    | (i, some j) => γ i j
  have pos : ∀ j, 0 < e j := by
    rintro (_ | j)
    · exact Nat.one_pos
    · exact hn j
  have hb : ∀ j, W.base (g j) = X 0 ^ e j := by
    rintro (_ | j)
    · exact directionalBase
    · exact freeBase (n j)
  have hcap : ∀ k : ι × Option ρ, a k ≤ (e k.2 : ℝ)/2 := by
    rintro ⟨i, _ | j⟩
    · simpa [a, e] using ha i
    · exact hc i j
  have hi : ∀ k : ι × Option ρ,
      C (X 0) ^ ⌈a k * (((T-2)*p^(s-1) : ℕ):ℝ)⌉₊ ∣ affine (chart (Γ k.1) (g k.2)) 0 F := by
    rintro ⟨i, _ | j⟩
    · exact (directionalCriterion (Γ i) _ F).mp (hd i)
    · exact (multiplierCriterion (Γ i) (n j) _ F).mp (hm i j)
  obtain ⟨f, fw, fe, orders, fn⟩ := hp F hf hw he (ι := ι × Option ρ)
    (R := fun _ => Parameters s K) (fun k => chart (Γ k.1) (g k.2))
    (fun _ => 0) (fun _ => X 0) (fun k => e k.2) a (fun _ => chartPrime s K)
    (fun k => chartOrder _ (hΓ k.1) _ _ (hb k.2)) hcap hi S size hz
    (fun z h k => (chartAdmissible (Γ k.1) (g k.2)
      (by rw [hb]; exact dvd_pow_self _ (pos _).ne') _).mpr (adm z h k.1))
  have fm : ∀ i j, Low gBase (γ i j * ((T*p^(s-1):ℕ):ℝ) - 5/2 * n j * (p:ℝ)^(s-1))
      (multiplied p (n j) (pull (Γ i) f)) :=
    fun i j => (multiplierCriterion _ _ _ _).mpr (orders (i, some j))
  refine ⟨f, ?_, fw, fe, fn, ?_, fun i j => specialize (fm i j), fm⟩
  · obtain ⟨z, h⟩ := hS
    exact fun h₀ => fn z h (by rw [h₀, map_zero])
  · intro i
    apply (directionalCriterion _ _ _).mpr
    simpa [a, e, g] using orders (i, none)

set_option maxHeartbeats 1500000 in
theorem transportCharts (s T : ℕ) [NeZero s] (hT : 3 ≤ T) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {E₀ : ℝ} (F : WP (Fin 2) s K), F ≠ 0 →
    Homog (wt p) (((T-2)*p^(s-1) : ℕ) : ℝ) F → Deg (energy p) E₀ F →
    ∀ {ι ρ : Type} (Γ : ι → MatW p s K) (n : ρ → ℕ) (α : ι → ℝ) (γ : ι → ρ → ℝ),
      (∀ i, detBase (Γ i) ≠ 0) → (∀ j, ¬ p ∣ n j) →
      (∀ i, α i ≤ 1/2) → (∀ i j, γ i j ≤ (n j:ℝ)/2) →
      (∀ i, Low (xWt p) (α i * (((T-2)*p^(s-1):ℕ):ℝ)) (pull (Γ i) F)) →
      (∀ i j, Low xBase (γ i j * (((T-2)*p^(s-1):ℕ):ℝ))
        (powX p (n j) (pull (Γ i) F))) →
      ∀ S : Finset (Fin 2 → W p s K), S.Nonempty → (Finite K → S.card ≤ Nat.card K) →
      (∀ z ∈ S, (z 1).slot 0 ≠ 0) →
      (∀ z ∈ S, ∀ i, W.base (Γ i 0 1) - slope z * W.base (Γ i 1 1) ≠ 0) →
        ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Deg (wt p) ((T*p^(s-1):ℕ):ℝ) f ∧
          Deg (energy p) (E₀+1/2*(p:ℝ)^(s-1)) f ∧ (∀ z ∈ S, waeval z f ≠ 0) ∧
          (∀ i, Low (xWt p) (α i * ((T*p^(s-1):ℕ):ℝ) - 5/2 * (p:ℝ)^(s-1))
            (pull (Γ i) f)) ∧
          (∀ i j, Low xBase (γ i j * ((T*p^(s-1):ℕ):ℝ) - 5/2 * n j * (p:ℝ)^(s-1))
            (powX p (n j) (pull (Γ i) f))) ∧
          ∀ i j, Low gBase (γ i j * ((T*p^(s-1):ℕ):ℝ) - 5/2 * n j * (p:ℝ)^(s-1))
            (multiplied p (n j) (pull (Γ i) f)) := by
  filter_upwards [transportWithMultiplier s T hT] with p hp
  intro inst K _ _ _ E₀ F hf hw he ι ρ Γ n α γ hΓ hn ha hc hd hm
  have pos (j : ρ) : 0 < n j :=
    Nat.pos_of_ne_zero fun h => hn j (h.symm ▸ dvd_zero p)
  exact hp F hf hw he Γ n α γ hΓ pos ha hc hd
    (fun i j => (tame (hn j) _ _).mpr (hm i j))

#print axioms transportWithMultiplier
#print axioms transportCharts
end
end WittABC.Generic
