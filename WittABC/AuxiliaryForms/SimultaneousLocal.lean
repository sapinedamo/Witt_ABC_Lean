import WittABC.AuxiliaryForms.SimultaneousChart
import WittABC.AuxiliaryForms.LocalRefinement

/-! The change of weight in cor:local-special. Start with a homogeneous
witness at the floor printed in the paper. Its existence from the counts
in prop:fourpairs is a separate problem. -/
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial Filter
open WittABC.Powers
noncomputable section

set_option maxHeartbeats 1500000 in
theorem localFromForm (s T : ℕ) [NeZero s] (hs : 2 ≤ s)
    (hT : s^6+2 ≤ T) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {c : ℝ}, 1 ≤ c → ∀ (F : WP (Fin 2) s K), F ≠ 0 →
    Homog (wt p) (inputDegree T (p^(s-1)) η : ℝ) F → Deg (energy p) (c * inputDegree T (p^(s-1)) η) F →
    ∀ {ι ρ : Type} (Γ : ι → MatW p s K) (n : ρ → ℕ) (α : ι → ℝ) (γ : ι → ρ → ℝ),
      (∀ i, detBase (Γ i) ≠ 0) → (∀ j, ¬ p ∣ n j) →
      (∀ i, α i ≤ 1/2) → (∀ i j, γ i j ≤ (n j:ℝ)/2) →
      (∀ i, Low (xWt p) (α i * (inputDegree T (p^(s-1)) η : ℝ)) (pull (Γ i) F)) →
      (∀ i j, Low xBase (γ i j * (inputDegree T (p^(s-1)) η : ℝ))
        (powX p (n j) (pull (Γ i) F))) →
      ∀ S : Finset (Fin 2 → W p s K), S.Nonempty → (Finite K → S.card ≤ Nat.card K) →
      (∀ z ∈ S, (z 1).slot 0 ≠ 0) →
      (∀ z ∈ S, ∀ i, W.base (Γ i 0 1) - slope z * W.base (Γ i 1 1) ≠ 0) →
        ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Deg (wt p) ((T*p^(s-1):ℕ):ℝ) f ∧
          Deg (energy p) (c * ((T*p^(s-1):ℕ):ℝ)) f ∧ (∀ z ∈ S, waeval z f ≠ 0) ∧
          (∀ i, Low (xWt p) (α i * ((T*p^(s-1):ℕ):ℝ) - (1+η) * (p:ℝ)^(s-1))
            (pull (Γ i) f)) ∧
          (∀ i j, Low xBase (γ i j * ((T*p^(s-1):ℕ):ℝ) - (1+η) * n j * (p:ℝ)^(s-1))
            (powX p (n j) (pull (Γ i) f))) ∧
          ∀ i j, Low gBase (γ i j * ((T*p^(s-1):ℕ):ℝ) - (1+η) * n j * (p:ℝ)^(s-1))
            (multiplied p (n j) (pull (Γ i) f)) := by
  filter_upwards [refined_orders s T hs hT η hη hη'] with p hp
  intro inst K _ _ _ c hL F hf hw he ι ρ Γ n α γ hΓ hn ha hc hd hm S hS size hz adm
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
    · change 0 < n j
      exact Nat.pos_of_ne_zero fun h => hn j (by rw [h]; exact dvd_zero _)
  have hb : ∀ j, W.base (g j) = X 0 ^ e j := by
    rintro (_ | j)
    · exact directionalBase
    · exact freeBase (n j)
  have hcap : ∀ k : ι × Option ρ, a k ≤ (e k.2 : ℝ)/2 := by
    rintro ⟨i, _ | j⟩
    · simpa [a, e] using ha i
    · exact hc i j
  have hi : ∀ k : ι × Option ρ,
      C (X 0) ^ ⌈a k * (inputDegree T (p^(s-1)) η : ℝ)⌉₊ ∣ affine (chart (Γ k.1) (g k.2)) 0 F := by
    rintro ⟨i, _ | j⟩
    · exact (directionalCriterion (Γ i) _ F).mp (hd i)
    · exact (tameChart (Γ i) (hn j) _ F).mp (hm i j)
  obtain ⟨f, fw, fe, orders, fn⟩ := hp F hL hf hw he (ι := ι × Option ρ)
    (R := fun _ => Parameters s K) (fun k => chart (Γ k.1) (g k.2))
    (fun _ => 0) (fun _ => X 0) (fun k => e k.2) a (fun _ => chartPrime s K)
    (fun k => chartOrder _ (hΓ k.1) _ _ (hb k.2)) hcap hi S size hz
    (fun z h k => (chartAdmissible (Γ k.1) (g k.2)
      (by rw [hb]; exact dvd_pow_self _ (pos _).ne') _).mpr (adm z h k.1))
  have fm : ∀ i j, Low gBase (γ i j * ((T*p^(s-1):ℕ):ℝ) - (1+η) * n j * (p:ℝ)^(s-1))
      (multiplied p (n j) (pull (Γ i) f)) :=
    fun i j => (multiplierCriterion _ _ _ _).mpr (orders (i, some j))
  refine ⟨f, ?_, fw, fe, fn, ?_, fun i j => specialize (fm i j), fm⟩
  · obtain ⟨z, h⟩ := hS
    exact fun h₀ => fn z h (by rw [h₀, map_zero])
  · intro i
    apply (directionalCriterion _ _ _).mpr
    simpa [a, e, g] using orders (i, none)

/-- The piecewise power slope from cor:local-special. -/
def rowGamma (ρ t L : ℝ) (n : ℕ) : ℝ :=
  if n = 1 then 0 else ((n:ℝ)-1)/2 - (n*ρ-t)/(2*L)

theorem rowGammaBound {ρ t L : ℝ} (hL : 0 < L) (hρ : 0 ≤ ρ) (ht : t ≤ 2*ρ)
    {n : ℕ} (hn : 1 ≤ n) : rowGamma ρ t L n ≤ (n:ℝ)/2 := by
  unfold rowGamma
  split
  · positivity
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have h : 0 ≤ (n*ρ-t)/(2*L) :=
      div_nonneg (by linarith [mul_le_mul_of_nonneg_right hn' hρ]) (by positivity)
    linarith

set_option maxHeartbeats 1500000 in
/-- Specialize to the P, Q_n and energy expressions of prop:fourpairs.
Only the homogeneous input at the specified floor is required. -/
theorem localFromFourpairs (s T : ℕ) [NeZero s] (hs : 2 ≤ s)
    (hT : s^6+2 ≤ T) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {a ρ t L : ℝ}, 0 < L → L ≤ 1.019*s → 0 ≤ a → 0 ≤ ρ → t ≤ 2*ρ →
    ∀ (F : WP (Fin 2) s K), F ≠ 0 →
    Homog (wt p) (inputDegree T (p^(s-1)) η : ℝ) F →
    Deg (energy p) (1.019*s*(inputDegree T (p^(s-1)) η : ℝ)/L) F →
    ∀ {ι : Type} (Γ : ι → MatW p s K), (∀ i, detBase (Γ i) ≠ 0) →
      (∀ i, Low (xWt p) ((inputDegree T (p^(s-1)) η : ℝ)/2 -
        a*((inputDegree T (p^(s-1)) η : ℝ)/(2*L))) (pull (Γ i) F)) →
      (∀ i (n : ℕ), 2 ≤ n → Low xBase
        (((n:ℝ)-1)*(inputDegree T (p^(s-1)) η : ℝ)/2 - (n*ρ-t)*((inputDegree T (p^(s-1)) η : ℝ)/(2*L)))
        (powX p n (pull (Γ i) F))) →
      ∀ {κ : Type} (n : κ → ℕ), (∀ j, 1 ≤ n j ∧ n j < p) →
      ∀ S : Finset (Fin 2 → W p s K), S.Nonempty → (Finite K → S.card ≤ Nat.card K) →
      (∀ z ∈ S, (z 1).slot 0 ≠ 0) →
      (∀ z ∈ S, ∀ i, W.base (Γ i 0 1) - slope z * W.base (Γ i 1 1) ≠ 0) →
        ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Deg (wt p) ((T*p^(s-1):ℕ):ℝ) f ∧
          Deg (energy p) (1.019*s*((T*p^(s-1):ℕ):ℝ)/L) f ∧ (∀ z ∈ S, waeval z f ≠ 0) ∧
          (∀ i, Low (xWt p) ((1/2-a/(2*L)) * ((T*p^(s-1):ℕ):ℝ) - (1+η) * (p:ℝ)^(s-1))
            (pull (Γ i) f)) ∧
          ∀ i j, Low gBase (rowGamma ρ t L (n j) * ((T*p^(s-1):ℕ):ℝ) -
            (1+η) * n j * (p:ℝ)^(s-1)) (multiplied p (n j) (pull (Γ i) f)) := by
  filter_upwards [localFromForm s T hs hT η hη hη'] with p hp
  intro inst K _ _ _ a ρ t L hL hL' ha hρ ht F hf hw he ι Γ hΓ hd hm κ n hn S hS size hz adm
  have h₁ : 1 ≤ 1.019*s/L := (one_le_div hL).mpr hL'
  have heq (x : ℝ) : 1.019*s*x/L = 1.019*s/L*x := by ring
  rw [heq] at he
  have h₂ (j : κ) : ¬ p ∣ n j :=
    fun h => (hn j).2.not_ge (Nat.le_of_dvd (hn j).1 h)
  have h₃ : 1/2-a/(2*L) ≤ (1:ℝ)/2 := sub_le_self _ (by positivity)
  have h₄ (i : ι) : Low (xWt p)
      ((1/2-a/(2*L)) * inputDegree T (p^(s-1)) η) (pull (Γ i) F) := by
    rw [show ∀ x : ℝ, (1/2-a/(2*L))*x = x/2-a*(x/(2*L)) by intro x; ring]
    exact hd i
  have h₅ (i : ι) (j : κ) : Low xBase
      (rowGamma ρ t L (n j) * inputDegree T (p^(s-1)) η) (powX p (n j) (pull (Γ i) F)) := by
    unfold rowGamma
    split
    · rw [zero_mul]
      apply Low.any
      intro k
      unfold xBase
      split <;> norm_num
    · have h := (hn j).1
      rw [show ∀ x : ℝ, (((n j:ℝ)-1)/2-(n j*ρ-t)/(2*L))*x =
        ((n j:ℝ)-1)*x/2 - (n j*ρ-t)*(x/(2*L)) by intro x; ring]
      exact hm i (n j) (by omega)
  obtain ⟨f, fn, fw, fe, fz, fd, _, fm⟩ :=
    hp h₁ F hf hw he Γ n (fun _ => 1/2-a/(2*L)) (fun _ j => rowGamma ρ t L (n j))
      hΓ h₂ (fun _ => h₃) (fun _ j => rowGammaBound hL hρ ht (hn j).1) h₄ h₅
      S hS size hz adm
  rw [heq]
  exact ⟨f, fn, fw, fe, fz, fd, fm⟩

#print axioms localFromForm
#print axioms rowGammaBound
#print axioms localFromFourpairs
end
end WittABC.Generic
