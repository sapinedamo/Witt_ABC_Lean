import WittABC.AuxiliaryForms.TransportEvaluation

/-! A.4. The sharpened specialization. This step takes the local
form from Proposition A.1 as input at the stated floor, before invoking
the simultaneous evaluation theorem. -/
noncomputable section
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

def inputDegree (T P : ℕ) (η : ℝ) := ⌊(T - η/2) * P⌋₊

theorem floor_gap {s T P : ℕ} {η : ℝ} (hT : s^6 + 2 ≤ T) (he : 0 < η) (he' : η ≤ 1)
    (hp : 2/η ≤ P) :
    let D := inputDegree T P η
    s^6 * P ≤ D ∧ D ≤ T*P ∧ (D:ℝ) + η/2 * P ≤ (T:ℝ)*P ∧
      (T:ℝ)*P ≤ D + η * P := by
  have hP : 2 ≤ η * (P:ℝ) := by linarith [(div_le_iff₀ he).mp hp]
  have ht : (s:ℝ)^6 + 2 ≤ T := by exact_mod_cast hT
  have hlo : (T - η/2) * P < (inputDegree T P η : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhi : (inputDegree T P η : ℝ) ≤ (T - η/2) * P :=
    Nat.floor_le (mul_nonneg (by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) s) 6]) (by positivity))
  have hu := mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α := ℝ) P)
  have hf := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) P)
  dsimp only
  refine ⟨?_,?_,by linarith,by linarith⟩
  · exact_mod_cast (show (s:ℝ)^6 * P ≤ inputDegree T P η by linarith)
  · exact_mod_cast (show (inputDegree T P η:ℝ) ≤ T * (P:ℝ) by linarith)

theorem eta_loss {P D T e : ℕ} {a η : ℝ} 
    (hd : (T:ℝ)*P ≤ D + η * P) (hd' : D ≤ T*P) (ha : a ≤ (e:ℝ)/2) :
    ⌈a * ((T*P:ℕ):ℝ) - (1+η)*e*P⌉₊ ≤
    ⌈(⌈a*(D:ℝ)⌉₊:ℝ) - (1+η/2)*e*P⌉₊ := by
  apply Nat.ceil_mono
  rw [Nat.cast_mul]
  have h₁ : (D:ℝ) ≤ T*(P:ℝ) := by exact_mod_cast hd'
  have h₂ := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h₁)
  have h₃ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) e)
  linarith [Nat.le_ceil (a*(D:ℝ))]

theorem eventually_large {s : ℕ} (hs : 2 ≤ s) (η : ℝ) :
    ∀ᶠ p : ℕ in atTop, 2/η ≤ (↑(p^(s-1):ℕ):ℝ) := by
  obtain ⟨n,h⟩ := exists_nat_gt (2/η)
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 1] with p hp hp'
  have h₀ : p ≤ p^(s-1) := le_self_pow₀ hp' (by omega)
  exact h.le.trans (by exact_mod_cast hp.trans h₀)

set_option maxHeartbeats 1300000 in
theorem refined_orders (s T : ℕ) [NeZero s] (hs : 2 ≤ s) (hT : s^6+2 ≤ T)
    (η : ℝ) (he : 0 < η) (he' : η ≤ 1) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {c : ℝ} (F : WP (Fin 2) s K), 1 ≤ c → F ≠ 0 →
    Homog (wt p) (inputDegree T (p^(s-1)) η : ℝ) F → Deg (energy p) (c * inputDegree T (p^(s-1)) η) F →
    ∀ {ι : Type} {R : ι → Type} [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
      [∀ i, Algebra K (R i)] [∀ i, CharP (R i) p]
      (M : ∀ i, MatW p s (R i)) (b : ∀ i, Fin 2 → W p s (R i))
      (τ : ∀ i, R i) (e : ι → ℕ) (a : ι → ℝ),
      (∀ i, Prime (C (τ i) : WP (Fin 2) s (R i))) →
      (∀ i, (C (τ i) : WP (Fin 2) s (R i)) ^ e i ∣ C (detBase (M i)) ∧
        ¬ (C (τ i) : WP (Fin 2) s (R i)) ^ (e i + 1) ∣ C (detBase (M i))) →
      (∀ i, a i ≤ (e i:ℝ)/2) →
      (∀ i, C (τ i) ^ ⌈a i * (inputDegree T (p^(s-1)) η : ℝ)⌉₊ ∣ affine (M i) (b i) F) →
      ∀ S : Finset (Fin 2 → W p s K), (Finite K → S.card ≤ Nat.card K) →
      (∀ z ∈ S, (z 1).slot 0 ≠ 0) →
      (∀ z ∈ S, ∀ i, ¬ C (τ i) ∣ affine (M i) (b i) (line s (slope z))) →
        ∃ f : WP (Fin 2) s K, Deg (wt p) ((T*p^(s-1):ℕ):ℝ) f ∧
          Deg (energy p) (c * ((T*p^(s-1):ℕ):ℝ)) f ∧
          (∀ i, C (τ i) ^ ⌈a i * ((T*p^(s-1):ℕ):ℝ) - (1+η) * e i * (p:ℝ)^(s-1)⌉₊ ∣
            affine (M i) (b i) f) ∧ ∀ z ∈ S, waeval z f ≠ 0 := by
  filter_upwards [prescribed_eval_of_covariance s T (η/2) (by positivity),
    eventually_large hs η] with p hp hP
  intro inst K _ _ _ c F hc hn hw henergy ι R _ _ _ _ M b τ e a prime det ha hu S size hz adm
  let D := inputDegree T (p^(s-1)) η
  obtain ⟨_,hd,hgap,hgap'⟩ := floor_gap hT he he' hP
  have hD : (D:ℝ) + η/2*(p:ℝ)^(s-1) ≤ ((T*p^(s-1):ℕ):ℝ) := by
    rw [Nat.cast_mul, ← Nat.cast_pow]
    exact hgap
  obtain ⟨f,hd',he'',ho,hf⟩ := hp F hn hd hw henergy M b τ e _ prime det hu
    (fun i => affineCovariance (K := K) (M i) (b i)) S size hz adm _ hD
  refine ⟨f,hd',he''.mono ?_,fun i => ?_,hf⟩
  · have h₀ := mul_le_mul_of_nonneg_right hc (show 0 ≤ η/2 * (p:ℝ)^(s-1) by positivity)
    have hc' : 0 ≤ c := by linarith
    have h₁ := mul_le_mul_of_nonneg_left hD hc'
    unfold D at h₁
    linarith
  · apply dvd_trans _ (ho i)
    apply pow_dvd_pow
    have h := eta_loss hgap' hd (ha i)
    rw [Nat.cast_pow] at h
    exact h

end WittABC.Generic
