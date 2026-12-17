import WittABC.AuxiliaryForms.Prescribed
import WittABC.AuxiliaryForms.SimultaneousCovariance

/-! Transport, Corollary A.3, simultaneous specialization with arbitrary
affine tests of the specified determinant orders. The chart argument
identifies the test divisors with directional and power orders. -/
noncomputable section
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

theorem loss_five_halves {a : ℝ} {T e P : ℕ} (hT : 3 ≤ T) (ha : a ≤ (e:ℝ)/2) :
    ⌈a * ((T * P : ℕ) : ℝ) - 5/2 * e * P⌉₊ ≤
      ⌈(⌈a * (((T-2) * P : ℕ) : ℝ)⌉₊:ℝ) - (1+(1:ℝ)/2) * e * P⌉₊ := by
  apply Nat.ceil_mono
  apply le_trans _ (sub_le_sub (Nat.le_ceil _) (le_refl _))
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) P)]

set_option maxHeartbeats 1400000 in
theorem transport_orders (s T : ℕ) [NeZero s] (hT : 3 ≤ T) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {E₀ : ℝ} (F : WP (Fin 2) s K), F ≠ 0 →
    Homog (wt p) (((T-2)*p^(s-1) : ℕ) : ℝ) F → Deg (energy p) E₀ F →
    ∀ {ι : Type} {R : ι → Type} [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
      [∀ i, Algebra K (R i)] [∀ i, CharP (R i) p]
      (M : ∀ i, MatW p s (R i)) (b : ∀ i, Fin 2 → W p s (R i))
      (τ : ∀ i, R i) (e : ι → ℕ) (a : ι → ℝ),
      (∀ i, Prime (C (τ i) : WP (Fin 2) s (R i))) →
      (∀ i, (C (τ i) : WP (Fin 2) s (R i)) ^ e i ∣ C (detBase (M i)) ∧
        ¬ (C (τ i) : WP (Fin 2) s (R i)) ^ (e i + 1) ∣ C (detBase (M i))) →
      (∀ i, a i ≤ (e i:ℝ)/2) →
      (∀ i, C (τ i) ^ ⌈a i * (((T-2)*p^(s-1) : ℕ):ℝ)⌉₊ ∣ affine (M i) (b i) F) →
      ∀ S : Finset (Fin 2 → W p s K), (Finite K → S.card ≤ Nat.card K) →
      (∀ z ∈ S, (z 1).slot 0 ≠ 0) →
      (∀ z ∈ S, ∀ i, ¬ C (τ i) ∣ affine (M i) (b i) (line s (slope z))) →
        ∃ f : WP (Fin 2) s K, Deg (wt p) ((T*p^(s-1):ℕ):ℝ) f ∧
          Deg (energy p) (E₀+1/2*(p:ℝ)^(s-1)) f ∧
          (∀ i, C (τ i) ^ ⌈a i * ((T*p^(s-1):ℕ):ℝ) - 5/2 * e i * (p:ℝ)^(s-1)⌉₊ ∣
            affine (M i) (b i) f) ∧ ∀ z ∈ S, waeval z f ≠ 0 := by
  filter_upwards [prescribed_eval_of_covariance s (T-2) (1/2) (by norm_num)] with p hp
  intro inst K _ _ _ E₀ F hn hw he ι R _ _ _ _ M b τ e a prime det ha hu S size hz adm
  have hD : ((((T-2)*p^(s-1)):ℕ):ℝ) + 1/2*(p:ℝ)^(s-1) ≤ ((T*p^(s-1):ℕ):ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_ofNat, Nat.cast_pow]
    linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (s-1)]
  obtain ⟨f,hd,he',ho,hf⟩ := hp F hn le_rfl hw he M b τ e _ prime det hu
    (fun i => affineCovariance (K := K) (M i) (b i)) S size hz adm _ hD
  refine ⟨f,hd,he',fun i => ?_,hf⟩
  apply dvd_trans _ (ho i)
  apply pow_dvd_pow
  have h := loss_five_halves (P := p^(s-1)) hT (ha i)
  rw [Nat.cast_pow] at h
  exact h

end WittABC.Generic
