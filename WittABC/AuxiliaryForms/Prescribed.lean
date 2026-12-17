import WittABC.AuxiliaryForms.SimultaneousFinish
import WittABC.AuxiliaryForms.DerivativeLoss

/-! Assembly of the simultaneous evaluation argument in Transport A.3.
Orders are expressed by divisibility. An input lower bound u may be the
full order. The determinant must have exact order e. -/
noncomputable section
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

theorem prime_slack {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, 1 / ((p:ℝ)-1) < ε/4 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4/ε + 1)
  filter_upwards [eventually_ge_atTop n] with p hp
  have hc : (n:ℝ) ≤ p := by exact_mod_cast hp
  have hm : 4/ε < (p:ℝ)-1 := by linarith
  have hp' : 0 < (p:ℝ)-1 := lt_trans (by positivity) hm
  rw [div_lt_iff₀ hp']
  linarith [(div_lt_iff₀ hε).mp hm]

set_option maxHeartbeats 1000000 in
theorem prescribed_eval_of_covariance (s U₀ : ℕ) [NeZero s] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {D₀ : ℕ} {E₀ : ℝ} (F : WP (Fin 2) s K), F ≠ 0 →
    D₀ ≤ U₀ * p^(s-1) → Homog (wt p) D₀ F → Deg (energy p) E₀ F →
    ∀ {ι : Type} {R : ι → Type} [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
      [∀ i, Algebra K (R i)] [∀ i, CharP (R i) p]
      (M : ∀ i, MatW p s (R i)) (b : ∀ i, Fin 2 → W p s (R i))
      (τ : ∀ i, R i) (e u : ι → ℕ),
      (∀ i, Prime (C (τ i) : WP (Fin 2) s (R i))) →
      (∀ i, (C (τ i) : WP (Fin 2) s (R i)) ^ e i ∣ C (detBase (M i)) ∧
        ¬ (C (τ i) : WP (Fin 2) s (R i)) ^ (e i + 1) ∣ C (detBase (M i))) →
      (∀ i, C (τ i) ^ u i ∣ affine (M i) (b i) F) →
      (∀ i, Covariant p (affine (K := K) (M i) (b i)).toRingHom
        (C (detBase (M i)) ^ (p^s - 1))) →
      ∀ S : Finset (Fin 2 → W p s K), (Finite K → S.card ≤ Nat.card K) →
      (∀ z ∈ S, (z 1).slot 0 ≠ 0) →
      (∀ z ∈ S, ∀ i, ¬ C (τ i) ∣ affine (M i) (b i) (line s (slope z))) →
      ∀ D : ℕ, (D₀:ℝ) + ε*(p:ℝ)^(s-1) ≤ D →
        ∃ f : WP (Fin 2) s K, Deg (wt p) D f ∧ Deg (energy p) (E₀+ε*(p:ℝ)^(s-1)) f ∧
          (∀ i, C (τ i) ^ ⌈(u i:ℝ) - (1+ε)*e i*(p:ℝ)^(s-1)⌉₊ ∣ affine (M i) (b i) f) ∧
          ∀ z ∈ S, waeval z f ≠ 0 := by
  obtain ⟨A, h⟩ := exists_nat_gt (4 * (s:ℝ) / ε)
  have hs := NeZero.pos s
  have ha : 0 < A := by exact_mod_cast (lt_trans (by positivity) h : 0 < (A:ℝ))
  have hA : 4 * (s:ℝ) < ε * A := by linarith [(div_lt_iff₀ hε).mp h]
  filter_upwards [prescribedSpan s (A * U₀), prime_slack hε] with p hp hε'
  intro inst K _ _ _ D₀ E₀ F hn hd hw he ι R _ _ _ _ M b τ e u prime det hu cov S size hz adm D hD
  have hw' : Deg (wt p) ((A * U₀ : ℕ) * (p:ℝ)^(s-1)) (F ^ A) := by
    apply (hw.pow A).deg.mono
    exact_mod_cast (show A * D₀ ≤ A * U₀ * p^(s-1) by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hd)
  have inter := hp (F^A) (pow_ne_zero _ hn) hw'
  refine finishEvaluation ha hA hε' hD (fun i => affine (M i) (b i)) τ
    (fun i => C (detBase (M i))) e u prime det cov S size hz adm (generators p (F^A)) ?_ inter
  intro g hg
  have hb := powered_bidegree hw he hg
  exact ⟨hb.1,hb.2,fun i => generator_order (M i) (b i) (prime i) (det i).2 (hu i) hg⟩

end WittABC.Generic
