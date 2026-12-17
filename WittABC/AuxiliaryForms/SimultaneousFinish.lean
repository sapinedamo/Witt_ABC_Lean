import WittABC.AuxiliaryForms.SimultaneousAmplify
import WittABC.AuxiliaryForms.SimultaneousDescent
import WittABC.AuxiliaryForms.SimultaneousLoss

/-! Transport A.3, assembly of Steps 2, 3, 5 and 6 with the explicit
covariance and generator data. The local orders u are natural lower bounds
for the input form. They can be its exact orders. -/
noncomputable section
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Effective.Line MvPolynomial
variable {K ι : Type*} [Field K] {s p : ℕ} [NeZero s]
    [Fact p.Prime] [CharP K p] [PerfectRing K p]
    {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)] [∀ i, Algebra K (R i)]

theorem finishEvaluation {A D₀ D : ℕ} {ε E₀ : ℝ}
    (ha : 0 < A) (hA : 4*(s : ℝ) < ε*A)
    (hε : 1/((p : ℝ)-1) < ε/4) (hD : (D₀ : ℝ)+ε*(p:ℝ)^(s-1) ≤ D)
    (ψ : ∀ i, WP (Fin 2) s K →ₐ[K] WP (Fin 2) s (R i))
    (τ : ∀ i, R i) (δ : ∀ i, WP (Fin 2) s (R i)) (e u : ι → ℕ)
    (prime : ∀ i, Prime (C (τ i) : WP (Fin 2) s (R i)))
    (det : ∀ i, C (τ i) ^ e i ∣ δ i ∧ ¬ C (τ i) ^ (e i+1) ∣ δ i)
    (cov : ∀ i, Covariant p (ψ i).toRingHom (δ i ^ (p^s-1)))
    (S : Finset (Fin 2 → W p s K)) (size : Finite K → S.card ≤ Nat.card K)
    (hz : ∀ z ∈ S, (z 1).slot 0 ≠ 0)
    (adm : ∀ z ∈ S, ∀ i, ¬ C (τ i) ∣ ψ i (line s (slope z)))
    (G : Set (WP (Fin 2) s K))
    (gen : ∀ g ∈ G, Homog (wt p) ((A*D₀+p^(s-1) : ℕ) : ℝ) g ∧
      Deg (energy p) (A*E₀+((s-1 : ℕ) : ℝ)*(p:ℝ)^(s-1)) g ∧
      ∀ i, C (τ i) ^ (A*u i - s*e i*p^(s-1)) ∣ ψ i g)
    (inter : ∃ h : WP (Fin 2) s K, h ≠ 0 ∧ h ∈ Span.base (Fin 2) s K ∧
      h ∈ Submodule.span (Span.base (Fin 2) s K) (nonemptyProducts G)) :
    ∃ f : WP (Fin 2) s K, Deg (wt p) D f ∧ Deg (energy p) (E₀+ε*(p:ℝ)^(s-1)) f ∧
      (∀ i, C (τ i) ^ ⌈(u i : ℝ) - (1+ε)*e i*(p:ℝ)^(s-1)⌉₊ ∣ ψ i f) ∧
      ∀ z ∈ S, waeval z f ≠ 0 := by
  have hp := (Fact.out (p := p.Prime)).one_lt
  have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
  obtain ⟨hw, he⟩ := amplificationSlack hp hs ha hA hD E₀
  let c (i : ι) := A*u i - s*e i*p^(s-1)
  obtain ⟨ν, m, hm, hv⟩ :=
    amplify hp G A _ D _ _ ha hw he ψ (fun i => C (τ i)) c gen inter
  refine simultaneousWitt S size _ _ ψ (fun i => C (τ i)) _ ?_
  intro z hzs
  obtain ⟨g, hg, hg₀⟩ := amplifiedPoint _ _ ψ _ _ prime hv z (hz z hzs) (adm z hzs)
  obtain ⟨gd, ge, go⟩ := (amplified_mem _ _ _ _ _ _ _).mp hg
  obtain ⟨f, t, hn, fd, fe, fo, ft⟩ :=
    descendPair ψ τ δ e prime det cov z D _ ν (fun i => m*c i) g hg₀ gd.deg ge go
  exact ⟨f, fd, fe, fun i => (pow_dvd_pow _ (lossBound hp hs ha hA hε hm (ft i))).trans (fo i), hn⟩

#print axioms finishEvaluation
end WittABC.Generic
end
