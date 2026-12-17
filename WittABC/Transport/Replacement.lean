import WittABC.Transport.Iteration
import WittABC.Transport.Primes
import WittABC.Transport.Scale
import OAI.NumberTheory.ABC.Effective.Price.Transfer
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-! Transport §13. A fixed price, a fixed layout, the actual prime pool
and integral tensors. -/
noncomputable section
namespace WittABC.Transport
open Real NumberField OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith

variable {K X : Type} [Field K] [NumberField K] [Finite X]
local notation "up" => algebraMap (𝓞 K) K

/-- The final replacement argument with the unmodified price-menu theorem.
The local tensors must still be built for each prefix. -/
theorem prefix_contradiction
    (P : ColdPrice K) (menu : HeightPrice.Menu P)
    (sites : Finset Plane) (L : Layout Plane X)
    (H T μ y Δ d pc : ℝ)
    (U V : List (primePool H) → X → 𝓞 K)
    (hμ : 0 ≤ μ) (hy : 10^5 ≤ y) (hΔ : Δ ≤ y) (hd : 0 ≤ d) (hd' : d < 15000)
    (hH : 10000 ≤ H) (hw : Flat.width sites ≤ H^14) (hm : (marking μ y : ℝ) ≤ H)
    (hT : 0 ≤ T) (hT' : T ≤ H^5)
    (hs : sites.Nonempty) (hsupp : L.supp ⊆ sites)
    (hsize : 16 + 8 * log (Nat.card X) ≤ T * H)
    (start : ∃ i, pc - d * Δ ≤ P.real L (up ∘ U [i]))
    (finish : ∀ a : List (primePool H), a.length = steps μ y → P.real L (up ∘ U a) ≤ pc)
    (localBounds : ∀ a : List (primePool H), 1 ≤ a.length → a.length < steps μ y →
      up ∘ V a ≠ 0 ∧
      (∀ (v : Place K) x, v.abv ((up ∘ V a) x) ≤ exp (Gauge.arch v (4 * (T * H)))) ∧
      (∀ (ℓ : primePool H) x, (ℓ.val : 𝓞 K) ∣ V a x - U (a ++ [ℓ]) x) ∧
      P.real L (up ∘ U a) + 1 / (marking μ y : ℝ) < P.real L (up ∘ V a)) :
    False := by
  have hm0 := marking_pos μ y
  have count := primePool_budget hH hw hm0 hm hT hT'
  refine exhaust hμ hy hΔ hd hd' (fun a => P.real L (up ∘ U a)) start finish ?_
  intro a ha ha'
  obtain ⟨hne, habv, hc, hgain⟩ := localBounds a ha ha'
  obtain ⟨ℓ, hℓ⟩ := Effective.Price.transfer P menu sites L (primePool H)
    (V a) (fun ℓ => U (a ++ [ℓ])) (T*H) (1/(2*marking μ y))
    (primePool_prime H) (by positivity) count hs hsupp hne hsize habv hc
  refine ⟨ℓ, ?_⟩
  have he : 1 / (marking μ y : ℝ) = 2 * (1 / (2 * marking μ y)) := by ring
  linarith only [he, hgain, hℓ]

end WittABC.Transport
