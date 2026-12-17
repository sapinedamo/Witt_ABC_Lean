import WittABC.TensorTransfer.T2Gain
import OAI.NumberTheory.ABC.Cost.FocusResult

/-!
# Gain before replacing the distinguished label
Transport §13. Apply OpenAI's activation theorem to the original cold
price and the recovery price at a single residue prime.
-/
noncomputable section
namespace WittABC.TensorTransfer
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Real

set_option maxHeartbeats 1400000

theorem activationGain (activation : Activation) (r : Design)
    {K k : Type} [Field K] [NumberField K] [Field k]
    {X H B V : Type} [Finite X] [Fintype H] [Finite B] [Nonempty B] [Fintype V]
    {A M T : Plane} {sites : Finset Plane}
    {m : ℕ} {L : Layout Plane (X × H)}
    {U C Uplus : X × H → 𝓞 K}
    {P : ColdPrice K} {R : UpperPrice k} {red : 𝓞 K →+* k}
    {u uplus pc s t y widthBudget : ℝ} {sizeBudget : ℕ}
    (hm : 2 ≤ m) (hs : 0 < s) (ht : 0 < t) (hy : 100 ≤ y)
    (hm' : m = ⌈exp (r.mu*y)⌉₊)
    (hA : A ∈ sites) (hM : M ∈ sites) (hT : T ∈ sites)
    (hBonus : Bonus sites {A, M, T})
    (hShape : ∃ D : Layout Plane X, L = D.prod (Layout.atom T H))
    (hL : L.supp ⊆ sites)
    (hU : P.val L (algebraMap _ K ∘ U) = ↑u)
    (hPlus : P.val L (algebraMap _ K ∘ Uplus) = ↑uplus)
    (hC : (↑(pc - r.loss * (t^2*y)) : WithBot ℝ) ≤ P.val L (algebraMap _ K ∘ C))
    (hMarked : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      P.val (wave L M i) (markedTensor i (algebraMap _ K ∘ U) (algebraMap _ K ∘ C)) ≤
        ↑((i : ℝ) * uplus + 300*s*(Flat.width sites + 1)))
    (hRec : R.Recovers widthBudget sizeBudget P red (focal L M A T m) (focus m U C))
    (hw : Flat.width sites ≤ widthBudget)
    (hn : Nat.card (FocusIdx m (X × H)) * Nat.card B ^ 2 ≤ sizeBudget)
    (hTest : HasTest R A T B V L (red ∘ U) (red ∘ C)
      (pc + dist A T * log (Nat.card B) - r.saving * (t^2*y)))
    (hbench : u ≤ pc)
    (hthree : r.left * t^2 ≤ Flat.width {A,M,T} - dist A T)
    (hfull : Flat.width sites - dist A T ≤ r.right * t^2)
    (hw₀ : 0 ≤ Flat.width sites)
    (hv : dist A T * (log (Nat.card V) - log (Nat.card B)) ≤ r.volume * (t^2*y))
    (hf : (1 + 300*s*(Flat.width sites+1)) + 3*Flat.width sites*log 2 + 1 <
      0.01 * (t^2*y)) :
    (↑(u + 1 / (m : ℝ)) : WithBot ℝ) < P.val L (algebraMap _ K ∘ Uplus) := by
  rw [hPlus, WithBot.coe_lt_coe]
  by_contra! hlow
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hfees : 0 ≤ 1 + 300*s*(Flat.width sites + 1) := by positivity
  have coupons (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ m) :
      P.val (wave L M i) (markedTensor i (algebraMap _ K ∘ U) (algebraMap _ K ∘ C)) ≤
        ↑((i : ℝ) * u + (1 + 300*s*(Flat.width sites + 1))) := by
    refine (hMarked i hi hi').trans (WithBot.coe_le_coe.mpr ?_)
    have h1 := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg i)
    have h2 : (i : ℝ) * (1/m) ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ hm₀, mul_one, one_mul]
      exact_mod_cast hi'
    linarith only [h1, h2]
  have hact := activation hm hA hM hT hBonus hShape hL hU hC hfees coupons hRec hw hn hTest
  exact activationContradiction r hy ht hm' hbench hthree hfull hw₀ hv hf hact

/-- The same gain using OpenAI's proved activation theorem. -/
theorem activationGainConcrete (r : Design)
    {K k : Type} [Field K] [NumberField K] [Field k]
    {X H B V : Type} [Finite X] [Fintype H] [Finite B] [Nonempty B] [Fintype V]
    {A M T : Plane} {sites : Finset Plane}
    {m : ℕ} {L : Layout Plane (X × H)}
    {U C Uplus : X × H → 𝓞 K}
    {P : ColdPrice K} {R : UpperPrice k} {red : 𝓞 K →+* k}
    {u uplus pc s t y widthBudget : ℝ} {sizeBudget : ℕ}
    (hm : 2 ≤ m) (hs : 0 < s) (ht : 0 < t) (hy : 100 ≤ y)
    (hm' : m = ⌈exp (r.mu*y)⌉₊)
    (hA : A ∈ sites) (hM : M ∈ sites) (hT : T ∈ sites)
    (hBonus : Bonus sites {A, M, T})
    (hShape : ∃ D : Layout Plane X, L = D.prod (Layout.atom T H))
    (hL : L.supp ⊆ sites)
    (hU : P.val L (algebraMap _ K ∘ U) = ↑u)
    (hPlus : P.val L (algebraMap _ K ∘ Uplus) = ↑uplus)
    (hC : (↑(pc - r.loss * (t^2*y)) : WithBot ℝ) ≤ P.val L (algebraMap _ K ∘ C))
    (hMarked : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      P.val (wave L M i) (markedTensor i (algebraMap _ K ∘ U) (algebraMap _ K ∘ C)) ≤
        ↑((i : ℝ) * uplus + 300*s*(Flat.width sites + 1)))
    (hRec : R.Recovers widthBudget sizeBudget P red (focal L M A T m) (focus m U C))
    (hw : Flat.width sites ≤ widthBudget)
    (hn : Nat.card (FocusIdx m (X × H)) * Nat.card B ^ 2 ≤ sizeBudget)
    (hTest : HasTest R A T B V L (red ∘ U) (red ∘ C)
      (pc + dist A T * log (Nat.card B) - r.saving * (t^2*y)))
    (hbench : u ≤ pc)
    (hthree : r.left * t^2 ≤ Flat.width {A,M,T} - dist A T)
    (hfull : Flat.width sites - dist A T ≤ r.right * t^2)
    (hw₀ : 0 ≤ Flat.width sites)
    (hv : dist A T * (log (Nat.card V) - log (Nat.card B)) ≤ r.volume * (t^2*y))
    (hf : (1 + 300*s*(Flat.width sites+1)) + 3*Flat.width sites*log 2 + 1 <
      0.01 * (t^2*y)) :
    (↑(u + 1 / (m : ℝ)) : WithBot ℝ) < P.val L (algebraMap _ K ∘ Uplus) :=
  activationGain activation r hm hs ht hy hm' hA hM hT hBonus hShape hL hU hPlus hC
    hMarked hRec hw hn hTest hbench hthree hfull hw₀ hv hf

#print axioms activationGain
#print axioms activationGainConcrete
end WittABC.TensorTransfer
