import WittABC.H16.DecoderResidue
import WittABC.H16.DecoderBudgetIdentity

/-! Transport §§6, 10 and 13. Scope of the ordinary construction.
The restriction to a visible list keeps every differences/spike tensor
unchanged. No support estimate is postulated about the whole prime menu. -/
noncomputable section
namespace WittABC.H16.Direct
open NumberField Real StackPrice TensorTransfer Filter
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.HeightPrice (Menu)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open WittABC.Transport (primePool marking steps regime regime_correct scale_aux volumeScale mass workB)
open scoped Classical
set_option maxHeartbeats 1700000

local notation "s₁₆" => (len : ℝ)
local notation "r₁₆" => regime len
local notation "Λ₁₆" => volumeScale len 2.754
local notation "N₁₆" => steps (TensorTransfer.Design.mu (regime len)) (mass len 2.754)
local notation "b₀" => Transport.bStar len 2.754

/-- At every focus of every list with fewer than k distinct centres,
we construct residue data from the actual probes for *any* integral transport.
In particular every prefix of length at most k - 2 is covered. -/
theorem h16_direct (u : WittABC.Triple) (h : u.rad ^ 42 ≤ u.c ^ 41) (hh : limit ≤ u.H) :
    let t := Upstream.ordered u
    let N := N₁₆
    ∃ P : ColdPrice ℚ, ∃ z f, Menu P ∧ Recovery P ∧ StackLaw P ∧ ProbeWitness t z f ∧
      (∀ {D α δ : Type} [Fintype D] [Fintype α] [Fintype δ] [Nonempty δ]
        (m : D → α) (o : D → δ) (A : Fin N → Fin count → Matrix D D ℤ)
        (x : List (primePool t.H)),
        let σ := fillLabels N none some x
        supportSize (z ∘ σ) < digits ∨ x.length + 1 < digits →
        ∀ i, Nonempty (ResidueData P r₁₆ s₁₆ Λ₁₆ m o A ((tested t z) ∘ σ) id i)) ∧
      (∃ x : List (primePool t.H), 1 ≤ x.length ∧ ∃ hx : x.length < N,
        digits ≤ supportSize (z ∘ fillLabels N none some x) ∧ digits ≤ x.length + 1 ∧
        IsEmpty (ResidueData (n:=count) P r₁₆ s₁₆ Λ₁₆ (id : Unit → Unit) (id : Unit → Unit)
          (fun _ _ => (1 : Matrix Unit Unit ℤ))
          ((tested t z) ∘ fillLabels N none some x) id ⟨x.length,hx⟩)) := by
  intro t N
  obtain ⟨P,z,f,menu,recov,law,w,x,hx,hxN,empty⟩ := identity_focus u h hh
  have ht : limit ≤ t.H := by rwa [Upstream.ordered_H]
  refine ⟨P,z,f,menu,recov,law,w,?_,?_⟩
  · intro D α δ _ _ _ _ m o A a σ hs
    have he : supportSize (z ∘ σ) < digits :=
      hs.elim id (fun h' => lt_of_le_of_lt (support_list N z a) h')
    exact residue_on_support t ht recov m o A id (z ∘ σ) (fun j => w.valid (σ j)) he
  · let σ := fillLabels N none some x
    have he : digits ≤ supportSize (z ∘ σ) := by
      by_contra! small
      obtain ⟨d⟩ := residue_on_support t ht recov (id : Unit → Unit) (id : Unit → Unit)
        (fun _ _ => (1 : Matrix Unit Unit ℤ)) id (z ∘ σ) (fun j => w.valid (σ j)) small
        ⟨x.length,hxN⟩
      exact empty.false d
    exact ⟨x,hx,hxN,he,he.trans (support_list N z x),empty⟩

#print axioms h16_direct
end WittABC.H16.Direct
