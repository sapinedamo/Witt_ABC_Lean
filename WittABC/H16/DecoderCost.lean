import WittABC.H16.DecoderCostCuts
import WittABC.TensorTransfer.PriceBounds
import OAI.NumberTheory.ABC.Cost.LogCard

/-! Transport §§11–12, the cost field for a concrete chain. This price
estimate is uniform over all decoder and probe kernels, including both
the prefix differences and the spike. -/
noncomputable section
namespace WittABC.H16.DecoderCost
open Finset Matrix Real
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.MatrixApprox
open WittABC.TensorTransfer WittABC.StackPrice
open scoped Classical
set_option maxHeartbeats 350000

open OAI.NumberTheory.Transcendence.Tensor

variable {k B V R C D α δ I E : Type} [Field k] {n N : ℕ}
    [Fintype B] [Nonempty B] [Fintype V] [Nonempty V] [Fintype R] [Nonempty R]
    [Fintype C] [Fintype D] [Fintype α] [Fintype δ] [Nonempty δ] [Fintype I] [Fintype E]
variable (m : D → α) (o : D → δ)
  (left : Fin N → Fin n → Matrix D I k) (right : Fin n → Matrix I D k)
  (input : Fin n → α → Matrix V B k) (F : Fin N → Fin n → δ → Matrix V B k)
  (hub : Fin n → I → Matrix V B k) (common : Fin n → E → I → D → Matrix V B k)

theorem costs (W : UpperPrice k) (r : Design)
    {s Λ rate width : ℝ} {cap : ℕ} (hs : r.smin ≤ s) (hΛ : s^3 ≤ Λ)
    (hN : N = WittABC.Transport.steps r.mu (n*(r.cB*Λ*s^6*log s)))
    (mid : W.HasMid width cap) (hw : 2 ≤ width)
    (hc : Nat.card ((Fin n → B) × (Fin n → D) × (Fin N × (Fin n → D)) ×
      (Fin n → V)) ≤ cap)
    (cost : Fin n → E → ℝ)
    (saving : ∀ j e, (r.cB*Λ*s^6*log s)/(1.57*s^2) ≤ cost j e)
    (hcommon : ∀ j e, Cuts D s (cost j e) (common j e))
    (hindividual : ∀ t j, Cuts D s (r.chi*rate*(r.cB*Λ*s^6*log s))
      (delta (left t j) (hub j) (F t j ∘ o))) :
    let a := 1/r.uL
    let g := r.gap*Λ
    let t := 0.318/s^2
    let u := sites (Support.layout a g t)
    let J := arrayLayout a g t n N α D δ R C
    let pc := budget n a g t α D δ R
    ∀ dec : (Fin n → δ) → Matrix ((Fin n → B) × R) ((Fin n → V) × R) k,
      ∀ G : Fin N → Fin 3 → Matrix R C k,
      ∀ w : ↥(kept n (r.d rate n) (r.e rate n) E),
      let p := r.pattern cost saving w
      W.Cheap (J.prod (Layout.wire (u 0) (u 3) (Fin n → B)))
        (Masks.stepTerm m o left right input F hub (chain left common) G dec w.val)
        (routed s a g (n*size D) p.active n (size B) (size V) p.loss p.charge pc) := by
  intro a g t u J pc dec G w p
  obtain ⟨ha,hg,_,_⟩ := designGeometry r hs hΛ
  obtain ⟨ht,ht'⟩ := r.time_bound hs
  have hs0 : 0 < s := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hm⟩ := r.positive
    have h := hm.trans hs
    linarith
  let S : Scene := ⟨g,t,by unfold g; linarith,by
    unfold t
    exact ⟨by linarith, by linarith⟩⟩
  have hp : pc = dist (Scene.pt (-a) 0) S.L * log (Nat.card (Fin n → α)) + n*size D +
      dist S.M S.T * log (Nat.card ((Fin n → δ) × R)) := by
    change budget n a g t α D δ R =
      dist (u 0) (u 1) * size (Fin n → α) + n*size D +
      dist (u 2) (u 3) * size ((Fin n → δ) × R)
    obtain ⟨h₁,_,h₂⟩ := slopeDistances a g t
    have hx : size ((Fin n → δ) × R) = size (Fin n → δ) + size R :=
      log_nat_card_prod _ _
    unfold u
    rw [h₁,h₂,hx,sizeTuples,sizeTuples]
    rfl
  obtain ⟨hh,hv⟩ := cutRanks m o left right input F hub common r hN cost saving
    hcommon hindividual w
  exact Masks.termBound m o left right input F hub (chain left common) G dec w.val W S
    ha.le hs0 rfl mid hw ((card_cut (D:=D) (V:=V) (B:=B) (N:=N) w.val).trans hc)
    hh hv (by rw [size,Nat.card_eq_fintype_card]) (by rw [size,Nat.card_eq_fintype_card]) hp

#print axioms costs
end WittABC.H16.DecoderCost
