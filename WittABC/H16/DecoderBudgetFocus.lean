import WittABC.H16.Arithmetic
import WittABC.H16.VariableFocus
import WittABC.H16.DecoderBudget

/-!
# Visible prefixes for H16

S. Pineda Montoya, Transport, Zenodo bundle 3.0.0, §§9–13.
As in missing_focus the words may depend on the prime scenario. The
probe family on a tested list has exactly N slots, with the distinguished
probe in every unoccupied position. The arithmetic size hypotheses are
only those for the endpoint alphabets and the synchronized schedule.
-/
noncomputable section
namespace WittABC.H16
open NumberField Real StackPrice TensorTransfer
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.HeightPrice (Menu)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open WittABC.Transport (primePool steps primePool_card prefix_contradiction clocks_at_height
  regime regime_correct scale_aux volumeScale mass workB)
open scoped Classical
local notation "up" => algebraMap (𝓞 ℚ) ℚ
set_option maxHeartbeats 1200000

/-- The one price precedes the words, primes, prefix, focus and residue field. -/
theorem visible_focus (u : WittABC.Triple)
    (h : u.rad ^ 42 ≤ u.c ^ 41) (hh : limit ≤ u.H) :
    let t := Upstream.ordered u
    let r := regime len
    let Λ := volumeScale len 2.754
    let b := workB len 2.754
    let g := r.gap*Λ
    let N := steps r.mu (mass len 2.754)
    let T := order t.H
    ∃ P : ColdPrice ℚ, ∃ z f, Menu P ∧ Recovery P ∧ StackLaw P ∧ ProbeWitness t z f ∧
    ∀ {D α δ : Type} [Fintype D] [Nonempty D]
      [Fintype α] [Nonempty α] [Fintype δ] [Nonempty δ]
      (m : D → α) (o : D → δ)
      (Rw : Fin count → List (Encoding.Move D))
      (Lw : Scenario t.H → Fin N → Fin count → List (Encoding.Move D)),
      Balanced m → Balanced o → size α ≤ b → size δ ≤ r.lambdaR*g*b →
      size D ≤ t.H^3 →
      (∀ (p : primePool t.H) i j, List.Forall₂
        (fun (l v : Encoding.Move D) => OAI.NumberTheory.ABC.Transport.red p.val l.mat = OAI.NumberTheory.ABC.Transport.red p.val v.mat)
          (Lw none i j) (Lw (some p) i j)) →
      (∀ p i, wordCost t Lw Rw (some p) i ≤ T*heightRoot t^995) →
      (∀ i, wordCost t Lw Rw none i ≤ charge t) →
      ∃ x : List (primePool t.H), 1 ≤ x.length ∧ ∃ hx : x.length < N,
        IsEmpty (ResidueData P r len Λ m o (listA t (transports t Lw Rw) x)
          ((tested t z) ∘ fillLabels N none some x) id ⟨x.length,hx⟩) := by
  intro t r Λ b g N T
  obtain ⟨P,menu,hrec,hlaw,_⟩ := commonPrice
  obtain ⟨hT,hT',_,_,hold,hsep,z,f,w,_,_,features⟩ := arithmetic_inputs u h hh
  refine ⟨P,z,f,menu,hrec,hlaw,w,?_⟩
  intro D α δ _ _ _ _ _ _ m o Rw Lw hm ho hin hout hD hc other target
  let A := listA t (transports t Lw Rw)
  have ha := features m o Rw Lw hc other target
  have hs : 10^5 ≤ len := by have := len_ge; omega
  have hh' : limit ≤ t.H := by rwa [Upstream.ordered_H]
  have hd : t.R ≤ (1-1/42)*t.H := by
    rw [Upstream.ordered_R,Upstream.ordered_H]
    exact u.integer42.mpr h
  obtain ⟨hw,hsize,htall⟩ := decoder_budgets t hh' hd D α δ hin hout hD
  have hs' := (regime_correct hs).1
  obtain ⟨_,_,hΛ,hn,_⟩ := scale_aux hs (β:=2.754) (by norm_num)
  have hn' : 1 ≤ count := by exact_mod_cast hn
  have hy := (Transport.scale_bounds hs (β:=2.754) (by norm_num)).1
  have he : r.cB*Λ*(len:ℝ)^6*log len = b := by
    have hb : r.cB = Transport.costB len := (regime_correct hs).2.2.1
    rw [hb]
    rfl
  have htr (x : List (primePool t.H)) (hx : x.length < N) :
      ∀ (v : Place ℚ) (y x' : Fin count → D),
        v.abv (∏ j, (A x ⟨x.length,hx⟩ j (y j) (x' j) : ℚ)) ≤ exp (Gauge.arch v (charge t)) := by
    unfold A listA
    rw [newSlot]
    exact Encoding.array_transport (Lw none) Rw (s:=(len:ℝ)) (T:=(T:ℝ)) (h:=t.H) target _
  refine visible_variable_focus P menu r hs' hΛ hn' hm ho A (fun x => (ha x).1)
    w.rowSupport w.aspect none some hT hT' hold f w.light w.mean.le
    (fun v => w.target v 0) w.saving htr ?_ ?_ ?_ ?_ ?_ hw hsize ?_ ?_
    (fun x => (ha x).2.1) (fun x => (ha x).2.2)
  · rw [he]; exact hy
  · rw [he]; exact hh'
  · rw [he]; rfl
  · rw [he]; exact hin
  · rw [he]; exact hout
  · rw [he]; exact hsep
  · rw [he]; exact htall

#print axioms visible_focus
end WittABC.H16
