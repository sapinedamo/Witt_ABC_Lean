import WittABC.H16.DecoderResidue
import WittABC.H16.DecoderJetAction
import WittABC.H16.DecoderCostSchedule

/-! The general H16 route, at a fixed list with arbitrary support.
The residue prime is chosen before all the finite-field data. No price,
retained pattern estimate or decoder is required of the packet builder. -/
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
set_option maxHeartbeats 320000

local notation "s₁₆" => (len : ℝ)
local notation "r₁₆" => regime len
local notation "Λ₁₆" => volumeScale len 2.754
local notation "N₁₆" => steps (TensorTransfer.Design.mu (regime len)) (mass len 2.754)
local notation "b₀" => Transport.bStar len 2.754

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Transport (discrepancy)
open DecoderCost
local notation "B₁₆" => workB len 2.754
local notation "H₁₆" => (decoderKappa*B₁₆)

variable {L R C D α B V : Type}
  [Fintype R] [Nonempty R] [Fintype C] [Fintype D] [Fintype α]
  [Fintype B] [Nonempty B] [Fintype V] [Nonempty V]

/-- The polynomial test in §10.8 and the local horizontal discrepancies
of §9 suffice. The two cuts and all cost fields are consequences. -/
theorem packet_route {P : ColdPrice ℚ} (hr : Recovery P)
    (S : L → Fin 3 → Matrix R C (𝓞 ℚ)) (σ : Fin N₁₆ → L)
    (ℓ : ℕ) (A : ℕ → ℝ) (hℓ : (ℓ:ℝ) ≤ s₁₆^3+1)
    (hfirst : A 0 = decoderFirst)
    (hnext : ∀ i < ℓ, A (i+1) = A i * (1 + 1/(1000*s₁₆)))
    (hend : A ℓ ≤ 2.055*decoderKappa*B₁₆)
    (m : D → α) (o : D → Fin (decoderHub (A ℓ)))
    (U : Fin N₁₆ → Fin count → Matrix D D ℤ)
    (vol : size V - size B ≤ (regime len).cv*s₁₆^2*log s₁₆)
    (cutoff : ℕ) :
    let δ := Fin (decoderHub (A ℓ))
    ∃ p : ℕ, cutoff < p ∧ ∃ _hp : Fact p.Prime,
    ∀ (X : Type) (z : L → X → W p len (ZMod p)) (d ρ : ℝ)
      (proj : Matrix B V (ZMod p)) (F : L → Fin count → δ → Matrix V B (ZMod p))
      (input : Fin count → α → Matrix V B (ZMod p))
      (T : Fin count → ℕ → Matrix D D (ZMod p)) (f : Fin count → ℕ → D → Matrix V B (ZMod p))
      (hub : Fin count → δ → Matrix V B (ZMod p))
      (left : Fin N₁₆ → Fin count → Matrix D D (ZMod p)),
      0 ≤ d →
      DecoderJet.ScalarTest z d ρ (1/b₀) proj F →
      (∀ l, HasCert z (fun l j => (S l j).map (DecoderJet.red p)) 0 l d ρ) →
      (∀ l j a, proj * F l j a = 1) →
      (∀ j a, proj * input j a = 1) →
      (∀ j a, proj * hub j a = 1) →
      (∀ j, f j 0 = input j ∘ m) → (∀ j, f j (ℓ+1) = hub j ∘ o) →
      (∀ t j, (U t j).map (Int.castRingHom (ZMod p)) = left t j * travel (T j) (ℓ+1)) →
      (∀ j i, i ≤ ℓ → (Nat.card (Set.range (f j i)):ℝ) ≤ exp (0.76*s₁₆^2*A i)) →
      (∀ j i, i < ℓ →
        ((discrepancy (f j i) (f j (i+1)) (T j i)).rank : ℝ) ≤
        (Fintype.card D:ℝ) * Fintype.card B * exp (-(0.488*A i))) →
      (∀ j, ((discrepancy (f j ℓ) (f j (ℓ+1)) (T j ℓ)).rank : ℝ) ≤
        (Fintype.card D:ℝ) * Fintype.card B * exp (-H₁₆)) →
      (∀ t j, ((discrepancy (hub j ∘ o) (F (σ t) j ∘ o) (left t j)).rank : ℝ) ≤
        (Fintype.card D:ℝ) * Fintype.card B * exp (-H₁₆)) →
      ∀ i, Nonempty (ResidueData P r₁₆ s₁₆ Λ₁₆ m o U S σ i) := by
  intro δ
  obtain ⟨p,hp,inst,surj,hm,hc,recov⟩ :=
    recover_all hr r₁₆ s₁₆ Λ₁₆ m o U S σ B V DecoderJet.red cutoff
  refine ⟨p,hp,inst,?_⟩
  intro X z d ρ proj F input T f hub left hd test cert sec secIn secHub hstart he prod hs hr' hrnd hi i
  have hδ : 0 < decoderHub (A ℓ) := Nat.ceil_pos.mpr (exp_pos _)
  have : Nonempty (Fin (decoderHub (A ℓ))) := ⟨⟨0,hδ⟩⟩
  obtain ⟨W,hw⟩ := recov i
  have hlen : 10^5 ≤ len := by have := len_ge; omega
  obtain ⟨_,_,hΛ,hn,_⟩ := scale_aux hlen (β:=2.754) (by norm_num)
  have hn' : 1 ≤ count := by exact_mod_cast hn
  have hb : (regime len).cB * Λ₁₆ * s₁₆^6 * log s₁₆ = B₁₆ := by
    rw [(regime_correct hlen).2.2.1]
    rfl
  have hh := schedule ℓ A hfirst hnext hend T f o hub he
    hs hr' hrnd left (F ∘ σ) hi
  obtain ⟨common,save,split,hcom,hind⟩ := hh
  have hd' := DecoderJet.decode_of_certificate hd test cert
  refine assemble r₁₆ (regime_correct hlen).1 hΛ hn' number_of_slots m o U S σ i
    rate_cap.1 rate_cap.2 (DecoderJet.red p) surj proj F sec
    hd' vol ?_
    (fun _ e => loss ℓ A e.val) ?_ left (fun j => travel (T j) (ℓ+1)) prod input
    (fun j => hub j ∘ o) secIn (fun j x => secHub j (o x))
    common ?_ hcom ?_ W p hc hm hw
  · rw [Fintype.card_fin, Nat.cast_add,Nat.cast_one]
    linarith
  · intro j e
    rw [hb]
    exact save e
  · intro j y x
    rw [split,hstart]
    rfl
  · rw [hb]
    exact hind

#print axioms packet_route
end WittABC.H16.Direct
