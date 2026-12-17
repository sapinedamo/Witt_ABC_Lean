import WittABC.Transport.HeightBudget
import OAI.NumberTheory.ABC.Cost.FocusResult
import WittABC.Transport.Replacement
import WittABC.TensorTransfer.T2Activation
import WittABC.TensorTransfer.PricePrefix

/-! Join Transport's §13 one-label activation to OpenAI's comparison at
all replacement primes. All choices of residue fields, masking tests and
decoders occur after the price has been fixed. -/
noncomputable section
namespace WittABC.Transport
open Real NumberField OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis

set_option maxHeartbeats 1600000

variable {K X : Type} [Field K] [NumberField K] [Finite X]
local notation "up" => algebraMap (𝓞 K) K

omit [NumberField K] in
theorem read_price {P : ColdPrice K} {L : Layout Plane X} {pc err : ℝ} {U : X → K}
    (hi : StackPrice.interval pc err (P.val L U)) :
    U ≠ 0 ∧ pc - err ≤ P.real L U ∧ P.real L U ≤ pc := by
  obtain ⟨u,h,hl,hu⟩ := hi
  have hn : U ≠ 0 := fun he => by rw [he, P.val_zero] at h; simp at h
  rw [P.val_eq_real L hn, WithBot.coe_eq_coe] at h
  exact ⟨hn, h.symm ▸ hl, h.symm ▸ hu⟩

/-- Arithmetic and format data for the final contradiction. In particular
the marked bounds are required for each tensor power, and an actual
recovery price and decoding test are required for each eligible prefix. -/
theorem activated_prefixes
    {J : Type} [Fintype J] {H β : ℝ} {s : ℕ}
    (hs : 10^5 ≤ s) (hb : 0 ≤ β) (hh : exp (120000000 * mass s β) ≤ H)
    (P : ColdPrice K) (menu : HeightPrice.Menu P)
    (A M T : Plane) (sites : Finset Plane) (L : Layout Plane (X × J))
    (U C V : List (primePool H) → X × J → 𝓞 K) (pc : ℝ)
    (hA : A ∈ sites) (hM : M ∈ sites) (hT : T ∈ sites)
    (hBonus : Bonus sites {A,M,T}) (hShape : ∃ D : Layout Plane X, L = D.prod (Layout.atom T J))
    (hL : L.supp ⊆ sites) (hwidth : Flat.width sites ≤ H^14)
    (hR : dist A T ≤ (regime s).gap * volumeScale s β + 2)
    (hw : Flat.width sites ≤ (regime s).gap * volumeScale s β + 3)
    (hthree : (regime s).left * tilt s ^ 2 ≤ Flat.width {A,M,T} - dist A T)
    (hfull : Flat.width sites - dist A T ≤ (regime s).right * tilt s ^ 2)
    (hsize : 16 + 8 * log (Nat.card (X × J)) ≤ blockSize s β H * H)
    (bounds : ∀ a : List (primePool H), 1 ≤ a.length → a.length ≤ steps (regime s).mu (mass s β) →
      StackPrice.interval pc ((regime s).loss * (tilt s ^ 2 * mass s β)) (P.val L (up ∘ U a)))
    (localData : ∀ a : List (primePool H), 1 ≤ a.length → a.length < steps (regime s).mu (mass s β) →
      let m := marking (regime s).mu (mass s β)
      let Δ := tilt s ^ 2 * mass s β
      up ∘ V a ≠ 0 ∧
      (∀ (v : Place K) x, v.abv ((up ∘ V a) x) ≤ exp (Gauge.arch v (4 * (blockSize s β H * H)))) ∧
      (∀ (ℓ : primePool H) x, (ℓ.val : 𝓞 K) ∣ V a x - U (a ++ [ℓ]) x) ∧
      (↑(pc - (regime s).loss * Δ) : WithBot ℝ) ≤ P.val L (up ∘ C a) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ m →
        P.val (wave L M j) (markedTensor j (up ∘ U a) (up ∘ C a)) ≤
          ↑((j:ℝ) * P.real L (up ∘ V a) + 300*s*(Flat.width sites + 1))) ∧
      ∃ (k : Type) (_fk : Field k) (B : Type) (_fb : Finite B) (_nb : Nonempty B)
        (D : Type) (_fd : Fintype D) (R : UpperPrice k) (red : 𝓞 K →+* k) (w : ℝ) (N : ℕ),
        R.Recovers w N P red (focal L M A T m) (focus m (U a) (C a)) ∧
        Flat.width sites ≤ w ∧ Nat.card (FocusIdx m (X × J)) * Nat.card B ^ 2 ≤ N ∧
        HasTest R A T B D L (red ∘ U a) (red ∘ C a)
          (pc + dist A T * log (Nat.card B) - (regime s).saving * Δ) ∧
        log (Nat.card D) - log (Nat.card B) ≤
          (regime s).cv * blockLength (workA s β) * s^2 * log s) :
    False := by
  obtain ⟨_,_,_,hμ,hμ',hd,hd'⟩ := regime_correct hs
  obtain ⟨ht,ht',_⟩ := scale_aux hs hb
  have hy := (scale_bounds hs hb).1
  obtain ⟨hH,_,hm,_⟩ := clocks_at_height hμ' hy hh
  have hΔ : tilt s ^ 2 * mass s β ≤ mass s β :=
    mul_le_of_le_one_left (by linarith) ht'
  have hsites : sites.Nonempty := ⟨A,hA⟩
  have hw0 := P.width_nonneg sites hsites
  refine prefix_contradiction P menu sites L H (blockSize s β H) _ _ _ _ pc U V hμ hy hΔ hd hd'
    hH hwidth hm (Nat.cast_nonneg _) (block_at_height hs hb hh) hsites hL hsize ?_ ?_ ?_
  · have hpp : 0 < (primePool H).card := by
      have hp : 0 < H := by linarith
      exact_mod_cast (pow_pos hp 90).trans_le (primePool_card hH)
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hpp
    exact ⟨⟨i,hi⟩, (read_price (bounds [⟨i,hi⟩] le_rfl (steps_pos _ _))).2.1⟩
  · intro a ha
    have hn := steps_pos (regime s).mu (mass s β)
    exact (read_price (bounds a (by omega) ha.le)).2.2
  · intro a ha ha'
    obtain ⟨hu,_,hu'⟩ := read_price (bounds a ha ha'.le)
    obtain ⟨hv,hbnd,hcon,hc,hmark,k,fk,B,fb,nb,D,fd,R,red,w,N,hr,hw',hn,htest,hvol⟩ :=
      localData a ha ha'
    obtain ⟨hv',hf⟩ := charge_at_scale hs hb (show 0 ≤ dist A T from dist_nonneg) hR hw0 hw hvol
    refine ⟨hv,hbnd,hcon,?_⟩
    have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
    have hgain := TensorTransfer.activationGainConcrete (regime s) (marking_ge_two (s := s) hy)
      hs' ht (by linarith) rfl hA hM hT hBonus hShape hL (P.val_eq_real _ hu)
      (P.val_eq_real _ hv) hc hmark hr hw' hn htest hu' hthree hfull hw0 hv'.le hf
    rwa [P.val_eq_real L hv, WithBot.coe_lt_coe] at hgain

end WittABC.Transport
