import WittABC.H16.DecoderRange
import WittABC.H16.DecoderAssembly

/-! Scalar sections suffice when a single ordinary separator fits the row
budget at each centre. The field is common to all foci. The price was
fixed before either the list or the probe family was chosen. -/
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
set_option maxHeartbeats 250000

local notation "s₁₆" => (len : ℝ)
local notation "r₁₆" => regime len
local notation "Λ₁₆" => volumeScale len 2.754
local notation "N₁₆" => steps (TensorTransfer.Design.mu (regime len)) (mass len 2.754)
local notation "b₀" => Transport.bStar len 2.754

theorem rate_cap : 0 < b₀ ∧ b₀/s₁₆^2 ≤ (regime len).cap := by
  have h : (10:ℝ)^40 ≤ len := by exact_mod_cast len_ge
  have hp : 0 < s₁₆ := by linarith
  have he : 105 ≤ Transport.exponent (1/42) .H16 := by
    norm_num [Transport.exponent,Transport.ratio,Transport.beta]
  obtain ⟨_,hl,hu⟩ := Transport.lengthBounds he
  change _ ≤ log s₁₆ at hl
  change log s₁₆ ≤ _ at hu
  norm_num [Transport.exponent,Transport.ratio,Transport.beta] at hu
  have hcap : (regime len).cap = 1/10^30 := by
    rw [regime,ite_eq_right (not_lt.mpr len_ge)]
    rfl
  rw [hcap,div_le_iff₀ (by positivity)]
  unfold Transport.bStar
  refine ⟨mul_pos (by positivity) (by linarith),?_⟩
  have ha : 38*(log s₁₆ + 2.754) ≤ (1/10^30)*s₁₆ := by linarith
  linarith only [mul_le_mul_of_nonneg_left ha hp.le]

theorem number_of_slots : N₁₆ = steps (regime len).mu
    (count*((regime len).cB*Λ₁₆*s₁₆^6*log s₁₆)) := by
  have h := (regime_correct (s:=len) (by have := len_ge; omega)).2.2.1
  rw [h]
  rfl

/-- Transfer the arithmetic monomial equality test to the equality test
of the abstract column type in ResidueData. -/
theorem classical_decode {k L R C B V δ : Type} [Field k] [Fintype R] [Fintype V]
    {n : ℕ} {β : ℝ} {S : L → Fin 3 → Matrix R C k}
    {proj : Matrix B V k} {F : L → Fin n → δ → Matrix V B k}
    {e : DecidableEq C}
    (h : @HasDecode k _ n L (Fin 3) R C B V δ _ e _ β S 0 proj F) :
    @HasDecode k _ n L (Fin 3) R C B V δ _ (Classical.typeDecidableEq C) _ β S 0 proj F := by
  have he : e = Classical.typeDecidableEq C := Subsingleton.elim _ _
  subst e
  exact h

variable {D α δ : Type} [Fintype D] [Fintype α]
    [Fintype δ] [Nonempty δ]

theorem scalar_data {L R C : Type} [Fintype R] [Nonempty R] [Fintype C]
    {n N : ℕ} {P : ColdPrice ℚ} (hr : Recovery P) (r : Design)
    {s Λ rate : ℝ} (hs : r.smin ≤ s) (hΛ : s^3 ≤ Λ) (hn : 1 ≤ n)
    (hN : N = steps r.mu (n*(r.cB*Λ*s^6*log s)))
    (hpos : 0 < rate) (hcap : rate/s^2 ≤ r.cap)
    (m : D → α) (o : D → δ) (A : Fin N → Fin n → Matrix D D ℤ)
    (S : L → Fin 3 → Matrix R C (𝓞 ℚ)) (σ : Fin N → L) (e : DecidableEq C)
    (c : ℕ) (hdec : ∀ (p : ℕ) [Fact p.Prime], c < p →
      @HasDecode (ZMod p) _ n L (Fin 3) R C Unit Unit δ _ e _ (1/rate)
        (fun l j => (S l j).map (DecoderJet.red p)) 0 1 (fun _ _ _ => 1)) :
    ∀ i, Nonempty (ResidueData P r s Λ m o A S σ i) := by
  obtain ⟨p,hp,inst,surj,hm,hc,recov⟩ :=
    recover_all hr r s Λ m o A S σ Unit Unit DecoderJet.red c
  have hs' : 1 ≤ s := by
    apply le_trans _ hs
    cases r <;> norm_num [Design.smin]
  have hlog := Real.log_nonneg hs'
  have : 0 ≤ s := by linarith
  have hv : 0 ≤ r.cv := by cases r <;> norm_num [Design.cv]
  let cost := fun (_ : Fin n) (_ : Unit) =>
    (r.cB*Λ*s^6*log s)/(1.57*s^2)
  let left := fun a j => (A a j).map (Int.castRingHom (ZMod p))
  let right := fun (_ : Fin n) => (1 : Matrix D D (ZMod p))
  let sec := (1 : Matrix Unit Unit (ZMod p))
  let com := fun (_ : Fin n) (_ : Unit) (_ _ : D) => (0 : Matrix Unit Unit (ZMod p))
  have dec := classical_decode (e:=e) (hdec p hp)
  intro i
  obtain ⟨W,hw⟩ := recov i
  refine assemble r hs hΛ hn hN m o A S σ i
    hpos hcap (DecoderJet.red p) surj sec (fun _ _ _ => sec)
    (fun _ _ _ => by ext u v; simp [sec, Matrix.mul_apply]) dec
    ?_ ?_ cost (fun _ _ => le_rfl) left right
    (fun _ _ => (Matrix.mul_one _).symm) (fun _ _ => sec) (fun _ _ => sec)
    (fun _ _ => by ext u v; simp [sec, Matrix.mul_apply]) (fun _ _ => by ext u v; simp [sec, Matrix.mul_apply])
    com ?_ (fun _ _ => zero_cuts _ _) ?_ W p hc hm hw
  · rw [sub_self]; exact mul_nonneg (mul_nonneg hv (sq_nonneg _)) hlog
  · simp only [Fintype.card_unit, Nat.cast_one]
    linarith [show 0 ≤ s^3 by positivity]
  · intro j a x
    simp [com]
  · intro a j
    have eq : DecoderCost.delta (left a j) (fun _ => sec) ((fun _ : δ => sec) ∘ o) =
        fun _ _ => (0 : Matrix Unit Unit (ZMod p)) := by
      funext u v
      simp [DecoderCost.delta]
    change DecoderCost.Cuts D s _ (DecoderCost.delta (left a j)
      (fun _ => sec) ((fun _ : δ => sec) ∘ o))
    rw [eq]
    exact zero_cuts _ _

/-- Construct all fields of ResidueData on the actual H16 list, including
the costs of both probe tests and the common price recovery. -/
theorem residue_on_support (t : Upstream.Ordered) (hh : limit ≤ t.H)
    {P : ColdPrice ℚ} (hr : Recovery P)
    (m : D → α) (o : D → δ) (A : Fin N₁₆ → Fin count → Matrix D D ℤ)
    {L : Type} [Fintype L] (σ : Fin N₁₆ → L)
    (y : L → Coord (widths t) → ℤ) (hy : ∀ l, Valid (read (y l)))
    (hsupp : supportSize y < digits) :
    ∀ i : Fin N₁₆, Nonempty (ResidueData P r₁₆ s₁₆ Λ₁₆ m o A
      (fun l => integralProbe t (order t.H) (y l)) σ i) := by
  let S := fun l => integralProbe t (order t.H) (y l)
  obtain ⟨c,hdec⟩ := decode_large t (order t.H) y hy
    (room_of_support (height_for_digits hh).2.2 hsupp)
  have hs : 10^5 ≤ len := by have := len_ge; omega
  have hs' := (regime_correct hs).1
  obtain ⟨_,_,hΛ,hn,_⟩ := scale_aux hs (β:=2.754) (by norm_num)
  have hn' : 1 ≤ count := by exact_mod_cast hn
  exact scalar_data hr r₁₆ hs' hΛ hn' number_of_slots rate_cap.1 rate_cap.2
    m o A S σ inferInstance c (fun p _ hp => hdec p hp δ count (1/b₀))

#print axioms scalar_data
#print axioms classical_decode
#print axioms rate_cap
#print axioms number_of_slots
#print axioms residue_on_support
end WittABC.H16.Direct
