import WittABC.H16.DecoderRecovery
import WittABC.H16.DecoderCost

/-! Transport §§10–12. Assemble residue data from local channels at
one prime. The signed sums, decoder tests, prices and recovery budgets
are derived here for the same integral focus. -/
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

open DecoderCost OAI.NumberTheory.Transcendence.MatrixApprox
variable {L R C D α δ B V : Type} {n N : ℕ}
variable [Fintype R] [Fintype C] [Fintype D] [Fintype α] [Fintype δ]
variable [Fintype B] [Fintype V]

variable [Nonempty δ] [Nonempty R]

theorem assemble {P : ColdPrice ℚ} (r : Design) {s Λ : ℝ}
    (hs : r.smin ≤ s) (hΛ : s^3 ≤ Λ) (hn : 1 ≤ n)
    (hN : N = steps r.mu (n*(r.cB*Λ*s^6*log s)))
    (m : D → α) (o : D → δ) (A : Fin N → Fin n → Matrix D D ℤ)
    (S : L → Fin 3 → Matrix R C (𝓞 ℚ)) (σ : Fin N → L) (i : Fin N)
    {k I E : Type} [Field k] [Fintype I] [Fintype E] [Nonempty B] [Nonempty V]
    {rate : ℝ} (hp : 0 < rate) (hcap : rate/s^2 ≤ r.cap)
    (q : 𝓞 ℚ →+* k) (surj : Function.Surjective q)
    (proj : Matrix B V k) (F : L → Fin n → δ → Matrix V B k)
    (sec : ∀ l j d, proj * F l j d = 1)
    (decode : HasDecode (1/rate) (fun l j => (S l j).map q) 0 proj F)
    (vol : size V - size B ≤ r.cv*s^2*log s)
    (card : (Fintype.card E : ℝ) ≤ s^3+2)
    (cost : Fin n → E → ℝ)
    (saving : ∀ j e, (r.cB*Λ*s^6*log s)/(1.57*s^2) ≤ cost j e)
    (left : Fin N → Fin n → Matrix D I k) (right : Fin n → Matrix I D k)
    (product : ∀ t j, (A t j).map (Int.castRingHom k) = left t j * right j)
    (input : Fin n → α → Matrix V B k) (hub : Fin n → I → Matrix V B k)
    (secIn : ∀ j x, proj * input j x = 1)
    (secHub : ∀ j x, proj * hub j x = 1)
    (common : Fin n → E → I → D → Matrix V B k)
    (split : ∀ j i x, ∑ e, common j e i x = right j i x • (input j (m x) - hub j i))
    (hcom : ∀ j e, Cuts D s (cost j e) (common j e))
    (hind : ∀ t j, Cuts D s (r.chi*rate*(r.cB*Λ*s^6*log s))
      (delta (left t j) (hub j) (F (σ t) j ∘ o)))
    (W : UpperPrice k) (cap : ℕ) (hc : rectangle n N B D V ≤ cap) :
    let z := marking r.mu (n*(r.cB*Λ*s^6*log s))
    let u := sites (Support.layout (1/r.uL) (r.gap*Λ) (0.318/s^2))
    let J := arrayLayout (1/r.uL) (r.gap*Λ) (0.318/s^2) n N α D δ R C
    let width := max 2 (Flat.width (fullSites u))
    Nat.card (FocusIdx z (Format n N α D δ R C)) * Nat.card (Fin n → B) ^ 2 ≤ cap →
    W.Recovers width cap P q (focal J (u 2) (u 0) (u 3) z)
      (focus z (integral m o A (differences S σ i.val)) (integral m o A (spike S σ i 0))) →
    Nonempty (ResidueData P r s Λ m o A S σ i) := by
  intro z u J width hcap' hr
  refine ⟨{
    k := k
    B := B
    V := V
    I := I
    E := E
    rate := rate
    positive := hp
    cap := hcap
    q := q
    surj := surj
    proj := proj
    F := F
    sectionF := sec
    decode := decode
    lower := lower (sec (σ i) ⟨0,hn⟩ (Classical.arbitrary δ))
    volume := vol
    card := card
    cost := cost
    saving := saving
    left := left
    right := right
    product := product
    input := input
    hub := hub
    sectionIn := secIn
    sectionHub := secHub
    chain := chain left common
    splitChain := splitChain m o left right input (F ∘ σ) hub common split
    W := W
    widthBudget := width
    sizeBudget := cap
    recovered := ⟨hr,le_max_right _ _,hcap'⟩
    costs := ?_
  }⟩
  intro a g t u' J' pc dec G _ w
  exact DecoderCost.costs (R:=R) (C:=C) (rate:=rate) m o left right input (F ∘ σ)
    hub common W r hs hΛ hN hr.mid (le_max_left _ _) hc cost saving hcom hind dec G w

theorem zero_cuts {k : Type} [Field k] (s loss : ℝ) :
    Cuts D s loss (fun (_ _ : D) => (0 : Matrix V B k)) :=
  ⟨LowRank.zero.mono (exp_pos _).le,LowRank.zero.mono (exp_pos _).le⟩

#print axioms assemble
#print axioms zero_cuts
end WittABC.H16.Direct
