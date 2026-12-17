import WittABC.TensorTransfer.PriceLaw
import WittABC.TensorTransfer.PriceJump
import WittABC.TensorTransfer.PriceTest
import OAI.NumberTheory.ABC.Transport.EvenFibers
import OAI.NumberTheory.ABC.Cost.Main
import OAI.NumberTheory.ABC.Cost.FocusResult

/-! Transport §10, common rational price. The existential witness
precedes every choice of list, format, placement and selected block. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.ABC.HeightPrice (Menu)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

set_option maxHeartbeats 2000000

/-- The upstream equal-fibre hypothesis on a replicated list
gives the positive product splitting used in the stack proof. -/
theorem balancedEven {D α : Type} [Fintype D] [Fintype α] [Nonempty D]
    {m : D → α} (hm : OAI.NumberTheory.ABC.Transport.EvenFibers m) : Balanced m := by
  obtain ⟨e,he⟩ := hm.exists_prod
  exact ⟨Fin (Fintype.card D / Fintype.card α), inferInstance,
    ⟨(e (Classical.arbitrary D)).2⟩,e,he⟩

/-- Same witness for P1, P2 and P3, with the activation interface supplied
by the audited upstream proof. -/
theorem commonPrice :
    ∃ P : ColdPrice ℚ, Menu P ∧ Recovery P ∧ StackLaw P ∧ Activation := by
  obtain ⟨P,hmenu,hrec⟩ := prices ℚ
  exact ⟨P,hmenu,hrec,stackLaw P,activation⟩

#print axioms balancedEven
#print axioms commonPrice

/- Transport §§12–13, one list extension on the rational price.
The common test and the marked inequality are both derived in this
theorem. Per-pattern costs and arithmetic data remain explicit inputs. -/
section Single

open OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open WittABC.TensorTransfer
open NumberField Real
open scoped Classical

set_option maxHeartbeats 4400000

variable {k L R C B V α δ D I E : Type} [Field k] {n N : ℕ}
variable [Fintype R] [Nonempty R] [Fintype C] [Nonempty C]
variable [Fintype D] [Nonempty D] [Fintype α] [Nonempty α] [Fintype δ] [Nonempty δ]
variable [Fintype V] [Fintype B] [Nonempty B] [Fintype I] [Fintype E]
variable {m : D → α} {o : D → δ} {A : Fin N → Fin n → Matrix D D ℤ}
variable {S : L → Fin 3 → Matrix R C (𝓞 ℚ)}
variable {rate s Λ widthBudget h old : ℝ} {sizeBudget : ℕ}
variable {proj : Matrix B V k} {F : L → Fin n → δ → Matrix V B k}
variable {q : 𝓞 ℚ →+* k}

theorem singleJump {P : ColdPrice ℚ} (menu : Menu P) (r : Design)
    (hs : r.smin ≤ s) (hΛ : s^3 ≤ Λ) (hn : 1 ≤ n)
    (hm : Balanced m) (ho : Balanced o)
    (hA : ∀ i j, (A i j).det ≠ 0) (hS : separate S)
    (hq : Function.Surjective q)
    (hβ : 0 < rate) (hcap : rate/s^2 ≤ r.cap) (hproj : ∀ s j d, proj * F s j d = 1)
    (hd : HasDecode (1/rate) (fun s l => (S s l).map q) 0 proj F)
    (hr : log ((Nat.card R : ℝ)/Nat.card C) ≤ n)
    (hl : size B ≤ size V) (hv : size V - size B ≤ r.cv*s^2*log s)
    (σ : Fin N → L) (i : Fin N) (hi : 0 < i.val) (W : UpperPrice k)
    (hcard : (Fintype.card E : ℝ) ≤ s^3+2)
    (cost : Fin n → E → ℝ)
    (hcost : ∀ i j, (r.cB*Λ*s^6*log s)/(1.57*s^2) ≤ cost i j)
    (L₀ : Fin N → Fin n → Matrix D I k) (U₀ : Fin n → Matrix I D k)
    (hprod : ∀ i j, (A i j).map (Int.castRingHom k) = L₀ i j * U₀ j)
    (input : Fin n → α → Matrix V B k) (hub : Fin n → I → Matrix V B k)
    (hi₀ : ∀ j x, proj * input j x = 1) (hh₀ : ∀ j x, proj * hub j x = 1)
    (steps : Fin N → Fin n → D → D → E → Matrix V B k)
    (hsteps : ∀ t j y x, pieces (L₀ t j) (U₀ j) (input j (m x))
      (F (σ t) j (o y)) (hub j) y x Letter.C = ∑ k, steps t j y x k)
    (hh : 0 < h) (hold : 0 ≤ old)
    (f : Place ℚ → ℝ) (hf : Gauge.Light f) (hmean : Gauge.mean f ≤ -(1/s)*h) :
    let b := r.cB*Λ*s^6*log s
    let g := r.gap*Λ
    let a := 1/r.uL
    let t := 0.318/s^2
    let y := n*b
    let z := ⌈exp (r.mu*y)⌉₊
    let u := sites (Support.layout a g t)
    let w := Flat.width (fullSites u)
    let J := arrayLayout a g t n N α D δ R C
    let pc := budget n a g t α D δ R
    let U := integral m o A (differences S σ i.val)
    let U' := integral m o A (differences S σ (i.val+1))
    let T := integral m o A (spike S σ i 0)
    let e := algebraMap (𝓞 ℚ) ℚ
    size α ≤ b → size δ ≤ r.lambdaR*g*b → 100 ≤ y →
    z*old ≤ (1/s)*h/4 →
    threshold n N z s b g r.lambdaR * (1 + (size R + size C + size D)) ≤ h →
    (∀ (v : Place ℚ) (y x : Fin n → D),
      v.abv (∏ j, (A i j (y j) (x j) : ℚ)) ≤ exp (Gauge.arch v ((1/s)*h/4))) →
    (∀ (v : Place ℚ) x, v.abv ((e ∘ U) x) ≤ exp (Gauge.arch v old)) →
    (∀ (v : Place ℚ) r c, v.abv (e (S (σ i) 0 r c)) ≤ exp (Gauge.arch v (3*h))) →
    (∀ v : Place ℚ, ∃ l, ∀ r c, v.abv (e (S (σ i) l r c)) ≤ exp (f v)) →
    W.Recovers widthBudget sizeBudget P q (focal J (u 2) (u 0) (u 3) z) (focus z U T) →
    w ≤ widthBudget →
    Nat.card (FocusIdx z (Format n N α D δ R C)) * Nat.card (Fin n → B) ^ 2 ≤ sizeBudget →
    (∀ dec : (Fin n → δ) → Matrix ((Fin n → B) × R) ((Fin n → V) × R) k,
      ∀ G, (G = (fun j l => (differences S σ i.val j l).map q) ∨
            G = (fun j l => (spike S σ i 0 j l).map q)) →
      ∀ w : ↥(kept n (r.d rate n) (r.e rate n) E),
      let p := r.pattern cost hcost w
      W.Cheap (J.prod (Layout.wire (u 0) (u 3) (Fin n → B)))
        (Masks.stepTerm m o L₀ U₀ input (F ∘ σ) hub steps G dec w.val)
        (routed s a g (n*size D) p.active n (size B) (size V) p.loss p.charge pc)) →
    P.real J (e ∘ U) + 1/(z : ℝ) < P.real J (e ∘ U') := by
  intro b g a t y z u w J pc U U' T e hin hout hy hsep htall htr hu hp hsmall hrec hw hsize hterms
  refine priceJump menu activation r hs hΛ hn hm ho hA hS hq (by positivity : 0 ≤ 1/rate)
    hproj hd hr hv σ i hi W hh hold f hf hmean hin hout hy hsep htall htr hu hp hsmall
    hrec hw hsize ?_
  exact arrayTest P W r hs hΛ hn hβ hcap hl hv hcard cost hcost q m o A S σ i
    L₀ U₀ hprod input F hub hi₀ hproj hh₀ hd steps hsteps hy hterms

#print axioms singleJump

end Single

end WittABC.StackPrice
