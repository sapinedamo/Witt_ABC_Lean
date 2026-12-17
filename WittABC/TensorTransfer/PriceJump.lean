import WittABC.TensorTransfer.PriceStep
import WittABC.TensorTransfer.PriceFees

/-! Transport §13. Apply the menu and the activation with the same cold
price, the prescribed list, one residue prime and one upper price. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.HeightPrice (Menu)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open WittABC.TensorTransfer
open NumberField Real
open scoped Classical

set_option maxHeartbeats 3300000

variable {K k L R C B V α δ D : Type} [Field K] [NumberField K] [Field k] {n N : ℕ}
variable [Fintype R] [Nonempty R] [Fintype C] [Nonempty C]
variable [Fintype D] [Nonempty D] [Finite α] [Nonempty α] [Finite δ] [Nonempty δ]
variable [Fintype V] [Fintype B] [Nonempty B]
variable {m : D → α} {o : D → δ} {A : Fin N → Fin n → Matrix D D ℤ}
variable {S : L → Fin 3 → Matrix R C (𝓞 K)}
variable {β s Λ widthBudget h old : ℝ} {sizeBudget : ℕ}
variable {proj : Matrix B V k} {F : L → Fin n → δ → Matrix V B k}
variable {q : 𝓞 K →+* k}

theorem priceJump {P : ColdPrice K} (menu : Menu P) (activation : Activation) (r : Design)
    (hs : r.smin ≤ s) (hΛ : s^3 ≤ Λ) (hn : 1 ≤ n)
    (hm : Balanced m) (ho : Balanced o)
    (hA : ∀ i j, (A i j).det ≠ 0) (hS : separate S)
    (hq : Function.Surjective q)
    (hβ : 0 ≤ β) (hproj : ∀ s j d, proj * F s j d = 1)
    (hd : HasDecode β (fun s l => (S s l).map q) 0 proj F)
    (hr : log ((Nat.card R : ℝ)/Nat.card C) ≤ n)
    (hv : size V - size B ≤ r.cv*s^2*log s)
    (σ : Fin N → L) (i : Fin N) (hi : 0 < i.val) (W : UpperPrice k)
    (hh : 0 < h) (hold : 0 ≤ old)
    (f : Place K → ℝ) (hf : Gauge.Light f) (hmean : Gauge.mean f ≤ -(1/s)*h) :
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
    let e := algebraMap (𝓞 K) K
    size α ≤ b → size δ ≤ r.lambdaR*g*b → 100 ≤ y →
    z*old ≤ (1/s)*h/4 →
    threshold n N z s b g r.lambdaR * (1 + (size R + size C + size D)) ≤ h →
    (∀ (v : Place K) (y x : Fin n → D),
      v.abv (∏ j, (A i j (y j) (x j) : K)) ≤ exp (Gauge.arch v ((1/s)*h/4))) →
    (∀ (v : Place K) x, v.abv ((e ∘ U) x) ≤ exp (Gauge.arch v old)) →
    (∀ (v : Place K) r c, v.abv (e (S (σ i) 0 r c)) ≤ exp (Gauge.arch v (3*h))) →
    (∀ v : Place K, ∃ l, ∀ r c, v.abv (e (S (σ i) l r c)) ≤ exp (f v)) →
    W.Recovers widthBudget sizeBudget P q (focal J (u 2) (u 0) (u 3) z) (focus z U T) →
    w ≤ widthBudget →
    Nat.card (FocusIdx z (Format n N α D δ R C)) * Nat.card (Fin n → B) ^ 2 ≤ sizeBudget →
    HasTest W (u 0) (u 3) (Fin n → B) (Fin n → V) J (q ∘ U) (q ∘ T)
      (pc + dist (u 0) (u 3)*size (Fin n → B) - r.saving*(t^2*y)) →
    P.real J (e ∘ U) + 1/(z : ℝ) < P.real J (e ∘ U') := by
  intro b g a t y z u w J pc U U' T e hin hout hy hsep htall htr hu hp hsmall hrec hw hsize htest
  refine priceStep P activation r hs hΛ hn hm ho hA hS hq hβ hproj hd hr hv σ i hi W
    hin hout hy ?_ hrec hw hsize htest
  intro j hj hjz
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hmin⟩ := r.positive
  have hs' : 3 ≤ s := by linarith
  have hN : 1 ≤ N := by omega
  have hsep' := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjz) hold).trans hsep
  have hsz := markedSize α D δ R C hn hN hs' hj hjz hin hout htall
  exact markedMenu P m o A σ i S menu a g t j (by linarith) hh hold hsep' hsz
    htr hu hp f hf hmean hsmall

#print axioms priceJump

end WittABC.StackPrice
