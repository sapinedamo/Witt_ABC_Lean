import WittABC.TensorTransfer.PriceBounds
import WittABC.TensorTransfer.PricePrefix
import WittABC.TensorTransfer.T2Activation

/-! Transport §13, one position. Apply the activation interface to actual
integral arrays, discharging the two width margins, partial direct sum,
support, all cold stack bounds and the two overhead estimates.
The marked bound, recovery and the common residue test are separate inputs. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open WittABC.TensorTransfer
open NumberField Real
open scoped Classical

set_option maxHeartbeats 3000000

theorem widthAllowance (r : Design) {s Λ : ℝ} (hs : r.smin ≤ s) (hΛ : s^3 ≤ Λ) :
    let u := sites (Support.layout (1/r.uL) (r.gap*Λ) (0.318/s^2))
    dist (u 0) (u 3) ≤ r.gap*Λ + 2 ∧ Flat.width (fullSites u) ≤ r.gap*Λ + 3 := by
  obtain ⟨ha,hg,ht,_⟩ := designGeometry r hs hΛ
  have hR := (widthFormulas ha (show 0 < r.gap*Λ by linarith) (0.318/s^2)).1
  have h₁ : 1/r.uL ≤ 1 := by cases r <;> norm_num [Design.uL]
  have h₂ : r.right ≤ 31 := by cases r <;> norm_num [Design.right,Design.uL]
  have h₃ := (designWidths r hs hΛ).2
  dsimp only
  exact ⟨by linarith only [h₁,hR],by
    linarith only [h₁,hR,h₃,ht,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (0.318/s^2))]⟩

theorem waveCount (r : Design) {y : ℝ} (hy : 100 ≤ y) : 2 ≤ ⌈exp (r.mu*y)⌉₊ := by
  have hy' : 0 < y := by linarith
  have h := exp_lt_exp.mpr (mul_pos r.positive.1 hy')
  rw [exp_zero] at h
  have h' : 1 < ⌈exp (r.mu*y)⌉₊ := by exact_mod_cast h.trans_le (Nat.le_ceil _)
  omega

variable {K k L R C B V α δ D : Type} [Field K] [NumberField K] [Field k] {n N : ℕ}
variable [Fintype R] [Nonempty R] [Fintype C] [Nonempty C]
variable [Fintype D] [Nonempty D] [Finite α] [Nonempty α] [Finite δ] [Nonempty δ]
variable [Fintype V] [Fintype B] [Nonempty B]
variable {m : D → α} {o : D → δ} {A : Fin N → Fin n → Matrix D D ℤ}
variable {S : L → Fin 3 → Matrix R C (𝓞 K)}
variable {β s Λ widthBudget : ℝ} {sizeBudget : ℕ}
variable {proj : Matrix B V k} {F : L → Fin n → δ → Matrix V B k}
variable {q : 𝓞 K →+* k}

theorem priceStep (P : ColdPrice K) (activation : Activation) (r : Design)
    (hs : r.smin ≤ s) (hΛ : s^3 ≤ Λ) (hn : 1 ≤ n)
    (hm : Balanced m) (ho : Balanced o)
    (hA : ∀ i j, (A i j).det ≠ 0) (hS : separate S)
    (hq : Function.Surjective q)
    (hβ : 0 ≤ β) (hproj : ∀ s j d, proj * F s j d = 1)
    (hd : HasDecode β (fun s l => (S s l).map q) 0 proj F)
    (hr : log ((Nat.card R : ℝ)/Nat.card C) ≤ n)
    (hv : size V - size B ≤ r.cv*s^2*log s)
    (σ : Fin N → L) (i : Fin N) (hi : 0 < i.val) (W : UpperPrice k) :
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
    (∀ j : ℕ, 1 ≤ j → j ≤ z →
      P.val (wave J (u 2) j) (markedTensor j (e ∘ U) (e ∘ T)) ≤
        ↑((j : ℝ) * P.real J (e ∘ U') + 300*s*(w+1))) →
    W.Recovers widthBudget sizeBudget P q (focal J (u 2) (u 0) (u 3) z) (focus z U T) →
    w ≤ widthBudget →
    Nat.card (FocusIdx z (Format n N α D δ R C)) * Nat.card (Fin n → B) ^ 2 ≤ sizeBudget →
    HasTest W (u 0) (u 3) (Fin n → B) (Fin n → V) J (q ∘ U) (q ∘ T)
      (pc + dist (u 0) (u 3)*size (Fin n → B) - r.saving*(t^2*y)) →
    P.real J (e ∘ U) + 1/(z : ℝ) < P.real J (e ∘ U') := by
  intro b g a t y z u w J pc U U' T e him hom hy hmark hrec hw hsize htest
  obtain ⟨ha,hg,ht,hsmall⟩ := designGeometry r hs hΛ
  have hg' : 0 < g := by unfold g; linarith
  have hl : 0 ≤ r.lambdaR := by cases r <;> norm_num [Design.lambdaR]
  have hb : 0 ≤ b := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n : (0:ℝ) ≤ n) h.le
    unfold y at hy
    linarith
  have hnn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : Function.Injective e := Subtype.val_injective
  have hbounds := prefixPrices P.toPrice hm ho hA hS hq he hβ hproj hd ha hg' hb hl him hom hr
    (show t^2 ≤ 1 by unfold t; linarith) hsmall σ
  obtain ⟨x,hx,_,hpc⟩ := hbounds.1 i.val hi i.isLt.le
  obtain ⟨x',hx',_,_⟩ := hbounds.1 (i.val+1) (by omega) i.isLt
  obtain ⟨c,hc,hlc,_⟩ := hbounds.2 i
  have hu : P.val J (e ∘ U) = ↑x := hx
  have hu' : P.val J (e ∘ U') = ↑x' := hx'
  have hrx : P.real J (e ∘ U) = x := by unfold FlexPrice.real; rw [hu]; rfl
  have hrx' : P.real J (e ∘ U') = x' := by unfold FlexPrice.real; rw [hu']; rfl
  have hT : (↑(pc - r.loss*(t^2*y)) : WithBot ℝ) ≤ P.val J (e ∘ T) := by
    rw [show P.val J (e ∘ T) = ↑c from hc, WithBot.coe_le_coe]
    have heq : ((1 / (1/r.uL) + r.lambdaR)/4 + 0.001)*(n*t^2*b) = r.loss*(t^2*y) := by
      simp only [Design.loss,one_div,inv_inv,y]
      ring
    rw [← heq]
    exact hlc
  have hw₀ : 0 ≤ w := P.width_nonneg _ (Finset.insert_nonempty ..)
  have hv' : size (Fin n → V) - size (Fin n → B) ≤ r.cv*n*s^2*log s := by
    rw [sizeTuples,sizeTuples]
    linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hw' := widthAllowance r hs hΛ
  have hoh := r.overhead hs hΛ hnn (dist_nonneg (x := u 0) (y := u 3)) hw'.1 hw₀ hw'.2 hv'
  obtain ⟨h3,h4⟩ := designWidths r hs hΛ
  have hs' : 0 < s := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hmin⟩ := r.positive
    linarith
  rw [hrx'] at hmark
  have hgain := activationGain activation r (waveCount r hy) hs' (r.time_bound hs).1 hy rfl
    (show u 0 ∈ fullSites u by simp [fullSites])
    (show u 2 ∈ fullSites u by simp [fullSites])
    (show u 3 ∈ fullSites u by simp [fullSites])
    (partialBonus ha hg' t) ⟨_,rfl⟩ (siteSupport a g t n N α D δ R C)
    hu hu' hT hmark hrec hw hsize htest hpc h3 h4 hw₀ hoh.1.le hoh.2.2.1
  rw [hrx,hrx']
  change (↑(x + 1/(z : ℝ)) : WithBot ℝ) < P.val J (e ∘ U') at hgain
  rw [hu', WithBot.coe_lt_coe] at hgain
  exact hgain

#print axioms widthAllowance
#print axioms waveCount
#print axioms priceStep

end WittABC.StackPrice
