import WittABC.TensorTransfer.PriceResidue
import WittABC.TensorTransfer.PriceStep
import WittABC.TensorTransfer.T2Full

/-! Transport §12. Instantiate the common signed test on reductions
of the very same prefix and spike from §13. Repeated labels use a pullback
of the decoder. The remaining tensor cost assumption is per retained
pattern, before the summation. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open WittABC.TensorTransfer
open Real
open scoped Classical

set_option maxHeartbeats 4200000

variable {O k L R C B V α D δ J E : Type} [CommRing O] [Field k] {n N : ℕ}
variable [Fintype R] [Fintype C] [Fintype D] [Fintype α] [Fintype δ]
variable [Fintype B] [Fintype V] [Fintype J] [Fintype E]

theorem arrayTest (H : ColdPrice ℚ) (W : UpperPrice k) (r : Design)
    {s Λ b : ℝ} (hs : r.smin ≤ s) (hΛ : s^3 ≤ Λ) (hn : 1 ≤ n)
    (hb : 0 < b) (hc : b/s^2 ≤ r.cap)
    (hl : size B ≤ size V) (hv : size V - size B ≤ r.cv*s^2*log s)
    (hcard : (Fintype.card E : ℝ) ≤ s^3+2)
    (cost : Fin n → E → ℝ)
    (hcost : ∀ i j, (r.cB*Λ*s^6*log s)/(1.57*s^2) ≤ cost i j)
    (q : O →+* k) (m : D → α) (o : D → δ)
    (A : Fin N → Fin n → Matrix D D ℤ) (S : L → Fin 3 → Matrix R C O)
    (σ : Fin N → L) (i : Fin N)
    (L₀ : Fin N → Fin n → Matrix D J k) (U : Fin n → Matrix J D k)
    (hA : ∀ i j, (A i j).map (Int.castRingHom k) = L₀ i j * U j)
    (f : Fin n → α → Matrix V B k) (g : L → Fin n → δ → Matrix V B k)
    (hub : Fin n → J → Matrix V B k) {proj : Matrix B V k}
    (hm : ∀ i z, proj * f i z = 1) (hp : ∀ t i w, proj * g t i w = 1)
    (hh : ∀ i j, proj * hub i j = 1)
    (hd : HasDecode (1/b) (fun l j => (S l j).map q) 0 proj g)
    (steps : Fin N → Fin n → D → D → E → Matrix V B k)
    (hsteps : ∀ t i y x, pieces (L₀ t i) (U i) (f i (m x))
      (g (σ t) i (o y)) (hub i) y x Letter.C = ∑ k, steps t i y x k) :
    let b₀ := r.cB*Λ*s^6*log s
    let a := 1/r.uL
    let g₀ := r.gap*Λ
    let t := 0.318/s^2
    let u := sites (Support.layout a g₀ t)
    let layout := arrayLayout a g₀ t n N α D δ R C
    let pc := budget n a g₀ t α D δ R
    let P := fun j l => (differences S σ i.val j l).map q
    let Q := fun j l => (spike S σ i 0 j l).map q
    100 ≤ n*b₀ →
    (∀ dec : (Fin n → δ) → Matrix ((Fin n → B) × R) ((Fin n → V) × R) k,
      ∀ G, (G = P ∨ G = Q) →
      ∀ w : ↥(kept n (r.d b n) (r.e b n) E),
      let p := r.pattern cost hcost w
      W.Cheap (layout.prod (Layout.wire (u 0) (u 3) (Fin n → B)))
        (Masks.stepTerm m o L₀ U f (g ∘ σ) hub steps G dec w.val)
        (routed s a g₀ (n*size D) p.active n (size B) (size V) p.loss p.charge pc)) →
    HasTest W (u 0) (u 3) (Fin n → B) (Fin n → V) layout
      (q ∘ integral m o A (differences S σ i.val)) (q ∘ integral m o A (spike S σ i 0))
      (pc + dist (u 0) (u 3)*size (Fin n → B) - r.saving*(t^2*(n*b₀))) := by
  intro b₀ a g₀ t u layout pc P Q hy hterms
  have hw : 0 ≤ Flat.width (fullSites u) := H.width_nonneg _ (Finset.insert_nonempty ..)
  have hnn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb₀ : 0 < b₀ := by
    by_contra! h
    linarith only [hy,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n : (0:ℝ) ≤ n) h]
  obtain ⟨ha,hg,_,_⟩ := designGeometry r hs hΛ
  have hR : dist (u 0) (u 3) = 1+a+g₀ := by
    have h := (widthFormulas ha (show 0 < g₀ by unfold g₀; linarith) t).1
    rw [add_comm (1:ℝ) a]
    exact h
  have hw' := widthAllowance r hs hΛ
  have hv' : n*size V - n*size B ≤ r.cv*n*s^2*log s := by
    linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hoh := r.overhead hs hΛ hnn (dist_nonneg (x := u 0) (y := u 3)) hw'.1 hw hw'.2 hv'
  have hvol := hoh.1.le
  rw [hR] at hvol
  have hL : (layout.prod (Layout.wire (u 0) (u 3) (Fin n → B))).supp ⊆ fullSites u :=
    (Layout.supp_prod _ _).trans (Set.union_subset (siteSupport a g₀ t n N α D δ R C)
      (FocusIdx.wire_supp (by simp [fullSites]) (by simp [fullSites])))
  obtain ⟨hP,hQ⟩ := testBlocks q S σ i
  rw [maskReduction q m o A _ L₀ U hA, maskReduction q m o A _ L₀ U hA, hR,sizeTuples]
  exact Masks.fullTest r W (u 0) (u 1) (u 2) (u 3) (sites := fullSites u)
    (xD := n*size D) (pc := pc) (g₀ := g₀) (a := a) (Finset.insert_nonempty ..)
    hL hs hb hc hb₀ hy ha.le hl hvol hoh.2.2.2.le hw hoh.2.1.le hcard cost hcost
    m o L₀ U f (g ∘ σ) hub hm (fun j => hp (σ j)) hh _ 0 (decoderPull hd σ) i
    steps hsteps P Q hP hQ hterms

#print axioms arrayTest

end WittABC.StackPrice
