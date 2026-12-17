import WittABC.TensorTransfer.T2Common
import WittABC.TensorTransfer.T2Refine
import OAI.NumberTheory.ABC.Cost.FocusSpec

/-!
# The actual local kernels and masked error tensor
Transport §12, common test. The layout, wire orientation and contraction
follow OpenAI ABC/Cost/RestoreTest.lean at
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0,
Vendor/OpenAI/LICENSE). The signed error expansion here uses two
cutoffs and a hub, with separate row and column transport index types.
-/
noncomputable section
namespace WittABC.TensorTransfer.Masks
open Letter Matrix Finset
open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor
open scoped Kronecker Classical

set_option maxHeartbeats 2400000

variable {𝕜 B V H X Y J D Z W A T : Type} [Field 𝕜] {n : ℕ}
local notation "N " t:max => (Fin n → t)
local notation "Tag" => T × A × N Y × D
local notation "Base" => (N Z × N X × (Tag) × N W)
local notation "Dec" => (N W → Matrix (N B × H) (N V × H) 𝕜)

def layout (a l m z : Plane) : Layout Plane (Base × H) :=
  ((Layout.atom a _).prod
    ((Layout.atom l _).prod ((Layout.atom m _).prod (.atom z _)))).prod (.atom z _)

def feed (f : Fin n → Z → Matrix V B 𝕜)
    (u : Base × H) (p : N B) (v : N V) : 𝕜 :=
  piKronecker (fun i => f i (u.1.1 i)) v p

def readOut (dec : Dec) (u : Base × H) (q : N B) (v : N V) (h : H) : 𝕜 :=
  dec u.1.2.2.2 (q,u.2) (v,h)

theorem feed_at (a l m z : Plane) (f : Fin n → Z → Matrix V B 𝕜) :
    (layout a l m z : Layout Plane (Base × H)).At a (feed f) := by
  intro u v h
  unfold feed
  rw [h.1.1 rfl]

omit [Field 𝕜] in
theorem read_at (a l m z : Plane) (dec : Dec) :
    (layout a l m z : Layout Plane (Base × H)).At z (readOut dec) := by
  intro u v h
  unfold readOut
  rw [h.1.2.2.2 rfl, h.2 rfl]

variable [Fintype V] [Fintype H] [Fintype B] [Fintype D] [Fintype J]
    [DecidableEq B] [DecidableEq D]

def masked (m : X → Z) (l : Y → W) (L : T → Fin n → Matrix Y J 𝕜)
    (U : Fin n → Matrix J X 𝕜) (P : T → A → Matrix H D 𝕜) : Base × H → 𝕜
  | ((α,x,(t,a,y,k),δ),h) =>
    if α = m ∘ x ∧ δ = l ∘ y then
      (∏ j, (L t j * U j) (y j) (x j)) * P t a h k
    else 0

def summand (m : X → Z) (l : Y → W) (L : T → Fin n → Matrix Y J 𝕜)
    (U : Fin n → Matrix J X 𝕜) (f : Fin n → Z → Matrix V B 𝕜)
    (g : T → Fin n → W → Matrix V B 𝕜) (hub : Fin n → J → Matrix V B 𝕜)
    (P : T → A → Matrix H D 𝕜) (dec : Dec) (w : Word n) :
    (Base × H) × N B × N B → 𝕜
  | (((α,x,(t,a,y,k),δ),h),p,q) =>
    if α = m ∘ x ∧ δ = l ∘ y then
      let v := fun i => pieces (L t i) (U i) (f i (α i)) (g t i (δ i)) (hub i) (y i) (x i)
      (dec δ * (piKronecker (fun i => v i (readSlot F (w i))) ⊗ₖ P t a)) (q,h) (p,k)
    else 0

theorem maskedTest {β : ℝ} {d e : ℕ}
    (hcut : ((d+e : ℕ) : ℝ) ≤ β*n)
    (m : X → Z) (l : Y → W)
    (L : T → Fin n → Matrix Y J 𝕜) (U : Fin n → Matrix J X 𝕜)
    (f : Fin n → Z → Matrix V B 𝕜) (g : T → Fin n → W → Matrix V B 𝕜)
    (hub : Fin n → J → Matrix V B 𝕜) {π : Matrix B V 𝕜}
    (hm : ∀ i z, π * f i z = 1) (hp : ∀ t i w, π * g t i w = 1)
    (hh : ∀ i j, π * hub i j = 1)
    (S : T → A → Matrix H D 𝕜) (first : A)
    (hd : Decoder.HasDecode β S first π g) (target : T) :
    ∃ dec : Dec, ∀ P Q : T → A → Matrix H D 𝕜,
      (∀ t a, (∃ j, P t a = S t first - S t j ∧ Q t a = 0) ∨
        (t = target ∧ P t a = S t first ∧ Q t a = S t first)) →
      act (feed f) (readOut dec) (masked m l L U P) -
          tmul (masked m l L U Q) (wire (N B) 𝕜) =
        -(∑ w ∈ survivors n d e, coefficient d e w • summand m l L U f g hub P dec w) := by
  obtain ⟨dec, hdec⟩ := commonTest hcut L U f g hub hm hp hh S first hd target
  refine ⟨dec, ?_⟩
  intro P Q hPQ
  funext ⟨⟨⟨α, x, ⟨t, a, y, k⟩, δ⟩, h⟩, p, q⟩
  simp only [Pi.sub_apply, act, feed, readOut, tmul_apply, masked, summand,
    wire, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply]
  by_cases hmask : α = m ∘ x ∧ δ = l ∘ y
  · simp only [ite_eq_left hmask]
    have hmat := congrArg (fun M => M (q,h) (p,k)) (hdec δ α y x t (P t a) (Q t a) (hPQ t a))
    simp only [Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply] at hmat
    refine Eq.trans ?_ hmat
    rw [smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      mul_sub, Finset.mul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => ?_) ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [kroneckerMap_apply]
      ring
    · rw [kroneckerMap_apply, Matrix.one_apply]
      by_cases hpq : p = q
      · rw [ite_eq_left hpq, ite_eq_left hpq.symm, mul_one, one_mul]
      · rw [ite_eq_right hpq, ite_eq_right (Ne.symm hpq), mul_zero, zero_mul, mul_zero]
  · simp [ite_eq_right hmask]

#print axioms feed_at
#print axioms read_at
#print axioms maskedTest

variable {E : Type} [Fintype E]

def stepTerm (m : X → Z) (l : Y → W) (L : T → Fin n → Matrix Y J 𝕜)
    (U : Fin n → Matrix J X 𝕜) (f : Fin n → Z → Matrix V B 𝕜)
    (g : T → Fin n → W → Matrix V B 𝕜) (hub : Fin n → J → Matrix V B 𝕜)
    (steps : T → Fin n → Y → X → E → Matrix V B 𝕜)
    (P : T → A → Matrix H D 𝕜) (dec : Dec) (q : ChainWord n E) :
    (Base × H) × N B × N B → 𝕜
  | (((α,x,(t,a,y,k),δ),h),p,p') =>
    if α = m ∘ x ∧ δ = l ∘ y then
      let v := fun i => pieces (L t i) (U i) (f i (α i)) (g t i (δ i)) (hub i) (y i) (x i)
      (dec δ * (piKronecker (fun i => refined (v i) (steps t i (y i) (x i)) (q i)) ⊗ₖ
        P t a)) (p',h) (p,k)
    else 0

omit [Fintype B] [Fintype D] [DecidableEq B] [DecidableEq D] in
theorem refineError {d e : ℕ}
    (m : X → Z) (l : Y → W)
    (L : T → Fin n → Matrix Y J 𝕜) (U : Fin n → Matrix J X 𝕜)
    (f : Fin n → Z → Matrix V B 𝕜) (g : T → Fin n → W → Matrix V B 𝕜)
    (hub : Fin n → J → Matrix V B 𝕜)
    (steps : T → Fin n → Y → X → E → Matrix V B 𝕜)
    (hs : ∀ t i y x, pieces (L t i) (U i) (f i (m x))
        (g t i (l y)) (hub i) y x C = ∑ k, steps t i y x k)
    (P : T → A → Matrix H D 𝕜) (dec : Dec) :
    ∑ w ∈ survivors n d e, coefficient d e w • summand m l L U f g hub P dec w =
      ∑ q ∈ kept n d e E, coefficient d e (coarse q) •
        stepTerm m l L U f g hub steps P dec q := by
  funext ⟨⟨⟨α,x,⟨t,a,y,k⟩,δ⟩,h⟩,p,p'⟩
  by_cases hmask : α = m ∘ x ∧ δ = l ∘ y
  · obtain ⟨rfl, rfl⟩ := hmask
    let v := fun i => pieces (L t i) (U i) (f i (m (x i))) (g t i (l (y i)))
        (hub i) (y i) (x i)
    have h₁ := refined_sum d e (tested (dec (l ∘ y)) (P t a)) v
      (fun i => steps t i (y i) (x i)) (fun i => hs t i (y i) (x i))
    have h₂ := congrArg (fun M => M (p',h) (p,k)) h₁
    simp only [Matrix.sum_apply, Matrix.smul_apply] at h₂
    simp only [Finset.sum_apply, Pi.smul_apply, summand, stepTerm,
      and_self, ite_eq_left, Function.comp_apply]
    exact h₂
  · simp [summand, stepTerm, ite_eq_right hmask]

#print axioms refineError
end WittABC.TensorTransfer.Masks
