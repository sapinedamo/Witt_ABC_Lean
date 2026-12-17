import WittABC.H16.DecoderCostStack
import OAI.NumberTheory.ABC.Transport.Core

/-! The horizontal and vertical local matrices of Transport §11. A change
of transport indices acts on the vertical cut by left multiplication.
Thus no extra packet dimension is incurred by a hub or a shared word. -/
noncomputable section
namespace WittABC.H16.DecoderCost
open Finset Matrix Real
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.MatrixApprox
open WittABC.TensorTransfer WittABC.StackPrice
open scoped Classical
set_option maxHeartbeats 2200000

open scoped Kronecker
variable {k X Y I B V A C D E α δ : Type} [Field k] {n N : ℕ}
variable [Fintype X] [Fintype Y] [Fintype I] [Fintype B] [Fintype V]

def hor (d : Y → X → Matrix V B k) : Matrix (Y × V) (X × B) k :=
  .of fun r c => d r.1 c.1 r.2 c.2

def vert (d : Y → X → Matrix V B k) : Matrix (X × Y) (B × V) k :=
  .of fun r c => d r.2 r.1 c.2 c.1

def push (A : Matrix Y I k) (d : I → X → Matrix V B k) (y : Y) (x : X) :
    Matrix V B k := ∑ i, A y i • d i x

def pull (d : Y → I → Matrix V B k) (U : Matrix I X k) (y : Y) (x : X) :
    Matrix V B k := ∑ i, U i x • d y i

omit [Fintype Y] in
theorem push_hor (A : Matrix Y I k) {d : I → X → Matrix V B k} {r : ℝ}
    (h : LowRank r (hor d)) : LowRank r (hor (push A d)) := by
  have he : hor (push A d) = (A ⊗ₖ (1 : Matrix V V k)) * hor d := by
    ext ⟨y,v⟩ ⟨x,b⟩
    simp [hor, push, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply,
      Matrix.one_apply, mul_ite, ite_mul]
  rw [he]
  exact h.mul_left _

omit [Fintype Y] in
theorem push_vert (A : Matrix Y I k) {d : I → X → Matrix V B k} {r : ℝ}
    (h : LowRank r (vert d)) : LowRank r (vert (push A d)) := by
  have he : vert (push A d) = ((1 : Matrix X X k) ⊗ₖ A) * vert d := by
    ext ⟨x,y⟩ ⟨b,v⟩
    simp [vert, push, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply,
      Matrix.one_apply, ite_mul]
  rw [he]
  exact h.mul_left _

omit [Fintype Y] [Fintype V] in
theorem pull_hor (U : Matrix I X k) {d : Y → I → Matrix V B k} {r : ℝ}
    (h : LowRank r (hor d)) : LowRank r (hor (pull d U)) := by
  have he : hor (pull d U) = hor d * (U ⊗ₖ (1 : Matrix B B k)) := by
    ext ⟨y,v⟩ ⟨x,b⟩
    simp [hor, pull, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply,
      Matrix.one_apply, mul_ite, mul_comm]
  rw [he]
  exact h.mul_right _

omit [Fintype X] in
theorem pull_vert (U : Matrix I X k) {d : Y → I → Matrix V B k} {r : ℝ}
    (h : LowRank r (vert d)) : LowRank r (vert (pull d U)) := by
  have he : vert (pull d U) = (Uᵀ ⊗ₖ (1 : Matrix Y Y k)) * vert d := by
    ext ⟨x,y⟩ ⟨b,v⟩
    simp [vert, pull, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply,
      Matrix.one_apply, mul_ite, ite_mul]
  rw [he]
  exact h.mul_left _

def delta (T : Matrix Y X k) (f : X → Matrix V B k) (g : Y → Matrix V B k)
    (y : Y) (x : X) := T y x • (f x - g y)

omit [Fintype X] [Fintype B] [Fintype V] in
theorem hor_delta (T : Matrix X X k) (f g : X → Matrix V B k) :
    hor (delta T f g) = OAI.NumberTheory.ABC.Transport.discrepancy f g T := rfl

omit [Fintype X] [Fintype Y] in
theorem vert_delta [Fintype A] [Fintype C]
    (T : Matrix Y X k) (m : X → A) (o : Y → C)
    (f : A → Matrix V B k) (g : C → Matrix V B k) :
    LowRank ((Fintype.card A : ℝ) + Fintype.card C)
      (vert (delta T (f ∘ m) (g ∘ o))) := by
  let L : Matrix (X × Y) (A ⊕ C) k := .of fun p l =>
    Sum.elim (fun a => if m p.1 = a then T p.2 p.1 else 0)
      (fun c => if o p.2 = c then -T p.2 p.1 else 0) l
  let R : Matrix (A ⊕ C) (B × V) k :=
    .of fun l p => Sum.elim f g l p.2 p.1
  have he : vert (delta T (f ∘ m) (g ∘ o)) = L * R := by
    ext ⟨x,y⟩ ⟨b,v⟩
    simp [L, R, vert, delta, Matrix.mul_apply, Fintype.sum_sum_type, ite_mul,
      mul_add, sub_eq_add_neg]
  rw [he]
  simpa only [Fintype.card_sum, Nat.cast_add] using LowRank.mul L R

variable (m : D → α) (o : D → δ)
  (left : Fin N → Fin n → Matrix D I k) (right : Fin n → Matrix I D k)
  (input : Fin n → α → Matrix V B k) (F : Fin N → Fin n → δ → Matrix V B k)
  (hub : Fin n → I → Matrix V B k) (common : Fin n → E → I → D → Matrix V B k)

def chain (t : Fin N) (j : Fin n) (y x : D) (e : E) :=
  push (left t j) (common j e) y x

omit [Fintype B] [Fintype V] in
theorem splitChain [Fintype E]
    (split : ∀ j i x, ∑ e, common j e i x =
        right j i x • (input j (m x) - hub j i)) (t : Fin N) (j : Fin n) (y x : D) :
    pieces (left t j) (right j) (input j (m x)) (F t j (o y)) (hub j) y x Letter.C =
      ∑ e, chain left common t j y x e := by
  simp only [pieces, chain, push]
  rw [Finset.sum_comm]
  simp_rw [mul_smul, ← split j _ x, Finset.smul_sum]

/-- A pair of one-channel rank bounds. The first bound is relative to
the full transport width times the packet dimension. -/
def Cuts (D : Type) (s loss : ℝ) (d : Y → X → Matrix V B k) : Prop :=
  LowRank (exp (size D + size B - loss)) (hor d) ∧
  LowRank (exp (1.57*s^2*loss)) (vert d)

omit [Fintype Y] in
theorem cuts_transport {s loss : ℝ}
    (L : Matrix Y I k) (U : Matrix I X k) {d : I → I → Matrix V B k}
    (h : Cuts D s loss d) : Cuts D s loss (push L (pull d U)) :=
  ⟨push_hor L (pull_hor U h.1), push_vert L (pull_vert U h.2)⟩

omit [Fintype Y] in
theorem cuts_delta [Fintype A] [Fintype C] {s loss : ℝ}
    (T : Matrix X X k) (m₀ : X → A) (o₀ : X → C)
    (f : A → Matrix V B k) (g : C → Matrix V B k)
    (hr : ((OAI.NumberTheory.ABC.Transport.discrepancy (f ∘ m₀) (g ∘ o₀) T).rank : ℝ)
      ≤ exp (size D + size B - loss))
    (hc : (Fintype.card A : ℝ) + Fintype.card C ≤ exp (1.57*s^2*loss)) :
    Cuts D s loss (delta T (f ∘ m₀) (g ∘ o₀)) :=
  ⟨by rw [hor_delta]; exact hr, (vert_delta T m₀ o₀ f g).mono hc⟩

#print axioms cuts_delta
#print axioms splitChain
#print axioms vert_delta
end WittABC.H16.DecoderCost
