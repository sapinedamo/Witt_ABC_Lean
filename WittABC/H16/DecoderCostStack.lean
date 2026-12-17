import WittABC.TensorTransfer.T2Routing
import WittABC.TensorTransfer.PriceArray
import WittABC.Transport.Iteration
import OAI.NumberTheory.ABC.Cost.TailStackRank

/-! Transport §11, Lemma on the two cuts. Shared position tags are charged
at most once. The stack diagonalization below adapts OpenAI's private
rank_vcat proof in ABC/Cost/TailStackRank.lean (Apache-2.0,
Vendor/OpenAI/LICENSE, 0a7d702ba75db81ba09de7600adeefcd637588c1).
The common case pays no list charge, even on inactive channels. -/
noncomputable section
namespace WittABC.H16.DecoderCost
open Finset Matrix Real
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.MatrixApprox
open WittABC.TensorTransfer WittABC.StackPrice
open scoped Classical
set_option maxHeartbeats 2200000

variable {k X Y E : Type} [Field k] {n N : ℕ}
variable [Fintype X] [Fintype Y]

theorem stack_rank (A : Fin N → Matrix Y X k) {r : ℝ}
    (h : ∀ t, LowRank r (A t)) : LowRank (N * r) (vcat A) := by
  let D : Matrix (X × Fin N) X k := .of fun p x => if p.1 = x then 1 else 0
  have he : vcat A = (Matrix.blockDiagonal A * D).submatrix Prod.swap id := by
    ext ⟨t,y⟩ x
    simp [vcat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, D]
  rw [he]
  simpa only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin] using
    ((LowRank.blockDiagonal (r := fun _ => r) h).mul_right D).submatrix Prod.swap id

theorem stack_product (q : ChainWord n E) (d : Fin n → ℝ)
    (A : Fin N → Fin n → Matrix Y X k)
    (common : ∀ j, q j ≠ some none → LowRank (exp (d j)) (vcat fun t => A t j))
    (individual : ∀ t j, q j = some none → LowRank (exp (d j)) (A t j)) :
    LowRank (exp ((∑ j, d j) + Design.listCharge N (coarse q)))
      (vcat fun t => piKronecker (A t)) := by
  unfold Design.listCharge
  split
  next hz =>
    have hc (j : Fin n) : LowRank (exp (d j)) (vcat fun t => A t j) := by
      refine common j fun hj => ?_
      have hpos : 0 < occurrences (coarse q) 2 := by
        refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_univ _,?_⟩
        simp [coarse,hj,color]
      omega
    rw [add_zero, exp_sum]
    have he : (vcat fun t => piKronecker (A t)) =
        (piKronecker fun j => vcat fun t => A t j).submatrix
          (fun p j => (p.1,p.2 j)) id := rfl
    rw [he]
    exact (LowRank.piKronecker hc).submatrix _ _
  next _ =>
    have h (t : Fin N) (j : Fin n) : LowRank (exp (d j)) (A t j) := by
      by_cases hj : q j = some none
      · exact individual t j hj
      · exact (common j hj).submatrix (fun y => (t,y)) id
    rw [exp_add, exp_sum, mul_comm]
    exact (stack_rank _ (fun t => LowRank.piKronecker (h t))).mono
      (mul_le_mul_of_nonneg_right (Real.le_exp_log _) (by positivity))

#print axioms stack_product
end WittABC.H16.DecoderCost
