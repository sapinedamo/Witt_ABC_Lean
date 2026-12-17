import WittABC.TensorTransfer.T2Budget
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Both rank bounds from local factorizations
Transport §11, Lemma cuts. A single position tag is shared among all
channels. The factorization on the input side for a pure common pattern
has no position dependence.
-/
noncomputable section
namespace WittABC.TensorTransfer
open Finset Real Matrix
set_option maxHeartbeats 1600000

variable {n : ℕ} {F X Y I : Type} [Field F] [Fintype X] [Fintype I]

/-- The columns are factored through the product of the channel spaces,
plus one copy of the list index if required. -/
theorem rankProduct (M : Matrix Y X F) (K : Fin n → Type) [∀ j, Fintype (K j)]
    (tag : Y → I)
    (L : Y → ∀ j, K j → F) (U : I → X → ∀ j, K j → F)
    (he : ∀ y x, M y x = ∏ j, ∑ k, L y j k * U (tag y) x j k) :
    M.rank ≤ Fintype.card I * ∏ j, Fintype.card (K j) := by
  classical
  let A : Matrix Y (I × (∀ j, K j)) F :=
    .of fun y p => if p.1 = tag y then ∏ j, L y j (p.2 j) else 0
  let B : Matrix (I × (∀ j, K j)) X F :=
    .of fun p x => ∏ j, U p.1 x j (p.2 j)
  have h : M = A * B := by
    ext y x
    rw [he, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.prod_sum]
    simp [A, B, ite_mul, Finset.prod_mul_distrib]
  rw [h]
  refine (Matrix.rank_mul_le_left A B).trans (A.rank_le_card_width.trans ?_)
  simp [Fintype.card_pi]

theorem rankProductExp (M : Matrix Y X F) (K : Fin n → Type) [∀ j, Fintype (K j)]
    (tag : Y → I)
    (L : Y → ∀ j, K j → F) (U : I → X → ∀ j, K j → F)
    (he : ∀ y x, M y x = ∏ j, ∑ k, L y j k * U (tag y) x j k)
    {u : ℝ} {d : Fin n → ℝ}
    (hu : Fintype.card I ≤ exp u) (hd : ∀ j, Fintype.card (K j) ≤ exp (d j)) :
    M.rank ≤ exp ((∑ j, d j) + u) := by
  have h : (M.rank : ℝ) ≤ (Fintype.card I : ℝ) * ∏ j, (Fintype.card (K j) : ℝ) := by
    exact_mod_cast rankProduct M K tag L U he
  rw [exp_add, exp_sum, mul_comm]
  exact h.trans (mul_le_mul hu
    (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hd j))
    (by positivity) (exp_pos _).le)

namespace Design.Pattern

variable {r : Design} {s b B : ℝ} (p : r.Pattern n s b B)

def slotLoss (j : Fin n) :=
  (if p.word j = 1 then p.step j else 0) +
  (if p.word j = 2 then r.chi*b*B else 0)

def slotH (x lb : ℝ) (j : Fin n) :=
  x + (if p.word j ≠ 0 then lb else 0) - p.slotLoss j

def slotV (j : Fin n) := 1.57*s^2*p.slotLoss j

theorem sumLoss : ∑ j, p.slotLoss j = p.loss := by
  unfold slotLoss loss totalLoss commonLoss occurrences
  rw [Finset.sum_add_distrib, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : p.word j = 2 <;> simp [hj]

theorem sumH (x lb : ℝ) :
    ∑ j, p.slotH x lb j = n*x + p.active*lb - p.loss := by
  unfold slotH
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sumLoss]
  rw [← Finset.sum_filter]
  simp [active, exceptional]

theorem sumV : ∑ j, p.slotV j = 1.57*s^2*p.loss := by
  unfold slotV
  rw [← Finset.mul_sum, sumLoss]

theorem horizontalRank (M : Matrix Y X F) (K : Fin n → Type) [∀ j, Fintype (K j)]
    (tag : Y → I) (L : Y → ∀ j, K j → F) (U : I → X → ∀ j, K j → F)
    (he : ∀ y x, M y x = ∏ j, ∑ k, L y j k * U (tag y) x j k)
    {x lb : ℝ} (hu : Fintype.card I ≤ exp p.charge)
    (hd : ∀ j, Fintype.card (K j) ≤ exp (p.slotH x lb j)) :
    M.rank ≤ exp (horizontal (n*x) p.active lb p.loss p.charge) := by
  unfold horizontal
  rw [← p.sumH]
  exact rankProductExp M K tag L U he hu hd

theorem verticalRank (M : Matrix Y X F) (K : Fin n → Type) [∀ j, Fintype (K j)]
    (tag : Y → I) (L : Y → ∀ j, K j → F) (U : I → X → ∀ j, K j → F)
    (he : ∀ y x, M y x = ∏ j, ∑ k, L y j k * U (tag y) x j k)
    (hu : Fintype.card I ≤ exp p.charge)
    (hd : ∀ j, Fintype.card (K j) ≤ exp (p.slotV j)) :
    M.rank ≤ exp (vertical s p.loss p.charge) := by
  unfold vertical
  rw [← p.sumV]
  exact rankProductExp M K tag L U he hu hd

#print axioms sumLoss
#print axioms sumH
#print axioms sumV
#print axioms horizontalRank
#print axioms verticalRank
end Design.Pattern
#print axioms rankProduct
#print axioms rankProductExp
end WittABC.TensorTransfer
