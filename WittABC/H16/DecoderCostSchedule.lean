import WittABC.H16.DecoderCostRates

/-! Common grid, rounding and individual legs on the actual H16 scale.
Produces all rank, splitting and saving data used by the assembly.
The horizontal leakage of a grid move, the counts of its endpoint
sections and the relative rank of each final move remain explicit. -/
noncomputable section
namespace WittABC.H16.DecoderCost
open Finset Matrix Real
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.MatrixApprox
open WittABC.TensorTransfer WittABC.StackPrice
open scoped Classical
set_option maxHeartbeats 620000


open WittABC.Transport (workB)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC.Transport (discrepancy)
local notation "s₁₆" => (len : ℝ)
local notation "B₁₆" => workB len 2.754
local notation "H₁₆" => (decoderKappa*B₁₆)

variable {k D B V : Type} [Field k] [Fintype D] [Fintype B] [Fintype V]

omit [Field k] in
theorem countLabels {a : ℕ} (o : D → Fin a) (F : Fin a → Matrix V B k) :
    Fintype.card (Set.range (F ∘ o)) ≤ a := by
  refine le_trans ?_ (Fintype.card_fin a).le
  refine Fintype.card_le_of_injective
    (fun z : Set.range (F ∘ o) => o (Classical.choose z.property)) ?_
  intro x y h
  apply Subtype.ext
  exact (Classical.choose_spec x.property).symm.trans
    ((congrArg F h).trans (Classical.choose_spec y.property))

def loss (ℓ : ℕ) (A : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < ℓ then 0.4875*A i else H₁₆

theorem schedule {n N : ℕ} (ℓ : ℕ) (A : ℕ → ℝ)
    (hfirst : A 0 = decoderFirst)
    (hnext : ∀ i < ℓ, A (i+1) = A i * (1 + 1/(1000*s₁₆)))
    (hend : A ℓ ≤ 2.055*decoderKappa*B₁₆)
    (T : Fin n → ℕ → Matrix D D k) (f : Fin n → ℕ → D → Matrix V B k)
    (o : D → Fin (decoderHub (A ℓ)))
    (hub : Fin n → Fin (decoderHub (A ℓ)) → Matrix V B k)
    (hhub : ∀ j, f j (ℓ+1) = hub j ∘ o)
    (hs₀ : ∀ j i, i ≤ ℓ → (Nat.card (Set.range (f j i)):ℝ) ≤
      exp (0.76*s₁₆^2*A i))
    (hr : ∀ j i, i < ℓ →
      ((discrepancy (f j i) (f j (i+1)) (T j i)).rank : ℝ) ≤
        (Fintype.card D:ℝ) * Fintype.card B * exp (-(0.488*A i)))
    (hrnd : ∀ j, ((discrepancy (f j ℓ) (f j (ℓ+1)) (T j ℓ)).rank : ℝ) ≤
      (Fintype.card D:ℝ) * Fintype.card B * exp (-H₁₆))
    (L : Fin N → Fin n → Matrix D D k)
    (F : Fin N → Fin n → Fin (decoderHub (A ℓ)) → Matrix V B k)
    (hind : ∀ t j, ((discrepancy (hub j ∘ o) (F t j ∘ o) (L t j)).rank : ℝ) ≤
      (Fintype.card D:ℝ) * Fintype.card B * exp (-H₁₆)) :
    ∃ common : Fin n → Fin (ℓ+1) → D → D → Matrix V B k,
      (∀ e : Fin (ℓ+1), B₁₆ / (1.57*s₁₆^2) ≤ loss ℓ A e.val) ∧
      (∀ j y x, ∑ e, common j e y x =
        travel (T j) (ℓ+1) y x • (f j 0 x - hub j (o y))) ∧
      (∀ j (e : Fin (ℓ+1)), Cuts D s₁₆ (loss ℓ A e.val) (common j e)) ∧
      (∀ t j, Cuts D s₁₆ H₁₆ (delta (L t j) (hub j ∘ o) (F t j ∘ o))) := by
  have hs (j i) (hi : i ≤ ℓ) : (Fintype.card (Set.range (f j i)):ℝ) ≤ exp (0.76*s₁₆^2*A i) := by
    rw [← Nat.card_eq_fintype_card]
    exact hs₀ j i hi
  have h₀ : 0 ≤ decoderFirst := (show 0 ≤ s₁₆^4 by positivity).trans decoder_first_lower
  have hm (i : ℕ) (hi : i ≤ ℓ) : decoderFirst ≤ A i := by
    induction i with
    | zero => exact hfirst.ge
    | succ i ih =>
      have h := ih (by omega)
      rw [hnext i (by omega)]
      exact h.trans (le_mul_of_one_le_right (h₀.trans h)
        (le_add_of_nonneg_right (by positivity)))
  have ha := h₀.trans (hm ℓ le_rfl)
  have hh (j : Fin n) : Fintype.card (Set.range (f j ℓ)) ≤ decoderHub (A ℓ) := by
    have hk : 0 ≤ H₁₆ := by linarith only [ha,hend]
    rw [← Nat.cast_le (α:=ℝ)]
    apply (hs j ℓ le_rfl).trans
    unfold decoderHub
    apply le_trans _ (Nat.le_ceil _)
    rw [Real.exp_le_exp]
    linarith
  have hc (j : Fin n) (i : ℕ) (hi : i < ℓ+1) :
      Cuts D s₁₆ (loss ℓ A i) (delta (T j i) (f j i) (f j (i+1))) := by
    unfold loss
    split
    next h =>
      refine gridCuts (hm i h.le) _ _ _ (hr j i h) ?_ ?_
      · apply (hs j i h.le).trans
        rw [Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (h₀.trans (hm i h.le))
          (le_add_of_nonneg_right (by positivity))) (by positivity)
      · simpa only [hnext i h] using hs j (i+1) h
    next h =>
      have he : i = ℓ := by omega
      subst i
      refine hubCuts ha hend _ _ _ (hrnd j) (hh j) ?_
      rw [hhub]
      exact countLabels _ _
  choose common he hcom using fun j => splitPath (T j) (f j) (loss ℓ A) (ℓ+1) (hc j)
  refine ⟨common,?_,?_,hcom,?_⟩
  · intro e
    unfold loss
    split
    next h => exact (gridSavings (hm e.val h.le)).1
    next => exact (hubSavings ha hend).1
  · intro j y x
    rw [he j y x, hhub]
    rfl
  · intro t j
    exact hubCuts ha hend _ _ _ (hind t j) (countLabels _ _) (countLabels _ _)

#print axioms schedule
end WittABC.H16.DecoderCost
