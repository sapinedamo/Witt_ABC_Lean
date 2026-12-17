import WittABC.H16.DecoderCostPath
import WittABC.H16.DecoderBudgetSchedule

/-! Transport §9, common and individual savings. This uses the concrete
H16 scale, first grid level and rounded hub. The support bounds count
only section values, without counting repetitions in the full tuples. -/
noncomputable section
namespace WittABC.H16.DecoderCost
open Finset Matrix Real
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.MatrixApprox
open WittABC.TensorTransfer WittABC.StackPrice
open scoped Classical
set_option maxHeartbeats 460000


open WittABC.Transport (workB work_bounds)
open OAI.NumberTheory.ExtendedRiemannHypothesis
local notation "s₁₆" => (len : ℝ)
local notation "B₁₆" => workB len 2.754

theorem gridSavings {A : ℝ} (ha : decoderFirst ≤ A) :
    B₁₆ / (1.57*s₁₆^2) ≤ 0.4875*A ∧
    2 * exp (0.76*s₁₆^2*(A*(1 + 1/(1000*s₁₆)))) ≤ exp (1.57*s₁₆^2*(0.4875*A)) := by
  have hs : 1000 ≤ s₁₆ := by linarith [decoder_scale.1]
  have h₁ : 1 ≤ A :=
    (one_le_pow₀ (show 1 ≤ s₁₆ by linarith)).trans (decoder_first_lower.trans ha)
  have h₂ : 1000000 ≤ s₁₆^2*A :=
    (show 1000000 ≤ s₁₆^2 by nlinarith).trans (le_mul_of_one_le_right (by positivity) h₁)
  have h₃ : 1 + 1/(1000*s₁₆) ≤ 1.001 := by
    apply add_le_of_le_sub_left
    rw [div_le_iff₀ (by positivity)]
    linarith
  constructor
  · unfold decoderFirst at ha
    rw [div_le_iff₀ (by positivity)] at ha ⊢
    linarith only [ha,h₂]
  · have h := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ s₁₆^2*A by positivity)
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num), ← Real.exp_add, Real.exp_le_exp]
    linarith only [h, h₂, Real.log_two_lt_d9]

theorem hubSavings {A : ℝ} (ha : 0 ≤ A) (hu : A ≤ 2.055*decoderKappa*B₁₆) :
    B₁₆ / (1.57*s₁₆^2) ≤ decoderKappa*B₁₆ ∧
    2 * (decoderHub A : ℝ) ≤ exp (1.57*s₁₆^2*(decoderKappa*B₁₆)) := by
  have hs : 1000 ≤ s₁₆ := by linarith [decoder_scale.1]
  have hb : 1 ≤ B₁₆ := by
    have h := (work_bounds (s:=len) (β:=2.754) (by have := len_ge; omega) (by norm_num)).2.1
    linarith
  have hk : 1 ≤ decoderKappa := by
    have hχ : 1 ≤ (WittABC.Transport.regime len).chi := by
      cases WittABC.Transport.regime len <;> norm_num [TensorTransfer.Design.chi]
    unfold decoderKappa WittABC.Transport.bStar
    exact one_le_mul_of_one_le_of_one_le hχ (one_le_mul_of_one_le_of_one_le
      (by linarith) (by linarith [log_nonneg (show 1 ≤ s₁₆ by linarith)]))
  have ht := one_le_mul_of_one_le_of_one_le hk hb
  have h₂ : 1000000 ≤ s₁₆^2*(decoderKappa*B₁₆) :=
    (show 1000000 ≤ s₁₆^2 by nlinarith).trans (le_mul_of_one_le_right (by positivity) ht)
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have hb' : B₁₆ ≤ decoderKappa*B₁₆ := le_mul_of_one_le_left (by linarith) hk
    have hh := le_mul_of_one_le_left (show 0 ≤ decoderKappa*B₁₆ by linarith)
      (show 1 ≤ s₁₆^2 by nlinarith)
    linarith only [hb',hh,h₂]
  · have hr : log (decoderHub A) ≤ 0.76*s₁₆^2*A + decoderKappa*B₁₆ + 5 + 1 :=
      (TensorTransfer.rounded_rate (y:=0.76*s₁₆^2*A + decoderKappa*B₁₆ + 5)
        (by positivity)).2
    apply (mul_le_mul_of_nonneg_left (Real.le_exp_log (decoderHub A : ℝ))
      (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [← Real.exp_log (show (0:ℝ) < 2 by norm_num), ← Real.exp_add, Real.exp_le_exp]
    have h₃ := mul_le_mul_of_nonneg_right (show 1000000 ≤ s₁₆^2 by nlinarith)
      (show 0 ≤ decoderKappa*B₁₆ by linarith)
    linarith only [hr,h₃,ht,Real.log_two_lt_d9,
      mul_le_mul_of_nonneg_left hu (show 0 ≤ s₁₆^2 by positivity)]

variable {k D B V : Type} [Field k] [Fintype D] [Fintype B] [Fintype V]

theorem rangeCuts {loss : ℝ} (T : Matrix D D k) (f g : D → Matrix V B k)
    (hr : ((OAI.NumberTheory.ABC.Transport.discrepancy f g T).rank : ℝ)
      ≤ (Fintype.card D:ℝ) * Fintype.card B * exp (-loss))
    (hc : (Fintype.card (Set.range f) : ℝ) + Fintype.card (Set.range g) ≤
      exp (1.57*s₁₆^2*loss)) :
    Cuts D s₁₆ loss (delta T f g) := by
  refine cuts_delta T (Set.rangeFactorization f) (Set.rangeFactorization g)
    Subtype.val Subtype.val (hr.trans ?_) hc
  rw [sub_eq_add_neg, exp_add, exp_add,size,size,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (Real.le_exp_log _) (Real.le_exp_log _) (by positivity) (by positivity))
    (by positivity)

theorem gridCuts {A : ℝ} (ha : decoderFirst ≤ A)
    (T : Matrix D D k) (f g : D → Matrix V B k)
    (hr : ((OAI.NumberTheory.ABC.Transport.discrepancy f g T).rank : ℝ)
      ≤ (Fintype.card D:ℝ) * Fintype.card B * exp (-(0.488*A)))
    (hf : (Fintype.card (Set.range f) : ℝ) ≤ exp (0.76*s₁₆^2*(A*(1+1/(1000*s₁₆)))))
    (hg : (Fintype.card (Set.range g) : ℝ) ≤ exp (0.76*s₁₆^2*(A*(1+1/(1000*s₁₆))))) :
    Cuts D s₁₆ (0.4875*A) (delta T f g) := by
  refine rangeCuts T f g (hr.trans ?_) ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    have h₀ : 0 ≤ A := (show 0 ≤ s₁₆^4 by positivity).trans (decoder_first_lower.trans ha)
    linarith
  · exact (add_le_add hf hg).trans (by rw [← two_mul]; exact (gridSavings ha).2)

theorem hubCuts {A : ℝ} (ha : 0 ≤ A) (hu : A ≤ 2.055*decoderKappa*B₁₆)
    (T : Matrix D D k) (f g : D → Matrix V B k)
    (hr : ((OAI.NumberTheory.ABC.Transport.discrepancy f g T).rank : ℝ)
      ≤ (Fintype.card D:ℝ) * Fintype.card B * exp (-(decoderKappa*B₁₆)))
    (hf : Fintype.card (Set.range f) ≤ decoderHub A)
    (hg : Fintype.card (Set.range g) ≤ decoderHub A) :
    Cuts D s₁₆ (decoderKappa*B₁₆) (delta T f g) := by
  refine rangeCuts T f g hr (le_trans ?_ (hubSavings ha hu).2)
  rw [two_mul]
  exact add_le_add (Nat.cast_le.mpr hf) (Nat.cast_le.mpr hg)

#print axioms gridCuts
#print axioms hubCuts
end WittABC.H16.DecoderCost
