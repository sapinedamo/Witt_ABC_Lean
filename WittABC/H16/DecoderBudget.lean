import WittABC.H16.Separation
import WittABC.H16.Synchronization

/-!
# Arithmetic sizes for the H16 decoder

S. Pineda Montoya, Transport, Zenodo bundle 3.0.0, §§8, 9 and 13,
eq:revised-design, sec:int-sync and “Checking marking and recovery”.
The logarithmic cardinality in the §13 marking lemma is for the whole
format. Both copies of the position type are counted. Its estimate is
deduced here from the actual H16 clocks, dimensions and endpoint costs.
-/

noncomputable section
namespace WittABC.H16
open Real StackPrice
open OAI.NumberTheory.ABC.Cost (log_nat_card_prod log_nat_card_fun)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open WittABC.Transport (regime regime_correct scale_aux steps steps_pos mass workB
  bStar volumeScale marking_pos work_bounds)
open scoped Classical

set_option maxHeartbeats 1800000

local notation "s₁₆" => (len : ℝ)
local notation "r₁₆" => regime len
local notation "Λ₁₆" => volumeScale len 2.754
local notation "g₁₆" => (TensorTransfer.Design.gap (regime len) * Λ₁₆)
local notation "B₁₆" => workB len 2.754
local notation "Y₁₆" => mass len 2.754
local notation "N₁₆" => steps (TensorTransfer.Design.mu (regime len)) Y₁₆

theorem decoder_scale :
    10^40 ≤ s₁₆ ∧ s₁₆^300 ≤ (count:ℝ) ∧
    1 ≤ g₁₆ ∧ 1 ≤ (regime len).lambdaR ∧ (regime len).lambdaR * g₁₆ ≤ count ∧
    (count:ℝ) ≤ Y₁₆ ∧ 10^5 ≤ Y₁₆ := by
  have hs : 10^5 ≤ len := by have := len_ge; omega
  have h : 10^40 ≤ s₁₆ := by exact_mod_cast len_ge
  have h₁ : 1 ≤ s₁₆ := by linarith
  have h₃ : s₁₆^3 ≤ Λ₁₆ := (scale_aux hs (β:=2.754) (by norm_num)).2.2.1
  have hg : 1 ≤ (regime len).gap ∧ (regime len).gap ≤ 11 ∧ 1 ≤ (regime len).lambdaR ∧ (regime len).lambdaR ≤ 57600 := by
    cases (regime len) <;> norm_num [TensorTransfer.Design.gap, TensorTransfer.Design.chi,
      TensorTransfer.Design.lambdaR]
  have hb : bStar len 2.754 ≤ s₁₆^3 := by
    have hl : log s₁₆ + 2.754 ≤ 2*s₁₆ := by
      linarith [log_le_sub_one_of_pos (show 0 < s₁₆ by linarith)]
    unfold bStar
    apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 38*s₁₆)).trans
    linarith only [mul_le_mul_of_nonneg_right (show 76 ≤ s₁₆ by linarith) (sq_nonneg s₁₆)]
  have hΛ : Λ₁₆ ≤ s₁₆^5 :=
    (mul_le_mul_of_nonneg_right hb (sq_nonneg s₁₆)).trans_eq (by ring)
  have hn : s₁₆^300 ≤ (count:ℝ) := by exact_mod_cast digit_scale.1.trans digit_scale.2
  refine ⟨h,hn,one_le_mul_of_one_le_of_one_le hg.1 ((one_le_pow₀ h₁).trans h₃),
    hg.2.2.1,?_,(scale_aux hs (β:=2.754) (by norm_num)).2.2.2.2,
    (Transport.scale_bounds hs (β:=2.754) (by norm_num)).1⟩
  have hp : 0 ≤ Λ₁₆ := le_trans (by positivity) h₃
  rw [← mul_assoc]
  have hk : (regime len).lambdaR * (regime len).gap ≤ s₁₆ :=
    (mul_le_mul hg.2.2.2 hg.2.1 (by linarith [hg.1]) (by norm_num)).trans (by linarith)
  exact (mul_le_mul hk hΛ hp (by linarith)).trans
    ((pow_succ' s₁₆ 5).symm.le.trans ((pow_le_pow_right₀ h₁ (by decide)).trans hn))

variable (t : Upstream.Ordered)

/-- All the exponential clocks are on the same height scale. -/
theorem decoder_clocks (hh : limit ≤ t.H) :
    10^40 ≤ heightRoot t ∧ Y₁₆^4 ≤ heightRoot t ∧ (N₁₆:ℝ) ≤ heightRoot t ∧
    g₁₆ + 3 ≤ heightRoot t ∧ (regime len).lambdaR * g₁₆ * B₁₆ ≤ heightRoot t := by
  obtain ⟨hs,_,hg,hl,hg',hn,hy⟩ := decoder_scale
  have hμ := (regime_correct (show 10^5 ≤ len by have := len_ge; omega)).2.2.2.2.1
  have hX : 10^40 ≤ heightRoot t := hs.trans (scales_for_marking t hh).2.2.1
  have he : exp (120000*Y₁₆) ≤ heightRoot t := by
    have ht := t.H_pos
    unfold heightRoot
    rw [← le_log_iff_exp_le (by positivity), log_rpow ht]
    linarith only [(le_log_iff_exp_le ht).mpr (show exp (120000000*Y₁₆) ≤ t.H from hh)]
  have hYe : Y₁₆ ≤ exp Y₁₆ := by linarith [add_one_le_exp Y₁₆]
  have hY : Y₁₆ + 3 ≤ heightRoot t :=
    le_trans (by linarith : Y₁₆ + 3 ≤ 120000*Y₁₆+1) ((add_one_le_exp _).trans he)
  have hb : 0 ≤ B₁₆ := le_trans (by norm_num : (0:ℝ) ≤ 10^5)
    (work_bounds (s:=len) (β:=2.754) (by have := len_ge; omega) (by norm_num)).2.1
  refine ⟨hX,?_,?_,?_,(mul_le_mul_of_nonneg_right hg' hb).trans (show Y₁₆ ≤ heightRoot t by linarith)⟩
  · apply (pow_le_pow_left₀ (by linarith) hYe 4).trans
    rw [← exp_nat_mul]
    apply le_trans _ he
    apply exp_le_exp.mpr
    push_cast
    linarith
  · have h : ((regime len).mu + 0.01) * Y₁₆ + 1 ≤ 120000*Y₁₆ := by
      linarith only [hy,mul_le_mul_of_nonneg_right hμ (show 0 ≤ Y₁₆ by linarith)]
    have hp : 1 ≤ exp (((regime len).mu + 0.01) * Y₁₆) :=
      one_le_exp_iff.mpr (mul_nonneg (by linarith [(regime len).positive.1]) (by linarith))
    apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
    apply le_trans _ ((exp_le_exp.mpr h).trans he)
    rw [exp_add]
    change exp (((regime len).mu + 0.01) * Y₁₆) + 1 ≤ _
    nlinarith [exp_one_gt_d9]
  · have hc := le_mul_of_one_le_left (by linarith : 0 ≤ g₁₆) hl
    linarith

#print axioms decoder_scale
#print axioms decoder_clocks

/-- The additive term in the marked format is bounded before the
schedule, the primes and the prefix are chosen. -/
theorem decoder_intercept (hh : limit ≤ t.H) :
    intercept count N₁₆ s₁₆ B₁₆ g₁₆ (regime len).lambdaR + 2*count ≤ heightRoot t := by
  obtain ⟨hs,hsn,_,_,hg,hn,hy⟩ := decoder_scale
  have h₁ : 1 ≤ s₁₆ := by linarith
  have hsY := (le_self_pow₀ h₁ (by decide : (300:ℕ) ≠ 0)).trans (hsn.trans hn)
  have hY : 1 ≤ Y₁₆ := by linarith
  have hμ := (regime_correct (show 10^5 ≤ len by have := len_ge; omega)).2.2.2.2.1
  have hp : 1 ≤ exp (((regime len).mu + 0.01)*Y₁₆) :=
    one_le_exp_iff.mpr (mul_nonneg (by linarith [(regime len).positive.1]) (by linarith))
  have hN : log N₁₆ ≤ 116645*Y₁₆ := by
    have h : (N₁₆:ℝ) ≤ 2*exp (((regime len).mu + 0.01)*Y₁₆) :=
      (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith)
    have h' := log_le_log (show 0 < (N₁₆:ℝ) by exact_mod_cast steps_pos _ _) h
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h'
    linarith only [hy,h',log_two_lt_d9,mul_le_mul_of_nonneg_right hμ (show 0 ≤ Y₁₆ by linarith)]
  have hg' : (regime len).lambdaR * count * g₁₆ * B₁₆ ≤ Y₁₆^2 := by
    calc
      _ = (regime len).lambdaR * g₁₆ * Y₁₆ := by change _ = _ * ((count:ℝ)*B₁₆); ring
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right (hg.trans hn) (by linarith)
  have hc : (count:ℝ) * B₁₆ = Y₁₆ := rfl
  have hl : log s₁₆ ≤ Y₁₆ := by linarith [log_le_sub_one_of_pos (show 0 < s₁₆ by linarith)]
  have h₂ : 116649*Y₁₆ ≤ 2*Y₁₆^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hy (show 0 ≤ Y₁₆ by linarith)]
  have h₃ : 3*Y₁₆^2 ≤ Y₁₆^4 := by
    linarith only [mul_le_mul_of_nonneg_left (show 3 ≤ Y₁₆^2 by nlinarith) (sq_nonneg Y₁₆)]
  unfold intercept
  linarith only [hc,hg',hN,hl,hn,h₂,h₃,(decoder_clocks t hh).2.1]

theorem decoder_threshold (hh : limit ≤ t.H) :
    threshold count N₁₆ clock s₁₆ B₁₆ g₁₆ (regime len).lambdaR ≤ heightRoot t ^ 4 ∧
      1 + 64 * (clock:ℝ) * len ≤ heightRoot t ^ 5 := by
  obtain ⟨_,hm,hs,_⟩ := scales_for_marking t hh
  have hx := (decoder_clocks t hh).1
  let X := heightRoot t
  have h : 100 ≤ X := by unfold X; linarith
  have hx' : 1 ≤ X := by linarith
  have h2 : 1 ≤ X^2 := one_le_pow₀ hx'
  have h3 : 100*X^2 ≤ X^3 := by
    rw [pow_succ' X 2]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have hl : log clock ≤ X := by
    have hm' : 0 < (clock:ℝ) := marking_pos _ _
    linarith [log_le_sub_one_of_pos hm', show (clock:ℝ) ≤ X from hm]
  have hms : (clock:ℝ)*s₁₆ ≤ X^2 :=
    (mul_le_mul hm hs (Nat.cast_nonneg len) (by linarith)).trans_eq (sq _).symm
  constructor
  · unfold threshold
    have hmi := (mul_le_mul_of_nonneg_left (decoder_intercept t hh)
      (Nat.cast_nonneg clock : (0:ℝ) ≤ _)).trans (mul_le_mul_of_nonneg_right hm (by linarith))
    rw [← sq] at hmi
    apply le_trans _ (show X*X^3 ≤ X^4 from (pow_succ' X 3).symm.le)
    apply le_trans _ (mul_le_mul_of_nonneg_right hs (show 0 ≤ X^3 by positivity))
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg len)
    linarith only [hl,hmi,h2,h3,le_self_pow₀ hx' (by decide : (2:ℕ) ≠ 0)]
  · exact (show 1 + 64*(clock:ℝ)*len ≤ X^3 by linarith only [hms,h2,h3]).trans
      (pow_le_pow_right₀ hx' (by decide))

#print axioms decoder_intercept
#print axioms decoder_threshold

/-- The actual order is a multiple of the cubed height rounded upwards. -/
theorem decoder_order : t.H^3 ≤ (order t.H:ℝ) := by
  have hn : 1 ≤ count := by
    exact_mod_cast (show 1 ≤ (count:ℝ) from
      (Transport.scale_aux (s:=len) (by have := len_ge; omega) (β:=2.754) (by norm_num)).2.2.2.1)
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hn))

theorem decoder_marking (hh : limit ≤ t.H) (hd : t.R ≤ (1-1/42)*t.H)
    (D : Type) (hD : size D ≤ t.H^3) :
    threshold count N₁₆ clock s₁₆ B₁₆ g₁₆ (regime len).lambdaR *
        (1 + (size (Rows t (order t.H)) + size (Cols t (order t.H)) + size D)) ≤
      order t.H * heightRoot t^995 := by
  obtain ⟨hr,hc⟩ := index_sizes t hh hd
  have hx := (decoder_clocks t hh).1
  have h₁ : 1 ≤ heightRoot t := by linarith
  have he := (scales_for_marking t hh).2.2.2
  have hH : 1 ≤ t.H := (one_le_pow₀ h₁).trans_eq he
  have hb : heightRoot t^5 ≤ t.H^3 :=
    (pow_le_pow_right₀ h₁ (by decide : 5 ≤ 1000)).trans
      (he.le.trans (le_self_pow₀ hH (by decide : (3:ℕ) ≠ 0)))
  have h4 : 4*heightRoot t^4 ≤ heightRoot t^995 :=
    (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ heightRoot t)
      (show 0 ≤ heightRoot t^4 by positivity)).trans
        ((pow_succ' _ 4).symm.le.trans (pow_le_pow_right₀ h₁ (by decide)))
  have hL : 1+(size (Rows t (order t.H)) + size (Cols t (order t.H)) + size D) ≤
      4*t.H^3 := by
    linarith only [hr,hc,hD,hb,show 1 ≤ t.H^3 from one_le_pow₀ hH]
  apply (mul_le_mul (decoder_threshold t hh).1 hL
    (add_nonneg (by norm_num) (add_nonneg (add_nonneg (logSize _) (logSize _)) (logSize _)))
    (by positivity)).trans
  rw [show heightRoot t^4 * (4*t.H^3) = t.H^3 * (4*heightRoot t^4) by ring]
  exact mul_le_mul (decoder_order t) h4 (by positivity) (Nat.cast_nonneg _)

/-- The three global size inputs to missing_focus, obtained without
using the transport matrices or their costs. -/
theorem decoder_budgets (hh : limit ≤ t.H) (hd : t.R ≤ (1-1/42)*t.H)
    (D α δ : Type) [Fintype D] [Nonempty D] [Fintype α] [Nonempty α]
    [Fintype δ] [Nonempty δ]
    (hin : size α ≤ B₁₆) (hout : size δ ≤ (regime len).lambdaR * g₁₆ * B₁₆)
    (hD : size D ≤ t.H^3) :
    let T := order t.H
    let sites' := sites (Support.layout (1/(regime len).uL) g₁₆ (0.318/s₁₆^2))
    Flat.width (fullSites sites') ≤ t.H^14 ∧
    16 + 8 * log (Nat.card (Format count N₁₆ α D δ (Rows t T) (Cols t T))) ≤ T*t.H ∧
    threshold count N₁₆ clock s₁₆ B₁₆ g₁₆ (regime len).lambdaR *
      (1 + (size (Rows t T) + size (Cols t T) + size D)) ≤ T*t.H := by
  intro T sites'
  have hs : 10^5 ≤ len := by have := len_ge; omega
  have hs' : 3 ≤ s₁₆ := by linarith [decoder_scale.1]
  have hx : 1 ≤ heightRoot t := by linarith [(decoder_clocks t hh).1]
  have he := (scales_for_marking t hh).2.2.2
  have ht := (decoder_marking t hh hd D hD).trans
    (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hx (by decide : 995 ≤ 1000)).trans_eq he)
      (Nat.cast_nonneg _))
  obtain ⟨_,_,hΛ,hn,_⟩ := scale_aux hs (β:=2.754) (by norm_num)
  refine ⟨?_,?_,ht⟩
  · apply ((widthAllowance r₁₆ (regime_correct hs).1 hΛ).2.trans
      (decoder_clocks t hh).2.2.2.1).trans
    exact ((le_self_pow₀ hx (by decide : (1000:ℕ) ≠ 0)).trans_eq he).trans
      (le_self_pow₀ ((one_le_pow₀ hx).trans_eq he) (by decide : (14:ℕ) ≠ 0))
  · have hn' : 1 ≤ count := by exact_mod_cast hn
    have hm : 1 ≤ clock := Nat.one_le_iff_ne_zero.mpr
      (Nat.cast_ne_zero.mp (show (clock:ℝ) ≠ 0 from (marking_pos _ _).ne'))
    let : NeZero N₁₆ := ⟨(steps_pos _ _).ne'⟩
    have hf := markedSize α D δ (Rows t T) (Cols t T) hn' (steps_pos _ _) hs' le_rfl hm hin hout ht
    rw [log_nat_card_prod,log_nat_card_fun,Nat.card_fin,Nat.cast_one,log_one,zero_add,one_mul] at hf
    exact hf.trans (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) t.H_pos.le)
      ((one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (by linarith : 1 ≤ s₁₆)).trans (by norm_num)))

#print axioms decoder_order
#print axioms decoder_marking
#print axioms decoder_budgets

end WittABC.H16
