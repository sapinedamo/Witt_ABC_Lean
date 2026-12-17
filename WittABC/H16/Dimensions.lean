import WittABC.H16.Saving

/-! The row and column indices for the actual ordered triple in §7. -/
noncomputable section
namespace WittABC.H16
open Real OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.ABC.Rational.Probes
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Classical OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxHeartbeats 2000000

open WittABC.Transport
variable (t : Upstream.Ordered)

theorem coordinate_count (ht : t.R ≤ (1-1/42)*t.H) :
    Fintype.card (Coord (widths t)) ≤ 4*digits := by
  have hw (i : Fin 3) (x : Fin levels) :
      (widths t (.inl (i,x)):ℝ) ≤ log ((factor t i).g x)/unitCost t + 1 := by
    simp only [widths,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (div_nonneg ((factor t i).log_nonneg x) (unitPos t).le)) le_rfl
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun x _ => hw i x
  simp only [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  have hlim : totalCost t / unitCost t ≤ digits := by
    rw [div_le_iff₀ (unitPos t),recoverHeight]
    linarith [deficitCost t ht,t.H_pos]
  have h2 : 3 * levels + 3 ≤ digits := by
    have hl : levels ≤ len^4 := Nat.pow_le_pow_right (by have := len_ge; omega) (by decide)
    have hz := digits_large.2
    have := digits_large.1
    omega
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Fintype.card_option,Fintype.card_sigma,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.card_fin,show ∀ i : Fin 2, widths t (.inr i) = digits+1 from fun _ => rfl,
    Finset.sum_const,Finset.card_univ,smul_eq_mul]
  push_cast
  unfold totalCost at hlim
  have h2' : 3 * (levels:ℝ) + 3 ≤ digits := by exact_mod_cast h2
  linarith only [h2',hsum,hlim]

theorem dimension_ratio (T : ℕ) (hT : digits^2 ≤ T) :
    Fintype.card (Rows t T) ≤
      3*(digits^3)^(Fintype.card (Coord (widths t))) * Fintype.card (Cols t T) := by
  have hi := digits_large.1
  have hj : (T:ℝ) / digits ≤ ordinary T + (1:ℝ) := (Nat.lt_floor_add_one _).le
  rw [div_le_iff₀' digitPos] at hj
  have hJ : T ≤ digits*(ordinary T + 1) := by exact_mod_cast hj
  have h0 := order_pos hT
  have hdeg (i : Fin 3) : rowDeg t T i + 1 ≤ digits^2*T := by
    have hk : (3:ℝ)*digits ≤ (digits:ℝ)^2 := by
      nlinarith [(costs_small t).1]
    have h1 : (1:ℝ) ≤ T := by exact_mod_cast h0
    have h2 : 1 ≤ (digits:ℝ) := by linarith [(costs_small t).1]
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    linarith only [row_budget t T h0 i, Nat.cast_nonneg (α:=ℝ) (factorDeg t T i),
      mul_le_mul_of_nonneg_right (allowance_max t i) (Nat.cast_nonneg T),
      mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg T),one_le_mul_of_one_le_of_one_le h2 h1]
  rw [Fintype.card_sigma,mul_assoc]
  refine le_trans ?_ (le_of_eq (show (∑ _ : Fin 3, (digits^3)^(Fintype.card (Coord (widths t))) *
    Fintype.card (Cols t T)) = 3*((digits^3)^(Fintype.card (Coord (widths t))) * Fintype.card (Cols t T)) from by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]))
  apply Finset.sum_le_sum
  intro i _
  have hp : 0 < digits := by omega
  apply compare_card _ (by positivity)
  rw [pow_succ digits 2,mul_assoc]
  exact (hdeg i).trans (Nat.mul_le_mul_left _ hJ)

theorem aspect (T : ℕ) (ht : t.R ≤ (1-1/42)*t.H) (hT : digits^2 ≤ T) :
    log ((Nat.card (Rows t T):ℝ) / Nat.card (Cols t T)) ≤ count := by
  have hp := digitPos
  have hc : (0:ℝ) < Fintype.card (Cols t T) := by exact_mod_cast Fintype.card_pos
  have hrc : (0:ℝ) < Fintype.card (Rows t T) := by exact_mod_cast Fintype.card_pos
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  have hr := (Nat.cast_le (α:=ℝ)).mpr (dimension_ratio t T hT)
  push_cast at hr
  have h := log_le_log (div_pos hrc hc) ((div_le_iff₀ hc).mpr hr)
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at h
  have hd : (Fintype.card (Coord (widths t)):ℝ) ≤ 4*digits := by
    exact_mod_cast coordinate_count t ht
  have hl : log digits ≤ (⌈log digits⌉₊:ℝ) := Nat.le_ceil _
  have hc' : (1:ℝ) ≤ ⌈log digits⌉₊ :=
    (channels_bounds (work_bounds (s:=len) (by have := len_ge; omega) (β:=2.754)
      (by norm_num)).1).2.2.1
  have hmul := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg ⌈log digits⌉₊ : (0:ℝ) ≤ _)
  change _ ≤ ((2^70 * digits * ⌈log digits⌉₊ : ℕ):ℝ)
  push_cast at h ⊢
  linarith only [h,hmul,log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (Fintype.card (Coord (widths t))) : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_right (costs_small t).1 (Nat.cast_nonneg ⌈log digits⌉₊),hc']

end WittABC.H16
