import WittABC.H16.Scenario

/-! Sizes for the focus, and separation of the old entries at the
actual H16 marking length. -/
noncomputable section
namespace WittABC.H16
open Transport Real
open OAI.NumberTheory.Transcendence.PolyAction
set_option maxHeartbeats 1900000

variable (t : Upstream.Ordered)
def clock := marking (regime len).mu (mass len 2.754)

theorem scales_for_marking (hh : limit ≤ t.H) :
    (count:ℝ) ≤ heightRoot t ∧ (clock:ℝ) ≤ heightRoot t ∧
    (len:ℝ) ≤ heightRoot t ∧ heightRoot t ^ 1000 = t.H := by
  let Y := mass len 2.754
  have hs : 10^5 ≤ len := by have := len_ge; omega
  have hy : 10^5 ≤ Y := (Transport.scale_bounds hs (β:=2.754) (by norm_num)).1
  have ht := t.H_pos
  have he : 120000000*Y ≤ log t.H := (le_log_iff_exp_le ht).mpr hh
  have hμ := (regime_correct hs).2.2.2.2.1
  have hg : exp (120000*Y) ≤ heightRoot t := by
    unfold heightRoot
    rw [← le_log_iff_exp_le (by positivity), log_rpow ht]
    linarith
  have hc : (count:ℝ) ≤ heightRoot t :=
    (show (count:ℝ) ≤ Y from (scale_aux hs (β:=2.754) (by norm_num)).2.2.2.2).trans
      (le_trans (by linarith : Y ≤ 120000*Y+1) ((add_one_le_exp _).trans hg))
  refine ⟨hc,?_,?_,?_⟩
  · have hμ' : (regime len).mu * Y + 1 ≤ 120000*Y := by
      linarith only [hy,mul_le_mul_of_nonneg_right hμ (by linarith : 0 ≤ Y)]
    have ha : 1 ≤ exp ((regime len).mu * Y) :=
      one_le_exp_iff.mpr (mul_nonneg (regime_correct hs).2.2.2.1 (by linarith))
    apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
    apply le_trans _ ((exp_le_exp.mpr hμ').trans hg)
    rw [exp_add]
    change exp ((regime len).mu * Y) + 1 ≤ _
    nlinarith [exp_one_gt_d9]
  · have hl := (le_self_pow₀ (show 1 ≤ len by omega) (by decide : (300:ℕ) ≠ 0)).trans
      digit_scale.1
    exact (Nat.cast_le.mpr (hl.trans digit_scale.2)).trans hc
  · unfold heightRoot
    rw [← Real.rpow_natCast,← Real.rpow_mul ht.le]
    norm_num

theorem old_separation (hh : limit ≤ t.H) :
    0 ≤ oldCost t ∧ clock * oldCost t ≤ charge t := by
  obtain ⟨_,hm,hs,he⟩ := scales_for_marking t hh
  have hp : (10:ℝ)^40 ≤ len := by exact_mod_cast len_ge
  have hX : 16 ≤ heightRoot t := by linarith
  have hl : (0:ℝ) < len := by linarith
  have hx : 1 ≤ heightRoot t := by linarith
  have hd : 16*(clock:ℝ)*len*heightRoot t^995 ≤ t.H := by
    calc
      _ ≤ heightRoot t*heightRoot t*heightRoot t*heightRoot t^995 := by gcongr
      _ = heightRoot t ^ 998 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hx (by decide : 998 ≤ 1000)).trans_eq he
  unfold charge oldCost
  refine ⟨by positivity,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num),le_div_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (order t.H) : (0:ℝ) ≤ _)]

theorem index_sizes (hh : limit ≤ t.H) (hd : t.R ≤ (1-1/42)*t.H) :
    log (Nat.card (Rows t (order t.H))) ≤ heightRoot t ^ 5 ∧
    log (Nat.card (Cols t (order t.H))) ≤ heightRoot t ^ 5 := by
  obtain ⟨hn,_,hs,he⟩ := scales_for_marking t hh
  have hl : (10:ℝ)^40 ≤ len := by exact_mod_cast len_ge
  have hx : 1 ≤ heightRoot t := by linarith
  have ht := (height_for_digits hh).2.2
  let T := order t.H
  have hT : 2 ≤ T := (show 2 ≤ digits^2 by
    have h := digits_large.1
    nlinarith).trans ht
  have ht' : (T:ℝ) ≤ t.H^5 :=
    block_at_height (s:=len) (β:=2.754) (by have := len_ge; omega) (by norm_num) hh
  have hlog : log T ≤ 5000*heightRoot t := by
    have h := log_le_log (show (0:ℝ)<T by positivity) ht'
    rw [← he, log_pow, log_pow] at h
    push_cast at h
    linarith [log_le_sub_one_of_pos (show 0 < heightRoot t by linarith)]
  have hc : Fintype.card (Cols t T) ≤ T ^ (2 * Fintype.card (Coord (widths t))) := by
    rw [pow_mul]
    apply (Mon.card_le ..).trans
    apply Nat.pow_le_pow_left
    have hj : ordinary T ≤ T := Nat.floor_le_of_le
      (div_le_self (by positivity) (by linarith [(costs_small t).1]))
    nlinarith
  have hc' : (0:ℝ) < Nat.card (Cols t T) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_pos
  have hr : (0:ℝ) < Nat.card (Rows t T) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_pos
  have hc'' : log (Nat.card (Cols t T)) ≤ 40000 * heightRoot t^2 := by
    have h := log_le_log hc' ((Nat.cast_le (α:=ℝ)).mpr
      (show Nat.card (Cols t T) ≤ T ^ (2 * Fintype.card (Coord (widths t))) by rw [Nat.card_eq_fintype_card]; exact hc))
    rw [Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat] at h
    have hv : (Fintype.card (Coord (widths t)):ℝ) ≤ 4*heightRoot t := by
      have h' : (Fintype.card (Coord (widths t)):ℝ) ≤ 4*digits := by exact_mod_cast coordinate_count t hd
      linarith [h',(root_size t hh).1]
    apply h.trans
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))
      hlog (Real.log_natCast_nonneg T) (by positivity)).trans_eq (by ring)
  have ha := aspect t T hd ht
  rw [log_div hr.ne' hc'.ne'] at ha
  have h3 := pow_le_pow_right₀ hx (by decide : 3 ≤ 5)
  have hh' : heightRoot t + 40000*heightRoot t^2 ≤ heightRoot t^5 := by
    have h' : 40001 ≤ heightRoot t := by linarith
    linarith only [h3,mul_le_mul_of_nonneg_right h' (sq_nonneg (heightRoot t)),
      le_self_pow₀ hx (by decide : (2:ℕ) ≠ 0),pow_succ (heightRoot t) 2]
  change log (Nat.card (Rows t T)) ≤ _ ∧ log (Nat.card (Cols t T)) ≤ _
  constructor <;> linarith

end WittABC.H16
