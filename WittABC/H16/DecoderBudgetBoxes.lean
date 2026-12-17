import WittABC.H16.DecoderBudgetSchedule

/-!
# The integer free-coordinate count in H16

S. Pineda Montoya, Transport, Zenodo bundle 3.0.0, §9, sec:two-group,
sec:int-repair and sec:int-sync. At an odd degree both integer
coordinates are free. At an even degree the determinant recurrence
leaves just one. Dropping all congruence conditions can only increase
the number of admissible tuples. The grid and rounding proofs below
retain the actual H16 powers.
-/

noncomputable section
namespace WittABC.H16
open Real StackPrice Finset
open OAI.NumberTheory.ABC.Cost.StackBound (Balanced)
open WittABC.Transport (regime workB volumeScale)
open scoped Classical

set_option maxHeartbeats 1800000

local notation "s₁₆" => (len : ℝ)
local notation "g₁₆" => (TensorTransfer.Design.gap (regime len) * volumeScale len 2.754)
local notation "B₁₆" => workB len 2.754

namespace DecoderBox

/-- Entry j stores the multiplicity of degree j+1. -/
def slots (j : ℕ) : ℕ := if j % 2 = 0 then 2 else 1

def width (s : ℕ) (C : ℝ) : ℕ :=
  ∏ j ∈ range s, ⌈exp (((j:ℝ)+1)*C)⌉₊ ^ slots j

theorem width_pos (s : ℕ) (C : ℝ) : 0 < width s C :=
  prod_pos fun _ _ => pow_pos (Nat.ceil_pos.mpr (exp_pos _)) _

theorem sum_degree (s : ℕ) :
    ∑ j ∈ range s, (slots j:ℝ)*((j:ℝ)+1) ≤ 0.75*(s:ℝ)^2+s+1 := by
  induction s using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num [slots]
  | more n hn _ =>
    rw [sum_range_succ,sum_range_succ]
    by_cases h : n % 2 = 0
    · rw [show slots n = 2 by simp [slots,h],show slots (n+1) = 1 by
        simp [slots,show (n+1)%2 ≠ 0 by omega]]
      push_cast
      linarith
    · rw [show slots n = 1 by simp [slots,h],show slots (n+1) = 2 by
        simp [slots,show (n+1)%2 = 0 by omega]]
      push_cast
      linarith

theorem width_log (s : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    log (width s C) ≤ 2*(s:ℝ)*log 2 + (0.75*(s:ℝ)^2+s+1)*C := by
  have hb (j : ℕ) :
      log ((⌈exp (((j:ℝ)+1)*C)⌉₊ ^ slots j:ℕ):ℝ) ≤
        2 * log 2 + (slots j:ℝ)*((j:ℝ)+1)*C := by
    let a := ((j:ℝ)+1)*C
    have ha : 1 ≤ exp a := one_le_exp_iff.mpr (by unfold a; positivity)
    have hh : (⌈exp a⌉₊:ℝ) ≤ 2*exp a := (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith)
    have hl := log_le_log ((exp_pos _).trans_le (Nat.le_ceil _)) hh
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hl
    have hn : (slots j:ℝ) ≤ 2 := by unfold slots; split <;> norm_num
    rw [Nat.cast_pow,log_pow]
    apply (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (slots j))).trans
    unfold a
    linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ log 2 by positivity)]
  unfold width
  rw [Nat.cast_prod,log_prod (fun j _ => Nat.cast_ne_zero.mpr
    (pow_pos (Nat.ceil_pos.mpr (exp_pos _)) (slots j)).ne')]
  apply (sum_le_sum (s:=range s) fun j _ => hb j).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right (sum_degree s) hC]

theorem width_coarse {C : ℝ} (hC : 1 ≤ C) :
    log (width len C) ≤ 4*s₁₆^2*C := by
  have hs := decoder_scale.1
  have hs' : 0 ≤ s₁₆ := Nat.cast_nonneg _
  apply (width_log len (by linarith : 0 ≤ C)).trans
  have h : 0.75*s₁₆^2 + 3*s₁₆ + 1 ≤ 4*s₁₆^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ C by linarith),
    mul_le_mul_of_nonneg_left hC hs',
    mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9]) hs']

/-- A direct product estimate for any endpoint or step index, including
an optional Taylor factor. The factor need not be integral. -/
theorem log_product {r k : ℕ} {C u v m : ℝ}
    (hr : 0 < r)
    (hv : log (width len C) ≤ v) (hk : (k:ℝ) ≤ m)
    (hu : 0 < u) (h : (r:ℝ) ≤ (width len C:ℝ)^k * u) :
    log r ≤ m*v + log u := by
  have hp : 0 < (width len C:ℝ) := by exact_mod_cast width_pos _ _
  have hl := log_le_log (Nat.cast_pos.mpr hr) h
  rw [log_mul (by positivity) hu.ne',log_pow] at hl
  exact hl.trans (add_le_add (mul_le_mul hk hv (log_natCast_nonneg _)
    (le_trans (Nat.cast_nonneg _) hk)) le_rfl)

#print axioms width_pos
#print axioms sum_degree
#print axioms width_log
#print axioms width_coarse
#print axioms log_product

end DecoderBox

variable (t : Upstream.Ordered)

/-- The bound on the number of grid steps only needs the final level
to be at most the height and the initial level to be at least one. -/
theorem decoder_grid_steps (hh : limit ≤ t.H) {k : ℕ}
    (hk : (1+1/(1000*s₁₆))^k ≤ t.H) :
    (k:ℝ) ≤ heightRoot t^2 := by
  obtain ⟨hx,hsX,_⟩ := decoder_box_scale t hh
  have hs := decoder_scale.1
  have hs' : 0 < s₁₆ := by linarith
  let r := 1+1/(1000*s₁₆)
  have hr : 0 < r := by unfold r; positivity
  have hu : 0 < 1000*s₁₆+1 := by positivity
  have hl : 1/(1000*s₁₆+1) ≤ log r := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [log_inv] at h
    have e : 1/(1000*s₁₆+1) = 1-r⁻¹ := by
      unfold r
      field_simp
      ring
    linarith
  have ha := log_le_log (pow_pos hr k) hk
  rw [log_pow] at ha
  have h := (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)).trans ha
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hu] at h
  have hlog : log t.H ≤ 1000*heightRoot t := by
    rw [← (scales_for_marking t hh).2.2.2,log_pow]
    push_cast
    linarith only [log_le_sub_one_of_pos (by linarith : 0 < heightRoot t)]
  have h₁ : 1000*(1000*s₁₆+1) ≤ heightRoot t := by
    have h₂ : 1000*(1000*s₁₆+1) ≤ s₁₆^2 := by nlinarith
    exact h₂.trans ((pow_le_pow_right₀ (by linarith : 1 ≤ s₁₆) (by decide : 2 ≤ 3)).trans hsX)
  linarith only [h,mul_le_mul_of_nonneg_right hlog hu.le,
    mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ heightRoot t)]

#print axioms decoder_grid_steps

/-- The three logarithmic inputs to visible_focus follow from raw counts.
A whole step is bounded by its boxes and at most q Taylor orders. The
independent repair pad is counted separately from the step index. -/
theorem decoder_box_masks (hh : limit ≤ t.H)
    (S : Sync.Schedule) (Pad : Type) [Fintype Pad] [Nonempty Pad]
    (A : ℝ) (ha : 0 ≤ A) (ha' : A ≤ 2.055*decoderKappa*B₁₆)
    (hub : S.hub = decoderHub A)
    (hsteps : ∀ i, (1+1/(1000*s₁₆))^(S.steps i) ≤ t.H)
    (hw : ∀ i j, (S.width i j:ℝ) ≤
      (DecoderBox.width len t.H:ℝ)^(⌊heightRoot t^2⌋₊+2) * Polar.channelOrder t.H)
    (hi : S.width 0 0 ≤ DecoderBox.width len decoderFirst)
    (hp : (Nat.card Pad:ℝ) ≤
      (DecoderBox.width len (2*heightRoot t^100):ℝ)^(⌊heightRoot t^2⌋₊+1) *
        (3*(Polar.channelOrder t.H:ℝ)*heightRoot t^80)) :
    ∃ (m : Sync.Copies S → Fin (S.width 0 0)) (o : Sync.Copies S → Fin S.hub),
      Balanced (fun x : Sync.Positions S Pad => m x.1) ∧
      Balanced (fun x : Sync.Positions S Pad => o x.1) ∧
      size (Fin (S.width 0 0)) ≤ B₁₆ ∧
      size (Fin S.hub) ≤ (regime len).lambdaR * g₁₆ * B₁₆ ∧
      size (Sync.Positions S Pad) ≤ t.H^3 := by
  obtain ⟨hx,_,hxH⟩ := decoder_box_scale t hh
  have hs := decoder_scale.1
  have ht := t.H_pos
  have hq : 0 < (Polar.channelOrder t.H:ℝ) :=
    lt_of_lt_of_le (by positivity : 0 < t.H^3) (decoder_channel t hh).1
  have hfloor := Nat.floor_le (sq_nonneg (heightRoot t))
  refine decoder_schedule_masks t hh S Pad A ha ha' hub (fun i => decoder_grid_steps t hh (hsteps i))
    ?_ ?_ ?_
  · intro i j
    apply DecoderBox.log_product (S.positive i j) _ _ hq (hw i j)
    · exact (DecoderBox.width_coarse (by linarith : 1 ≤ t.H)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith : 1 ≤ s₁₆) (by decide : 2 ≤ 3)) (by norm_num)) ht.le)
    · push_cast
      linarith
  · exact (log_le_log (Nat.cast_pos.mpr (S.positive 0 0)) (Nat.cast_le.mpr hi)).trans
      (DecoderBox.width_log len ((show 0 ≤ s₁₆^4 by positivity).trans decoder_first_lower))
  · have h₁ : 1 ≤ 2*heightRoot t^100 := by
      linarith only [one_le_pow₀ (by linarith : 1 ≤ heightRoot t) (n:=100)]
    apply DecoderBox.log_product Nat.card_pos (DecoderBox.width_coarse h₁) _ (by positivity) hp
    push_cast
    linarith

#print axioms decoder_box_masks
end WittABC.H16
