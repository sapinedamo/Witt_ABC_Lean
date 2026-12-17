import WittABC.H16.DecoderBudget
import WittABC.H16.PolarLabels

/-!
# The three H16 expansions before selecting a focus

S. Pineda Montoya, Transport, Zenodo bundle 3.0.0, §§8–9,
eq:revised-design, sec:two-group, sec:int-repair and sec:int-sync.
The inputs count box tuples, the optional Taylor orders and the
independent pad. No extra factor for the orbit lengths is used.
-/

noncomputable section
namespace WittABC.H16
open Real StackPrice Finset
open OAI.NumberTheory.ABC.Cost.StackBound (Balanced)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open WittABC.Transport (regime scale_aux steps mass workB bStar volumeScale work_bounds)
open scoped Classical

set_option maxHeartbeats 1800000

local notation "s₁₆" => (len : ℝ)
local notation "Λ₁₆" => volumeScale len 2.754
local notation "g₁₆" => (TensorTransfer.Design.gap (regime len) * Λ₁₆)
local notation "B₁₆" => workB len 2.754
local notation "N₁₆" => steps (TensorTransfer.Design.mu (regime len)) (mass len 2.754)

variable (t : Upstream.Ordered)

/-- Only the ceilings from the manuscript occur in this comparison. -/
theorem decoder_channel (hh : limit ≤ t.H) :
    t.H^3 ≤ (Polar.channelOrder t.H:ℝ) ∧ Polar.channelOrder t.H ≤ order t.H ∧
    log (Polar.channelOrder t.H) ≤ 5000 * heightRoot t := by
  obtain ⟨hs,hsn,_⟩ := decoder_scale
  have hs' : 1 ≤ s₁₆ := by linarith
  have hL : 1 ≤ L := by unfold L; linarith [log_nonneg hs']
  have hq : 0 < 4.085*s₁₆/L := by positivity
  have hceil : ⌈4.085*s₁₆/L⌉₊ ≤ count := by
    apply Nat.ceil_le.mpr
    apply (div_le_self (by positivity) hL).trans
    exact (show 4.085*s₁₆ ≤ s₁₆^2 by nlinarith).trans
      ((pow_le_pow_right₀ hs' (by decide)).trans hsn)
  have h₁ : t.H^3 ≤ (Polar.channelOrder t.H:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.ceil_pos.mpr hq)))
  have h₂ : Polar.channelOrder t.H ≤ order t.H := Nat.mul_le_mul_right _ hceil
  have hH := t.H_pos
  have hX : 0 < heightRoot t := by linarith [(decoder_clocks t hh).1]
  refine ⟨h₁,h₂,?_⟩
  have hu : (order t.H:ℝ) ≤ t.H^5 :=
    Transport.block_at_height (s:=len) (β:=2.754) (by have := len_ge; omega) (by norm_num) hh
  have h := log_le_log (lt_of_lt_of_le (by positivity : 0 < t.H^3) h₁)
    ((Nat.cast_le.mpr h₂).trans hu)
  have hlog : log t.H = 1000 * log (heightRoot t) := by
    rw [← (scales_for_marking t hh).2.2.2,log_pow]
    norm_num
  rw [log_pow,hlog] at h
  push_cast at h
  linarith only [h,log_le_sub_one_of_pos hX]

theorem decoder_box_scale (hh : limit ≤ t.H) :
    10000 ≤ heightRoot t ∧ s₁₆^3 ≤ heightRoot t ∧ heightRoot t ≤ t.H := by
  have hs := decoder_scale.1
  have hx := (decoder_clocks t hh).1
  obtain ⟨hn,_,_,he⟩ := scales_for_marking t hh
  exact ⟨by linarith, (pow_le_pow_right₀ (by linarith : 1 ≤ s₁₆) (by decide : 3 ≤ 300)).trans
      (decoder_scale.2.1.trans hn),
    (le_self_pow₀ (by linarith : 1 ≤ heightRoot t) (by decide : (1000:ℕ) ≠ 0)).trans_eq he⟩


/-- One endpoint factor or one Taylor factor, before projecting the masks. -/
theorem decoder_box_slot (hh : limit ≤ t.H) :
    (heightRoot t ^ 2 + 2) * (4*s₁₆^3*t.H) + log (Polar.channelOrder t.H) ≤
      heightRoot t ^ 4 * t.H := by
  let X := heightRoot t
  obtain ⟨hx,hs,hH⟩ := decoder_box_scale t hh
  have hH' : 0 ≤ t.H := t.H_pos.le
  have h₁ : 1 ≤ X := by unfold X; linarith
  have h₂ : 2 ≤ X^2 := by
    exact (show 2 ≤ X by unfold X; linarith).trans (le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0))
  have h₃ : 1 ≤ X^3 := one_le_pow₀ h₁
  have h₄ : 10000*X^3 ≤ X^4 :=
    (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ X^3)).trans_eq (pow_succ' X 3).symm
  have hq := (decoder_channel t hh).2.2.trans (mul_le_mul_of_nonneg_left hH (by norm_num))
  have ha : (X^2+2)*(4*s₁₆^3*t.H) ≤ (2*X^2)*(4*X*t.H) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by norm_num)) hH') (by positivity) (by positivity)
  apply (add_le_add ha hq).trans
  linarith only [hH',mul_le_mul_of_nonneg_right h₃ hH',mul_le_mul_of_nonneg_right h₄ hH']

/-- The pad contains the independent box tuple and the repair slots. -/
theorem decoder_pad (hh : limit ≤ t.H) :
    (heightRoot t^2+1)*(4*s₁₆^2*(2*heightRoot t^100)) +
      log (3*(Polar.channelOrder t.H:ℝ)*heightRoot t^80) ≤ heightRoot t^200 := by
  let X := heightRoot t
  obtain ⟨hx,hs,_⟩ := decoder_box_scale t hh
  have hx' : 10000 ≤ X := hx
  have h₁ : 1 ≤ X := by linarith
  have h₂ : 1 ≤ X^2 := one_le_pow₀ h₁
  have h₃ := (pow_le_pow_right₀ (by linarith [decoder_scale.1] : 1 ≤ s₁₆)
    (by decide : 2 ≤ 3)).trans hs
  have ha : (X^2+1)*(4*s₁₆^2*(2*X^100)) ≤ (2*X^2)*(4*X*(2*X^100)) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₃ (by norm_num)) (by positivity)) (by positivity) (by positivity)
  have hH := t.H_pos
  have hq : 0 < (Polar.channelOrder t.H:ℝ) :=
    lt_of_lt_of_le (by positivity : 0 < t.H^3) (decoder_channel t hh).1
  have hlog : log (3*(Polar.channelOrder t.H:ℝ)*X^80) ≤ 5100*X := by
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) hq.ne',log_pow]
    push_cast
    linarith only [h₁,log_le_sub_one_of_pos (by linarith : 0 < X),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),(decoder_channel t hh).2.2]
  have h₄ : 10000*X^103 ≤ X^104 :=
    (mul_le_mul_of_nonneg_right hx' (by positivity : 0 ≤ X^103)).trans_eq (pow_succ' X 103).symm
  apply (add_le_add ha hlog).trans
  apply le_trans _ (pow_le_pow_right₀ h₁ (by decide : 104 ≤ 200))
  linarith only [h₄,le_self_pow₀ h₁ (by decide : (103:ℕ) ≠ 0),show 0 ≤ X^103 by positivity]

#print axioms decoder_channel
#print axioms decoder_box_scale
#print axioms decoder_box_slot
#print axioms decoder_pad

theorem decoder_sync_arithmetic (hh : limit ≤ t.H) :
    3 * ((heightRoot t^2+2)*(heightRoot t^4*t.H)) +
      heightRoot t + heightRoot t^200 ≤ t.H^3 := by
  obtain ⟨hx,_,hxH⟩ := decoder_box_scale t hh
  let X := heightRoot t
  have hx' : 10000 ≤ X := hx
  have h₁ : 1 ≤ X := by linarith
  have he := (scales_for_marking t hh).2.2.2
  have h₂ : 1 ≤ X^2 := one_le_pow₀ h₁
  have hH : 3 ≤ t.H := by linarith
  have h₃ : 3*(X^2+2)*X^4 ≤ t.H := by
    calc
      _ ≤ 9*X^2*X^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 9*X^6 := by ring
      _ ≤ X*X^6 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = X^7 := (pow_succ' X 6).symm
      _ ≤ _ := (pow_le_pow_right₀ h₁ (by decide : 7 ≤ 1000)).trans_eq he
  have h₄ : X^200 ≤ t.H := (pow_le_pow_right₀ h₁ (by decide : 200 ≤ 1000)).trans_eq he
  linarith only [mul_le_mul_of_nonneg_right h₃ t.H_pos.le, h₄,hxH,
    mul_le_mul_of_nonneg_right hH (sq_nonneg t.H),
    le_self_pow₀ (by linarith : 1 ≤ t.H) (by decide : (2:ℕ) ≠ 0)]

/-- There are three paths, and each has an extra factor at each end.
Taking logarithms counts the independent pad just once. -/
theorem decoder_schedule_size (hh : limit ≤ t.H)
    (S : Sync.Schedule) (Pad : Type) [Fintype Pad] [Nonempty Pad]
    (hsteps : ∀ i, (S.steps i:ℝ) ≤ heightRoot t^2)
    (hw : ∀ i j, log (S.width i j) ≤ heightRoot t^4*t.H)
    (hhub : log S.hub ≤ (regime len).lambdaR * g₁₆ * B₁₆)
    (hpad : size Pad ≤ heightRoot t^200) :
    size (Sync.Positions S Pad) ≤ t.H^3 := by
  let X := heightRoot t
  have hx : 1 ≤ X := by unfold X; linarith [(decoder_box_scale t hh).1]
  have hH := t.H_pos
  have hsum (i : Fin 3) : (∑ j, log (S.width i j)) ≤ (X^2+2)*(X^4*t.H) := by
    apply (sum_le_sum (s:=univ) fun j _ => hw i j).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (by linarith [hsteps i]) (by positivity)
  have h := sum_le_sum (s:=univ) fun i _ => hsum i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  unfold size
  rw [Sync.size_positions]
  exact (add_le_add (add_le_add h (hhub.trans (decoder_clocks t hh).2.2.2.2)) hpad).trans
    (decoder_sync_arithmetic t hh)

#print axioms decoder_sync_arithmetic
#print axioms decoder_schedule_size

/-- κ in eq:revised-design, fixed before any level or residue. -/
def decoderKappa : ℝ := (regime len).chi * bStar len 2.754

/-- Number of output labels after rounding the frequencies at the hub. -/
def decoderHub (A : ℝ) : ℕ := ⌈exp (0.76*s₁₆^2*A + decoderKappa*B₁₆ + 5)⌉₊

theorem decoder_hub_size (A : ℝ) (ha : 0 ≤ A) (ha' : A ≤ 2.055*decoderKappa*B₁₆) :
    log (decoderHub A) ≤ (regime len).lambdaR * g₁₆ * B₁₆ := by
  obtain ⟨hs,_,_,hl,_⟩ := decoder_scale
  have hs' : 1 ≤ s₁₆ := by linarith
  have hb : 1 ≤ B₁₆ := by
    have h := (work_bounds (s:=len) (β:=2.754) (by have := len_ge; omega) (by norm_num)).2.1
    linarith
  have hk : 1 ≤ decoderKappa := by
    have hχ : 1 ≤ (regime len).chi := by
      cases (regime len) <;> norm_num [TensorTransfer.Design.chi]
    unfold decoderKappa bStar
    exact one_le_mul_of_one_le_of_one_le hχ (one_le_mul_of_one_le_of_one_le
      (by linarith) (by linarith [log_nonneg hs']))
  have hid : (regime len).lambdaR * g₁₆ * B₁₆ = 1.57*decoderKappa*s₁₆^2*B₁₆ := by
    have hLam : (regime len).lambdaR ≠ 0 := by linarith
    unfold TensorTransfer.Design.gap volumeScale decoderKappa
    field_simp
  rw [hid]
  apply (TensorTransfer.rounded_rate (y:=0.76*s₁₆^2*A + decoderKappa*B₁₆ + 5)
    (by positivity)).2.trans
  have h₂ : 7 ≤ 0.0082*s₁₆^2 := by nlinarith
  have h₃ := one_le_mul_of_one_le_of_one_le hk hb
  linarith only [mul_le_mul_of_nonneg_left ha' (show 0 ≤ 0.76*s₁₆^2 by positivity),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ decoderKappa*B₁₆ by linarith), h₃]

/-- The first box is before translation and before hub rounding. -/
def decoderFirst : ℝ := B₁₆ / (0.76*s₁₆^2)

theorem decoder_first_lower : s₁₆^4 ≤ decoderFirst := by
  have hs := decoder_scale.1
  have hs' : 1 ≤ s₁₆ := by linarith
  have hl : 1 ≤ log s₁₆ :=
    (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_d9])
  have hΛ : s₁₆^3 ≤ Λ₁₆ := (scale_aux (s:=len) (β:=2.754)
    (by have := len_ge; omega) (by norm_num)).2.2.1
  have hc : 0.00515 ≤ Transport.costB len := by unfold Transport.costB; split <;> norm_num
  have hc' : 0.76 ≤ Transport.costB len * Λ₁₆ :=
    (show (0.76:ℝ) ≤ 0.00515*1000 by norm_num).trans
      (mul_le_mul hc ((show 1000 ≤ s₁₆ by linarith).trans
        ((le_self_pow₀ hs' (by decide : (3:ℕ) ≠ 0)).trans hΛ)) (by norm_num) (by linarith))
  unfold decoderFirst
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 0.76*s₁₆^6*1 := by ring
    _ ≤ Transport.costB len * Λ₁₆ * s₁₆^6 * log s₁₆ :=
      mul_le_mul (mul_le_mul_of_nonneg_right hc' (by positivity)) hl
        (by norm_num) (by positivity)

/-- A bound in free coordinates implies the exact input-alphabet budget.
The additive term counts two possible coordinates at each degree. -/
theorem decoder_input_size {k : ℕ}
    (h : log k ≤ 2*s₁₆*log 2 + (0.75*s₁₆^2+s₁₆+1)*decoderFirst) :
    log k ≤ B₁₆ := by
  have hs := decoder_scale.1
  have hs' : 1 ≤ s₁₆ := by linarith
  have h₁ : 1 ≤ decoderFirst := (one_le_pow₀ hs').trans decoder_first_lower
  have h₂ : 3*s₁₆+1 ≤ 0.01*s₁₆^2 := by nlinarith
  have he : 0.76*s₁₆^2*decoderFirst = B₁₆ := mul_div_cancel₀ _ (by positivity : 0.76*s₁₆^2 ≠ 0)
  linarith only [h,he,mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ decoderFirst),
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg len : 0 ≤ s₁₆),
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg len : 0 ≤ s₁₆),
    hs']

#print axioms decoder_hub_size
#print axioms decoder_first_lower
#print axioms decoder_input_size

/-- A schedule with per-step box counts, independent repair slots and the
actual rounded hub gives balanced masks and all three input sizes of
visible_focus. The pad is invisible to both masks. -/
theorem decoder_schedule_masks (hh : limit ≤ t.H)
    (S : Sync.Schedule) (Pad : Type) [Fintype Pad] [Nonempty Pad]
    (A : ℝ) (ha : 0 ≤ A) (ha' : A ≤ 2.055*decoderKappa*B₁₆)
    (hub : S.hub = decoderHub A)
    (hsteps : ∀ i, (S.steps i:ℝ) ≤ heightRoot t^2)
    (hw : ∀ i j, log (S.width i j) ≤
      (heightRoot t^2+2)*(4*s₁₆^3*t.H) + log (Polar.channelOrder t.H))
    (hi : log (S.width 0 0) ≤ 2*s₁₆*log 2 + (0.75*s₁₆^2+s₁₆+1)*decoderFirst)
    (hp : size Pad ≤ (heightRoot t^2+1)*(4*s₁₆^2*(2*heightRoot t^100)) +
      log (3*(Polar.channelOrder t.H:ℝ)*heightRoot t^80)) :
    ∃ (m : Sync.Copies S → Fin (S.width 0 0)) (o : Sync.Copies S → Fin S.hub),
      Balanced (fun x : Sync.Positions S Pad => m x.1) ∧
      Balanced (fun x : Sync.Positions S Pad => o x.1) ∧
      size (Fin (S.width 0 0)) ≤ B₁₆ ∧
      size (Fin S.hub) ≤ (regime len).lambdaR * g₁₆ * B₁₆ ∧
      size (Sync.Positions S Pad) ≤ t.H^3 := by
  obtain ⟨m,o,hm,ho⟩ := Sync.masks S Pad
  have hh' : log S.hub ≤ (regime len).lambdaR * g₁₆ * B₁₆ := by
    rw [hub]
    exact decoder_hub_size A ha ha'
  refine ⟨m,o,hm,ho,?_,?_,decoder_schedule_size t hh S Pad hsteps
    (fun i j => (hw i j).trans (decoder_box_slot t hh)) hh' (hp.trans (decoder_pad t hh))⟩
  · simpa only [size,Nat.card_fin] using decoder_input_size hi
  · simpa only [size,Nat.card_fin] using hh'

#print axioms decoder_schedule_masks

end WittABC.H16
