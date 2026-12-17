import WittABC.Project11.DistributionProfile
import WittABC.Project11.DistributionSeries

/-! Height §§5–6. The ambient count at the H16 mesh and the lower
distribution bound at active power thresholds. -/
noncomputable section
namespace WittABC.Project11.Distribution
open Finset Real WittABC.H16 WittABC.Height WittABC.Project11.Signed
set_option maxHeartbeats 1800000

private theorem basic_lower {s y : ℝ} (hs : 1 < s) (hy : 0 < y) (hy1 : y ≤ 1) :
    -y ≤ (s-1)*log (1-y/s) := by
  have hs₀ : 0 < s := by linarith
  have ht : 0 < 1-y/s := sub_pos.mpr (by rw [div_lt_one hs₀]; linarith)
  have ha := log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [log_inv] at ha
  have h₁ := mul_le_mul_of_nonneg_left ha (show 0 ≤ s-1 by linarith)
  have h₂ : (s-1)*((1-y/s)⁻¹-1) ≤ y := by
    rw [show (1-y/s)⁻¹-1 = y/(s-y) by
      have hn : s-y ≠ 0 := by linarith
      field_simp
      ring]
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < s-y)]
    nlinarith
  linarith

theorem lower {p s k : ℕ} [Fact p.Prime] [NeZero s] {b x : ℝ} (hs : 10^5 ≤ s)
    (hb : 0 < b) (hx : x ≤ (s:ℝ)^2*k) (ha : exp (log s - x/b) ≤ 1) :
    exp (-exp (log s - x/b)) ≤ distribution p s k b x := by
  have hs' : (1:ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hs₀ : (0:ℝ) < s := by linarith
  let y := exp (log s - x/b)
  have hq : exp (-(x/b)) = y/s := by
    unfold y
    rw [sub_eq_add_neg, exp_add, exp_log hs₀, mul_div_cancel_left₀ _ hs₀.ne']
  have hq1 : y/s < 1 := (div_lt_one hs₀).mpr (lt_of_le_of_lt ha hs')
  have hx' : 0 ≤ x/b := by
    have h : -(x/b) < 0 := exp_lt_one_iff.mp (hq.trans_lt hq1)
    linarith
  apply le_trans _ (profile_bounds (p := p) hb hx).1
  rw [F, ite_eq_left hx', hq]
  apply (le_log_iff_exp_le (pow_pos (sub_pos.mpr hq1) _)).mp
  rw [log_pow, Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one]
  exact basic_lower hs' (exp_pos _) ha

theorem centre_arg {s N : ℕ} (k : ℕ) (hb : 0 < bed s N) :
    log s - k/bed s N = -2.754-centre s N k := by
  have h : 2 * scale s * bed s N = N := by
    have hl : scale s ≠ 0 := fun h => by simp [bed,h] at hb
    exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hl)
  unfold scale at h
  unfold centre
  field_simp
  linarith

theorem base {p s N : ℕ} [Fact p.Prime] [NeZero s] (hs : 10^5 ≤ s) (hb : 0 < bed s N) :
    ∀ k ≤ N, dir s N 0 1 ≤ k → A (centre s N k) ≤ distribution p s k (bed s N) k := by
  intro k _ hk
  have hx : (k:ℝ) ≤ (s:ℝ)^2*k := le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ s by omega)))
  unfold A
  rw [← centre_arg k hb]
  apply lower hs hb hx
  rw [centre_arg k hb, exp_le_one_iff, sub_nonpos]
  unfold centre
  rw [le_div_iff₀ hb]
  norm_num [dir] at hk
  linarith

private theorem correction_bound {s y : ℝ} (hs : 10^10 ≤ s) :
    exp ((1.000001*y-0.49998*y^2)/s) ≤ 1 + correction y/s := by
  let v := max (y-0.499*y^2) 0
  have hs₀ : 0 < s := by linarith
  have hv : 0 ≤ v := le_max_right _ _
  have hu : v ≤ 1 := max_le (by nlinarith [sq_nonneg (y-1)]) (by norm_num)
  have he : 1.000001*y-0.49998*y^2 ≤ 1.000001*v := by
    linarith only [sq_nonneg y, show y-0.499*y^2 ≤ v from le_max_left _ _]
  let a := 1.000001*v/s
  have ha : 0 ≤ a := by unfold a; positivity
  have hh : a ≤ 0.0001 := by unfold a; rw [div_le_iff₀ hs₀]; linarith
  have hm : a*1.002 ≤ 0.0001002 := by linarith
  apply le_trans (exp_le_exp.mpr (div_le_div_of_nonneg_right he hs₀.le))
  apply le_trans (exp_bound_div_one_sub_of_interval ha (by linarith))
  rw [div_le_iff₀ (by linarith : 0 < 1-a)]
  change 1 ≤ (1+1.002*v/s) * (1-a)
  have hv' : v/s*1.000001 = a := by unfold a; ring
  have hpos : 0 ≤ v/s := by positivity
  rw [mul_div_assoc 1.002 v s]
  linarith only [mul_le_mul_of_nonneg_right hm hpos, hv', hpos]


private theorem upper_aux {s : ℕ} {x y θ : ℝ} (hs : 10^10 ≤ s)
    (hx : 0 ≤ x) (ht : 0 < θ) (hy : y = exp (log s - x))
    (hlog : 0 < 1-exp (-θ)*y/s →
      log ((1-exp (-θ)*y/s)^(s-1)) + y ≤ (1.000001*y-0.49998*y^2)/s) :
    F (s-1) (x+θ) ≤ exp (-y)*(1+correction y/s) := by
  have hs₀ : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have he : exp (-(x+θ)) = exp (-θ)*y/s := by
    rw [hy, sub_eq_add_neg, exp_add, exp_log hs₀,
      show -(x+θ) = -θ + -x by ring, exp_add (-θ) (-x)]
    field_simp
  have h : 0 < 1-exp (-θ)*y/s := by
    rw [← he]
    exact sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [F, ite_eq_left (by linarith : 0 ≤ x+θ), he]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (correction_bound (by exact_mod_cast hs : (10:ℝ)^10 ≤ s)) (exp_pos _).le)
  rw [← exp_add, ← log_le_iff_le_exp (pow_pos h _)]
  linarith only [hlog h]

theorem ambient_upper {p s N : ℕ} [Fact p.Prime] [NeZero s] {θ : ℝ} (hs : 10^10 ≤ s)
    (hb : 0 < bed s N) (hm : (∑ i ∈ range (s-1), step p (bed s N) i) < θ)
    (hlog : ∀ x : ℝ, let y := exp (-x)
      0 < 1-exp (-θ)*y/s →
      log ((1-exp (-θ)*y/s)^(s-1)) + y ≤ (1.000001*y-0.49998*y^2)/s) :
    ∀ k ≤ N, distribution p s k (bed s N) k ≤ upper s (centre s N k) := by
  intro k _
  have hx : (k:ℝ) ≤ (s:ℝ)^2*k := le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ s by omega)))
  have ht : 0 < θ := lt_of_le_of_lt (sum_nonneg (fun i _ => by unfold step; positivity)) hm
  apply le_trans (profile_bounds (p := p) hb hx).2
  apply le_trans (F_mono _ (add_le_add_right hm.le _))
  have hl := hlog (-(-2.754-centre s N k))
  simp only [neg_neg] at hl
  exact upper_aux hs (by positivity) ht (congrArg exp (centre_arg k hb).symm) hl

set_option maxRecDepth 4096 in
theorem cap {p : ℕ} [Fact p.Prime] [NeZero rowH16.s] (hr : rowH16.r < p) :
    let s := rowH16.s
    let N := rowH16.N * p^(s-1) / 3
    ∀ k ≤ N, distribution p s k (bed s N) k ≤ upper s (centre s N k) := by
  obtain ⟨_,hb,_,hm,he,_⟩ := mesh_losses hr
  exact ambient_upper mesh_h16.1 hb (hm.trans_eq he) (mesh_cdf_upper hr)

#print axioms ambient_upper
#print axioms cap

theorem rows {p s N : ℕ} [Fact p.Prime] [NeZero s] (hs : 10^5 ≤ s) (hb : 0 < bed s N) :
    ∀ k ≤ N, ∀ j, dir s N 0 j ≤ k → Signed.cost p s N k j ≤ loss j (centre s N k) := by
  intro k _ j hk
  apply le_trans _ (shifted_sum_bound hs hb hk)
  unfold Signed.cost
  conv_rhs => rw [← sum_attach]
  refine sum_le_sum fun n _ => ?_
  have h := argument_upper hb hk n.val
  have hu : argument s N k 0 j n.val ≤ 1 := h.le.trans
    ((mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 0.25)
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 0.825) (by norm_num))).trans (by norm_num))
  have hcap := output_cap (N := N) (k := k) hs n j
  rw [Nat.cast_mul] at hcap ⊢
  exact (sub_le_sub_left (lower (p := p) hs hb hcap hu) 1).trans
    (quintic_bound (exp_pos _).le hu)

set_option maxRecDepth 4096 in
/-- At the exact H16 weight the three ordinary marginal inequalities
are automatic. Only the shape and the reflected square mass remain. -/
theorem scalar {p : ℕ} [Fact p.Prime] [NeZero rowH16.s] (hr : rowH16.r < p) (R : ℝ) :
    let s := rowH16.s
    let N := rowH16.N * p^(s-1) / 3
    (∀ k ≤ N, Shape R s (centre s N k)) →
    (∀ k ≤ N, 0.968 < centre s N k → gain R (centre s N k) ≤ mass p s N k) →
    Scalar p s N R := by
  intro s N sh sq
  have hs : 10^5 ≤ rowH16.s := by decide +kernel
  have hb : 0 < bed s N := (mesh_losses hr).2.1
  exact ⟨sh, cap hr, base hs hb, rows hs hb, sq⟩

#print axioms rows
#print axioms scalar

#print axioms lower
#print axioms centre_arg
#print axioms base

end WittABC.Project11.Distribution
