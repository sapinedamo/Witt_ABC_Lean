import WittABC.ExplicitConstants.Height
import WittABC.Project11.LogSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
S. Pineda Montoya, Height, Zenodo 3.0.0, cor:alt-mesh and thm:finite.
The exact H16 mesh and the two integer orders needed by Project 11.
The logarithm is certified with a positive partial sum at 1/3 and
a tangent bound at the residual factor. The mesh estimates alone do
not give the existence of a form.
-/
namespace WittABC.Project11
open Real Height

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private theorem mesh_log_lower : 108.1123686436 ≤ log rowH16.s + 2.754 := by
  have h2 : 0.6931471805599 ≤ log 2 := by
    have h := hasSum_log_one_add (show 0 ≤ (1:ℝ) by norm_num)
    rw [show (1:ℝ)+1 = 2 by norm_num] at h
    refine le_trans ?_ (sum_le_hasSum (Finset.range 13) (fun _ _ => by positivity) h)
    norm_num [Finset.sum_range_succ]
  have hx := log_le_sub_one_of_pos (show 0 < ((16777169:ℝ) / 16777216)⁻¹ by norm_num)
  rw [log_inv] at hx
  have hs : (rowH16.s:ℝ) = 2^152 * (16777169 / 16777216) := by
    norm_num [Row.s, rowH16]
  rw [hs, log_mul (by positivity) (by norm_num), log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [h2, hx]

private theorem mesh_lift {d N a L : ℝ}
    (hL : 108.1123686436 ≤ L) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (h : 2*108.1123686436*d ≤ N*(108.1123686436-a)) :
    d ≤ N*(1/2-a/(2*L)) := by
  refine le_trans (b := N*(1/2-a/(2*108.1123686436))) ?_ ?_
  · field_simp
    linarith only [h]
  · exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (div_le_div_of_nonneg_left ha (by norm_num) (by linarith only [hL])) _) hN

/-- Numerical hypotheses of Height's smaller cyclic-product mesh, and both
rounded order comparisons at the base weight. -/
theorem mesh_h16 :
    let s := rowH16.s
    let N := rowH16.N
    let L := Real.log (s:ℝ)+2.754
    10^10 ≤ s ∧ 0 < N ∧ 3 ∣ N ∧ 108.1123686436 ≤ L ∧ L < 110 ∧
    24*(s:ℝ)*L / N ≤ 1/10^6 ∧ 1 ≤ rowH16.d ∧
    (rowH16.d:ℝ)+1 ≤ (N:ℝ)*(1/2-1.074/(2*L)) ∧
    (rowH16.d:ℝ) ≤ (N:ℝ)*(1/2-1.2681443/(2*L)) := by
  obtain ⟨_, _, _, hs, _, hs', h3, hm, hd, _, hd', _⟩ := mesh42.2.2.2
  have hN : 0 < rowH16.N := Nat.zero_lt_of_lt hm
  have hN' : (0:ℝ) < rowH16.N := by exact_mod_cast hN
  have hL : log rowH16.s + 2.754 < 110 := by
    have hs₀ : 0 < rowH16.s := lt_of_lt_of_le (by decide : 0 < 10^10) hs
    have h := log_lt_log (show (0:ℝ) < rowH16.s by exact_mod_cast hs₀)
      (show (rowH16.s:ℝ) < 2^153 by exact_mod_cast hs')
    rw [log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h, log_two_lt_d9]
  refine ⟨hs, hN, dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h3) _,
    mesh_log_lower, hL, ?_, hd, ?_, ?_⟩
  · rw [div_le_div_iff₀ hN' (by norm_num : (0:ℝ) < 10^6), one_mul]
    apply le_trans (b := 24*(rowH16.s:ℝ)*110*10^6)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL.le (by positivity)) (by positivity)
    · exact_mod_cast hm.le
  · apply mesh_lift mesh_log_lower hN'.le (by norm_num)
    have h : 2*1081123686436*((rowH16.d:ℝ)+1) ≤ (rowH16.N:ℝ)*1070383686436 := by
      change 2*1081123686436*(rowH16.d+1) ≤ rowH16.N*1070383686436 at hd'
      exact_mod_cast hd'
    linarith only [h]
  · apply mesh_lift mesh_log_lower hN'.le (by norm_num)
    have hn : 2*1081123686436*rowH16.d ≤ rowH16.N*1068442243436 := by
      exact Nat.mul_div_le (rowH16.N*1068442243436) (2*1081123686436)
    have h : 2*1081123686436*(rowH16.d:ℝ) ≤ (rowH16.N:ℝ)*1068442243436 := by
      exact_mod_cast hn
    linarith only [h]

#print axioms mesh_h16

/-- H16 at weight D, with the exact exponents of both Project 11 conditions. -/
theorem mesh_orders {p : ℕ} [Fact p.Prime] (hr : rowH16.r < p) :
    let s := rowH16.s
    let D := rowH16.N*p^(s-1)
    let L := Real.log (s:ℝ)+2.754
    Odd p ∧ 0 < D ∧ 3 ∣ D ∧
    (((rowH16.d+1)*p^(s-1):ℕ):ℝ) ≤ (D:ℝ)*(1/2-1.074/(2*L)) ∧
    ∀ e:ℕ, 2 ≤ e → (((e-1)*(rowH16.d*p^(s-1)):ℕ):ℝ) ≤
      ((e:ℝ)-1)*(D:ℝ)*(1/2-1.2681443/(2*L)) := by
  obtain ⟨_, hN, h3, _, _, _, _, hd, hp⟩ := mesh_h16
  have pr := Fact.out (p := p.Prime)
  have po := pr.odd_of_ne_two (ne_of_gt (lt_of_le_of_lt (by decide : 2 ≤ rowH16.r) hr))
  have hq : 0 < p^(rowH16.s-1) := pow_pos pr.pos _
  refine ⟨po, Nat.mul_pos hN hq, dvd_mul_of_dvd_left h3 _, ?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, mul_right_comm (rowH16.N:ℝ)]
    exact mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)
  · intro e he
    have h1 : 1 ≤ e := le_trans (by decide : 1 ≤ 2) he
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      ← show ((e-1:ℕ):ℝ) = (e:ℝ)-1 by rw [Nat.cast_sub h1, Nat.cast_one],
      mul_assoc ((↑(e-1):ℝ)), mul_right_comm (rowH16.N:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)

#print axioms mesh_orders

private theorem mesh_geometric {p : ℝ} (hp : 2 ≤ p) (k : ℕ) :
    (∑ j ∈ Finset.range k, p^(j+1)) < 2*p^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk : 2*p^k ≤ p^(k+1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hp (pow_nonneg (by linarith) _)
    linarith

private theorem mesh_allowance {s N D₀ p L : ℝ} (k : ℕ)
    (hs : 10^10 ≤ s) (hN : 0 < N) (hp : 2 ≤ p) (hL : 0 < L)
    (hD : 3*D₀ = N*p^k) (hm : 24*s*L/N ≤ 1/10^6) :
    let B := D₀/(2*L)
    let θ := 12*L/N
    0 < B ∧ D₀/B = 2*L ∧
    (∑ j ∈ Finset.range k, p^(j+1)/B) < 2*p^k/B ∧
    2*p^k/B = θ ∧ s*θ ≤ 5/10^7 ∧ 2*θ < 1/10^14 ∧
    1/B ≤ θ ∧ 100/B ≤ (5/10^5)/s := by
  let B := D₀/(2*L)
  let θ := 12*L/N
  have hs₀ : 0 < s := by linarith only [hs]
  have hpk : 1 ≤ p^k := one_le_pow₀ (by linarith only [hp])
  have hD₀ : 0 < D₀ := by linarith only [hD, mul_pos hN (lt_of_lt_of_le zero_lt_one hpk)]
  have hB : 0 < B := by unfold B; positivity
  have hθ : 0 < θ := by unfold θ; positivity
  have heq : 2*p^k/B = θ := by
    unfold B θ
    field_simp
    linarith only [hD]
  have hsum : s*θ ≤ 5/10^7 := by
    unfold θ
    rw [div_le_div_iff₀ hN (by norm_num : (0:ℝ) < 10^6)] at hm
    rw [← mul_div_assoc, div_le_div_iff₀ hN (by norm_num : (0:ℝ) < 10^7)]
    linarith only [hm]
  have hinv : 1/B ≤ θ := by
    rw [← heq]
    exact div_le_div_of_nonneg_right (by linarith only [hpk]) hB.le
  refine ⟨hB, ?_, ?_, heq, hsum, ?_, hinv, ?_⟩
  · field_simp
  · simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_lt_mul_of_pos_right (mesh_geometric hp k) (inv_pos.mpr hB)
  · linarith only [hsum, mul_le_mul_of_nonneg_right hs hθ.le]
  · change 100/B ≤ (5/10^5)/s
    rw [le_div_iff₀ hs₀, show 100/B = 100*(1/B) by ring]
    linarith only [hsum, mul_le_mul_of_nonneg_right hinv hs₀.le]

/-- Rounding and lattice allowances in the proof of cor:alt-mesh,
including the exact integer weight of each cyclic factor. -/
theorem mesh_losses {p : ℕ} [Fact p.Prime] (hr : rowH16.r < p) :
    let s := rowH16.s
    let m := s-1
    let D := rowH16.N*p^m
    let D₀ := D/3
    let L := log s + 2.754
    let B := (D₀:ℝ)/(2*L)
    let θ := 12*L/rowH16.N
    3*D₀ = D ∧ 0 < B ∧ (D₀:ℝ)/B = 2*L ∧
    (∑ j ∈ Finset.range m, (p:ℝ)^(j+1)/B) < 2*(p:ℝ)^m/B ∧
    2*(p:ℝ)^m/B = θ ∧ (s:ℝ)*θ ≤ 5/10^7 ∧ 2*θ < 1/10^14 ∧
    1/B ≤ θ ∧ 100/B ≤ (5/10^5)/(s:ℝ) := by
  obtain ⟨hs, hN, _, hL, _, hm, _⟩ := mesh_h16
  obtain ⟨_, _, h3, _⟩ := mesh_orders hr
  have heq := Nat.mul_div_cancel' h3
  refine ⟨heq, ?_⟩
  apply mesh_allowance (rowH16.s-1) (by exact_mod_cast hs) (by exact_mod_cast hN)
    (by exact_mod_cast (Fact.out (p := p.Prime)).two_le) (by linarith only [hL]) _ hm
  exact_mod_cast heq

#print axioms mesh_losses

private theorem mesh_log_cdf {s θ y : ℝ} (hs : 10^10 ≤ s)
    (ht : 0 ≤ θ) (hst : s*θ ≤ 5/10^7) (hd : 2*θ < 1/10^14)
    (hy : 0 < y) (hb : 0 < 1-exp (-θ)*y/s) :
    (s-1)*log (1-exp (-θ)*y/s) + y ≤ (1.000001*y-0.49998*y^2)/s := by
  let E := exp (-θ)
  have hs₀ : 0 < s := by linarith only [hs]
  have hs₁ : 0 ≤ s-1 := by linarith only [hs]
  have he : 0 < E := exp_pos _
  have lo : 1-θ ≤ E := by unfold E; linarith only [add_one_le_exp (-θ)]
  have hlog : log (1-E*y/s) ≤ -(E*y/s)-(E*y/s)^2/2 := by
    change 0 < 1-E*y/s at hb
    have h := log_series_lower (E*y/s) (by positivity) (by linarith only [hb]) 2
    norm_num [Finset.sum_range_succ] at h
    linarith only [h]
  have hlinear : s-(s-1)*E ≤ 1.000001 := by
    linarith only [mul_le_mul_of_nonneg_left lo hs₁, hst, ht]
  have hquad : 0.99996*s ≤ (s-1)*E^2 := by
    have helo : 0.99999 ≤ E^2 := by nlinarith only [lo, hd, sq_nonneg (E-1)]
    linarith only [mul_le_mul_of_nonneg_left helo hs₁, hs]
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hlog hs₁) y)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hlinear hs₀.le,
    mul_le_mul_of_nonneg_right hquad hy.le]

/-- The upper logarithmic correction in the H16 mesh, on the positive
branch of the shifted distribution function in cor:alt-mesh. -/
theorem mesh_cdf_upper {p : ℕ} [Fact p.Prime] (hr : rowH16.r < p) (x : ℝ) :
    let s := rowH16.s
    let L := log s + 2.754
    let θ := 12*L/rowH16.N
    let y := exp (-x)
    0 < 1-exp (-θ)*y/s →
    log ((1-exp (-θ)*y/s)^(s-1)) + y ≤ (1.000001*y-0.49998*y^2)/s := by
  obtain ⟨hs, hN, _, hL, _⟩ := mesh_h16
  obtain ⟨_, _, _, _, _, hst, hd, _⟩ := mesh_losses hr
  have hL₀ : 0 < log rowH16.s + 2.754 := by linarith only [hL]
  have hs₁ : 1 ≤ rowH16.s := le_trans (by decide : 1 ≤ 10^10) hs
  intro s L θ y hb
  rw [log_pow, Nat.cast_sub hs₁, Nat.cast_one]
  exact mesh_log_cdf (by exact_mod_cast hs) (by unfold θ L s; positivity) hst hd (exp_pos _) hb

#print axioms mesh_cdf_upper

end WittABC.Project11
