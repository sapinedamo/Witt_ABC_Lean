import WittABC.Transport.Relaxation

/-! The three original pairs at index 42, and the obstruction to
lowering the rounding in the continuous relaxation. -/
noncomputable section
namespace WittABC.Transport
open Real

set_option maxHeartbeats 1200000

theorem all_regime_II (i : Design) : 10^40 ≤ lengthFor (1/42) i := by
  apply (lengthBounds (x := exponent (1/42) i) _).1
  cases i <;> norm_num [exponent, beta, ratio]

theorem minimum_42 (i : Design) : bestPair (1/42) ≤ value (1/42) i := by
  rw [winner]
  obtain ⟨a,b,e,f,g,_⟩ := allRows
  cases i
  · exact a
  · exact b
  · exact e
  · exact f
  · exact g.le
  · exact le_rfl

theorem selected_floor (S : Selection) : bestPair (1/42) ≤ U S (1/42) := minimum_42 _

theorem small_log_change {u v : ℝ} (hu : 100 ≤ u) (hl : u ≤ v)
    (hv : v ≤ u + 0.01) : log (v/2^6) ≤ log (u/2^6) + 0.001 := by
  have hp : 0 < u := by linarith
  have hp' : 0 < v := by linarith
  have he := log_le_sub_one_of_pos (show 0 < v / u by positivity)
  rw [log_div hp'.ne' hp.ne'] at he
  have hr : v / u ≤ 1.001 := (div_le_iff₀ hp).mpr (by linarith)
  rw [log_div hp'.ne' (by norm_num), log_div hp.ne' (by norm_num)]
  linarith

theorem B_42 : tower 3 (value (1/42) .B) < tower 4 1561 := by
  rw [← tower_step 3]
  apply tower_strictMono
  rw [← log_lt_log_iff (value_pos ..) (by positivity), log_rpow (by norm_num)]
  let x := exponent (1/42) .B
  let y := exponent (1/42) .H16
  have hx : x = 105.30564 := by norm_num [x, exponent, ratio, beta]
  have hy : y = 105.3001212 := by norm_num [y, exponent, ratio, beta]
  have ex := (expandArgument (x := x) (β := 2.754) (by linarith) (by norm_num)).2
  have ey := (expandArgument (x := y) (β := 2.754) (by linarith) (by norm_num)).2
  obtain ⟨_,lx,rx⟩ := lengthBounds (x := x) (by linarith)
  obtain ⟨_,ly,ry⟩ := lengthBounds (x := y) (by linarith)
  have h := small_log_change (u := log (lengthAt y)) (v := log (lengthAt x))
    (by linarith) (by linarith) (by linarith)
  have h' := small_log_change (u := log (lengthAt y) + 2.754) (v := log (lengthAt x) + 2.754)
    (by linarith) (by linarith) (by linarith)
  have hh : log (argument (lengthAt y) 2.754) < 1560.708830771064 * log 2 := h16_log.2.2
  change log (argument (lengthAt x) 2.754) < _
  linarith [log_two_gt_d9]

theorem three_pairs :
    tower 3 (U (rowPair .A .B) (1/42)) < tower 4 1561 ∧
    tower 3 (U (rowPair .E .F) (1/42)) < tower 4 1561 ∧
    tower 3 (U (rowPair .G16 .H16) (1/42)) < tower 4 1561 := by
  rw [GH_value, pair_value, pair_value]
  have hf : value (1/42) .F ≤ value (1/42) .B := by
    apply row_mono <;> norm_num [ratio, beta]
  exact ⟨lt_of_le_of_lt ((tower_strictMono 3).monotone (min_le_right ..)) B_42,
    lt_of_le_of_lt ((tower_strictMono 3).monotone ((min_le_right ..).trans hf)) B_42, towerBound⟩

/-- The obstruction concerns the formula, including a nonempty
selection of any size. It does not give a lower bound on c. -/
theorem rounding_floor (S : Selection) {a : ℝ} (h : relaxed 1.57 1.16 1.0275 a) :
    tower 4 1560 < tower 3 (a/1250 * U S (1/42)) := by
  have hb : 1180.8065194752 ≤ a := regime_II_infimum.1 h
  have ha : 0.94 < a/1250 := by linarith
  have hbest : 0 < bestPair (1/42) := by rw [winner]; exact h16_log.1
  have hp := U_pos S (1/42)
  have hh : -0.1 * log 2 < log 0.94 := by
    have hl : log (1/2) < log (0.94^10) := log_lt_log (by norm_num) (by norm_num)
    rw [log_pow, log_div (by norm_num) (by norm_num), log_one] at hl
    push_cast at hl
    linarith
  rw [← tower_step 3]
  apply tower_strictMono
  apply (log_lt_log_iff (by positivity) (mul_pos (lt_trans (by norm_num) ha) hp)).mp
  rw [log_rpow (by norm_num), log_mul (by linarith) hp.ne']
  have hlow := log_le_log hbest (selected_floor S)
  have hw := realEnclosure.1
  rw [lt_div_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)] at hw
  linarith [log_lt_log (by norm_num) ha, log_two_gt_d9]

end WittABC.Transport
