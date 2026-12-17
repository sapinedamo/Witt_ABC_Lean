import WittABC.Project11.MeshIntegralH16

/-!
# The four quadratures at the H16 cutoffs

Height, prop:alt-square, integration and exclusion. Both credit integrals
retain the full exclusion factor. The negative tail includes the finite
upper-distribution correction.
-/
noncomputable section
namespace WittABC.Project11.MeshIntegral
open WittABC.H16 Signed Finset Real
open intervalIntegral
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def Itail (s : ℕ) := ∫ v in (1.09179:ℝ)..scale s, upper s v*upper s (-v)

private theorem short_integral : (∫ v in (0.968:ℝ)..1.09179, short v) = 0.004*0.003*0.001 := by
  have h₁ : (∫ v in (0.968:ℝ)..0.969, short v) =
      ∫ _v in (0.968:ℝ)..0.969, (0.004*0.003:ℝ) := by
    apply integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    exact ite_eq_left hx.2
  have h₂ : (∫ v in (0.969:ℝ)..1.09179, short v) =
      ∫ _v in (0.969:ℝ)..1.09179, (0:ℝ) := by
    apply integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    exact ite_eq_right (not_lt.mpr hx.1.le)
  rw [← integral_add_adjacent_intervals (span_short.integrable _ 0.969)
    (span_short.integrable 0.969 _), h₁, h₂, integral_const, integral_const]
  norm_num

private theorem core_integral (R : ℝ) :
    (∫ v in (0.968:ℝ)..1.09179, core R v) =
      ∫ v in (0.968:ℝ)..1.09179, (A v-gain R v)*H v := by
  apply integral_congr_Ioo_of_le (by norm_num)
  intro x hx
  rw [core, clip_eq (by linarith only [hx.1]) hx.2.le, credit_eq R hx.1.le]

private theorem middle_integral {R : ℝ} {s : ℕ} (hl : 0 ≤ R) (hr : R ≤ 1) :
    (∫ v in (0.968:ℝ)..1.09179, floorAt R s v) =
    (∫ v in (0.968:ℝ)..1.09179, (A v-gain R v)*H v) -
      (1.09179-0.968)*((0.027:ℝ)/s) - 0.004*0.003*0.001 := by
  have he : (∫ v in (0.968:ℝ)..1.09179, floorAt R s v) =
      ∫ v in (0.968:ℝ)..1.09179, core R v-(0.027:ℝ)/s-short v := by
    apply integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    rw [floorAt_eq, ite_eq_right (by linarith only [hx.1] : ¬x < -1.0358),
      ite_eq_right (not_le.mpr hx.1),ite_eq_left hx.2.le]
  have h := (span_core hl hr).integrable 0.968 1.09179
  rw [he, integral_sub (h.sub intervalIntegrable_const) (span_short.integrable _ _),
    integral_sub h intervalIntegrable_const, integral_const, smul_eq_mul,
    short_integral, core_integral R]

private theorem right_integral {R : ℝ} {s : ℕ} (hl : 0 ≤ R) (hr : R ≤ 1)
    (hs : 100 ≤ s) (hL : 4.754 ≤ scale s) :
    (∫ v in (1.09179:ℝ)..scale s, floorAt R s v) =
      -Itail s + ∫ v in (1.09179:ℝ)..4.754, gain R v*C v := by
  have hcut : (1.09179:ℝ) ≤ scale s := (by norm_num : (1.09179:ℝ) ≤ 4.754).trans hL
  have he : (∫ v in (1.09179:ℝ)..scale s, floorAt R s v) =
      ∫ v in (1.09179:ℝ)..scale s, -(upper s v*upper s (-v))+credit R v*C v := by
    apply integral_congr_Ioo_of_le hcut
    intro x hx
    rw [floorAt_eq, ite_eq_right (by linarith only [hx.1] : ¬x < -1.0358),
      ite_eq_right (by linarith only [hx.1] : ¬x ≤ 0.968), ite_eq_right (not_le.mpr hx.1)]
    rfl
  have hu := span_upper hs span_A
  have hc : ∀ a b, IntervalIntegrable (fun x => credit R x*C x) MeasureTheory.volume a b :=
    ((span_credit hl hr).mul span_A.reflect).integrable
  rw [he, integral_add ((hu.mul hu.reflect).neg.integrable _ _) (hc _ _), integral_neg]
  have hz : (∫ v in (4.754:ℝ)..scale s, credit R v*C v) = 0 := by
    apply integral_zero_ae
    filter_upwards with x hx
    rw [Set.uIoc_of_le hL] at hx
    rw [credit_eq R (by linarith only [hx.1]),gain,ite_eq_right (not_le.mpr hx.1),zero_mul]
  rw [← integral_add_adjacent_intervals (hc 1.09179 4.754) (hc 4.754 _), hz, add_zero]
  apply congrArg (fun r => -Itail s+r)
  apply integral_congr_Ioo_of_le (by norm_num)
  intro x hx
  dsimp only
  rw [credit_eq R (by linarith only [hx.1])]

/-- Exact separation of the signed integral into four terms and the two
explicit central losses. The endpoint choices of all switches are retained. -/
theorem floor_integral {R : ℝ} {s : ℕ} (hl : 0 ≤ R) (hr : R ≤ 1)
    (hs : 100 ≤ s) (hL : 4.754 ≤ scale s) :
    (∫ v in -scale s..scale s, floorAt R s v) =
    (∫ v in (-1.0358:ℝ)..0.968, (A v-loss 0 v)*H v) +
    (∫ v in (0.968:ℝ)..1.09179, (A v-gain R v)*H v) - Itail s +
    (∫ v in (1.09179:ℝ)..4.754, gain R v*C v) -
    ((1.09179-0.968)*((0.027:ℝ)/s)+0.004*0.003*0.001) := by
  have hi := (span_floorAt hl hr hs).integrable
  have hzero : (∫ v in -scale s..-1.0358, floorAt R s v) = 0 := by
    have he : (∫ v in -scale s..-1.0358, floorAt R s v) =
        ∫ _v in -scale s..-1.0358, (0:ℝ) := by
      apply integral_congr_Ioo_of_le (by linarith only [hL])
      intro x hx
      rw [floorAt,ite_eq_left hx.2]
    rw [he, integral_zero]
  have hfirst : (∫ v in (-1.0358:ℝ)..0.968, floorAt R s v) =
      ∫ v in (-1.0358:ℝ)..0.968, (A v-loss 0 v)*H v := by
    apply integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    rw [floorAt,ite_eq_right (not_lt.mpr hx.1.le),ite_eq_left hx.2.le]
  rw [← integral_add_adjacent_intervals (hi _ 1.09179) (hi 1.09179 _),
    ← integral_add_adjacent_intervals (hi _ 0.968) (hi 0.968 1.09179),
    ← integral_add_adjacent_intervals (hi _ (-1.0358)) (hi _ 0.968), hzero, hfirst,
    middle_integral hl hr, right_integral hl hr hs hL]
  ring

#print axioms floor_integral

end WittABC.Project11.MeshIntegral
