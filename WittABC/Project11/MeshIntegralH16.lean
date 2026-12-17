import WittABC.Project11.MeshIntegralShape
import WittABC.Project11.MeshIntegralTail

/-!
# H16 mesh to definite integral

Height, prop:alt-square and cor:alt-mesh. This applies the oscillation
bound to the signed expression, including both one-sided endpoint tests
in the short interval and the discontinuity at the credit cutoff.
-/
noncomputable section
namespace WittABC.Project11.MeshIntegral
open WittABC.H16 Signed MeasureTheory Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def left (x : ℝ) := (A x-loss 0 (clip x))*H (clip x)
def core (R : ℝ) (x : ℝ) := (A x-credit R x)*H (clip x)
def short (x : ℝ) : ℝ := if x < 0.969 then 0.004*0.003 else 0
def right (R : ℝ) (s : ℕ) (x : ℝ) := -(upper s x*upper s (-x)) + credit R x*C x

theorem span_left : Span left 2 6 :=
  ((span_A.sub span_loss).mul span_H).mono (by norm_num) (by norm_num)

theorem span_core {R : ℝ} (hl : 0 ≤ R) (hr : R ≤ 1) : Span (core R) 3 13 :=
  ((span_A.sub (span_credit hl hr)).mul span_H).mono (by norm_num) (by norm_num)

theorem span_short : Span short 1 1 :=
  (Span.switch (fun x : ℝ => x < 0.969) (fun _ _ h he => h.trans_lt he)
    (Span.const (0.004*0.003)) (Span.const 0)).mono (by norm_num [max_def]) (by norm_num)

theorem span_right {R : ℝ} {s : ℕ} (hl : 0 ≤ R) (hr : R ≤ 1) (hs : 100 ≤ s) :
    Span (right R s) 6 16 := by
  have hu := span_upper hs span_A
  exact ((hu.mul hu.reflect).neg.add ((span_credit hl hr).mul span_A.reflect)).mono
    (by norm_num) (by norm_num)

theorem floorAt_eq (R : ℝ) (s : ℕ) (x : ℝ) :
    floorAt R s x =
      if x < -1.0358 then 0
      else if x ≤ 0.968 then left x
      else if x ≤ 1.09179 then core R x-(0.027:ℝ)/s-short x
      else right R s x := by
  unfold floorAt
  by_cases ha : x < -1.0358
  · rw [ite_eq_left ha, ite_eq_left ha]
  rw [ite_eq_right ha, ite_eq_right ha]
  by_cases hb : x ≤ 0.968
  · rw [ite_eq_left hb, ite_eq_left hb,left,clip_eq (not_lt.mp ha) (by linarith)]
  rw [ite_eq_right hb, ite_eq_right hb]
  by_cases hc : x ≤ 1.09179
  · rw [ite_eq_left hc,ite_eq_left hc,core,clip_eq (not_lt.mp ha) hc,credit_eq R (not_le.mp hb).le]
    rfl
  rw [ite_eq_right hc,ite_eq_right hc,right,credit_eq R (not_le.mp hb).le]

theorem span_floorAt {R : ℝ} {s : ℕ} (hl : 0 ≤ R) (hr : R ≤ 1) (hs : 100 ≤ s) :
    Span (floorAt R s) 6 61 := by
  have hs' : (100:ℝ) ≤ s := by exact_mod_cast hs
  have ha : |(0.027:ℝ)/s| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by linarith : (0:ℝ) < s)]
    linarith
  have hmid : Span (fun x => core R x-(0.027:ℝ)/s-short x) 5 14 :=
    (((span_core hl hr).sub ((Span.const _).mono ha le_rfl)).sub span_short).mono
      (by norm_num) (by norm_num)
  have hmc := Span.switch (fun x : ℝ => x ≤ 1.09179) (fun _ _ h he => h.trans he)
    hmid (span_right hl hr hs)
  have hbc := Span.switch (fun x : ℝ => x ≤ 0.968) (fun _ _ h he => h.trans he)
    span_left hmc
  have h := Span.switch (fun x : ℝ => x < -1.0358) (fun _ _ h he => h.trans_lt he)
    (Span.const 0) hbc
  rw [funext (floorAt_eq R s)]
  exact h.mono (by norm_num [max_def]) (by norm_num [max_def])

/-- The bound from the manuscript with room to spare. The four jumps
cost at most 61 units of variation in total, and the last sample at most 6. -/
theorem floor_sum_lower {R : ℝ} {s n : ℕ} (hl : 0 ≤ R) (hr : R ≤ 1) (hs : 100 ≤ s)
    (hb : 0 < bed s n) :
    (∫ v in -scale s..scale s, floorAt R s v) - 100/bed s n ≤
      (∑ k ∈ range (n+1), floorAt R s (centre s n k))/bed s n := by
  apply le_trans _ (mesh_lower hb (span_floorAt hl hr hs))
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right (by norm_num) hb.le)

/-- Remaining quadrature in integral form, with the step error removed. -/
theorem floor_comparison {R x y z Z' : ℝ} {s n : ℕ} (hl : 0 ≤ R) (hr : R ≤ 1) (hs : 100 ≤ s)
    (hb : 0 < bed s n)
    (h : x+y-z+squareCredit R Z' -
      ((0.432+0.13*0.027)/s+0.004*0.003*0.001) ≤
      ∫ v in -scale s..scale s, floorAt R s v) :
    x+y-z+squareCredit R Z' - comparisonLoss s (bed s n) ≤
      (∑ k ∈ range (n+1), floorAt R s (centre s n k))/bed s n := by
  rw [comparisonLoss, ← sub_sub]
  exact (sub_le_sub h le_rfl).trans (floor_sum_lower hl hr hs hb)

#print axioms span_left
#print axioms span_core
#print axioms span_short
#print axioms span_right
#print axioms floorAt_eq
#print axioms span_floorAt
#print axioms floor_sum_lower
#print axioms floor_comparison
end WittABC.Project11.MeshIntegral
