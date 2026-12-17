import WittABC.TensorTransfer.Support

/-! Transport, P1 and the mask-copy estimate in eq:stack-half.
All four sites may move. The far-endpoint argument uses a finite choice
of distance for each positive error, with no asymptotic oracle. -/

noncomputable section
namespace WittABC.StackPrice
open Support

set_option maxHeartbeats 1000000

def leg (d t : ℝ) : ℝ := Real.sqrt (d^2 + t^2)

theorem leg_nonneg (d t : ℝ) : 0 ≤ leg d t := Real.sqrt_nonneg _

theorem leg_horizontal {d : ℝ} (hd : 0 ≤ d) : leg d 0 = d := by
  simp [leg, Real.sqrt_sq hd]

theorem unitLength {e : Point} (he : dot e e = 1) {x : ℝ} (hx : 0 ≤ x) :
    length (x • e) = x := by
  have h : dot (x • e) (x • e) = x^2 * dot e e := by
    simp [dot]
    ring
  rw [length, h, he, mul_one, Real.sqrt_sq hx]

theorem straightLengths {a g : ℝ} (ha : 0 < a) (hg : 0 < g)
    {e : Point} (he : dot e e = 1) :
    let q := straight a g e
    length (left q) = a ∧ length (middle q) = 1 ∧ length (right q) = g ∧
    length (q.2.2.2 - q.1) = a+1+g := by
  have h1 : middle (straight a g e) = (1 : ℝ) • e := by
    change (a+1) • e - a • e = _
    module
  have h2 : right (straight a g e) = g • e := by
    change (a+1+g) • e - (a+1) • e = _
    module
  dsimp only
  rw [h1, h2, unitLength he one_pos.le, unitLength he hg.le]
  simp [left, straight, unitLength he ha.le,
    unitLength he (show 0 ≤ a+1+g by positivity)]

theorem slopingLengths (a g t : ℝ) :
    let p := layout a g t
    length (left p) = leg a t ∧ length (middle p) = 1 ∧ length (right p) = leg g t := by
  simp [length, dot, left, middle, right, layout, leg, sq]

theorem leg_excess {d : ℝ} (hd : 0 < d) (t : ℝ) :
    0 ≤ leg d t - d ∧ (leg d t - d)*d ≤ t^2/2 := by
  have h : leg d t ^ 2 = d^2 + t^2 := Real.sq_sqrt (by positivity)
  constructor
  · exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
  · nlinarith only [h, sq_nonneg (leg d t - d)]

/-- For a single error choose the same extension for both masks. -/
theorem extendBoth {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (t : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : ℝ, a < ξ ∧ g < ξ ∧
      leg (ξ-a) t ≤ ξ-a+ε ∧ leg (ξ-g) t ≤ ξ-g+ε := by
  let ξ := a + g + 1 + t^2/ε
  have h₀ : 0 ≤ t^2/ε := by positivity
  have bound (d : ℝ) (hd : t^2/ε ≤ ξ-d) : leg (ξ-d) t ≤ ξ-d+ε := by
    have h := (div_le_iff₀ hε).mp hd
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith only [hd, h₀, hε], by nlinarith only [h, sq_nonneg t, sq_nonneg ε]⟩
  refine ⟨ξ, ?_, ?_, bound a ?_, bound g ?_⟩ <;> unfold ξ <;> linarith

/-- Eliminate both finite copying costs and recover the factor one half. -/
theorem halfByCopy {x y z a g t price : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h : ∀ ξ : ℝ, a < ξ → g < ξ →
      ξ*x + y + ξ*z ≤ price +
        (leg (ξ-a) t + ξ - leg a t)/2*x + (leg (ξ-g) t + ξ - leg g t)/2*z) :
    y + (leg a t + a)/2*x + (leg g t + g)/2*z ≤ price := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε/(x+z+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨ξ, haξ, hgξ, hu, hv⟩ := extendBoth ha hg t hδ
  have hs : δ * (x+z+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [h ξ haξ hgξ, mul_le_mul_of_nonneg_right hu hx,
    mul_le_mul_of_nonneg_right hv hz, hs, hδ, hε]

/-- Section 13 loss budget. The small probe term is charged only once. -/
theorem effectiveLoss {a g t x z n B lambdaR q : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hn : 0 ≤ n) (hB : 0 ≤ B) (hpos : 0 ≤ lambdaR)
    (hx : x ≤ n*B) (hz : z ≤ lambdaR*n*g*B) (hq : q ≤ n)
    (ht : t^2 ≤ 1) (hsmall : (g+1)*n ≤ 0.001*(n*t^2*B)) :
    ((leg a t - a)*x + (leg g t - g)*z)/2 + leg g t*q ≤
      ((1/a + lambdaR)/4 + 0.001)*(n*t^2*B) := by
  have hl := leg_excess ha t
  have hr := leg_excess hg t
  have he : leg g t ≤ g+1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith⟩
  have h1 : (leg a t - a)*x ≤ (1/a)*n*t^2*B/2 := by
    refine le_trans (mul_le_mul_of_nonneg_left hx hl.1) ?_
    have h := mul_le_mul_of_nonneg_right hl.2 (show 0 ≤ n*B by positivity)
    field_simp
    linarith
  have h2 : (leg g t - g)*z ≤ lambdaR*n*t^2*B/2 := by
    refine le_trans (mul_le_mul_of_nonneg_left hz hr.1) ?_
    linarith only [mul_le_mul_of_nonneg_right hr.2 (show 0 ≤ lambdaR*n*B by positivity)]
  have h3 := (mul_le_mul_of_nonneg_left hq (leg_nonneg g t)).trans
    ((mul_le_mul_of_nonneg_right he hn).trans hsmall)
  linarith only [h1,h2,h3]

#print axioms leg_nonneg
#print axioms leg_horizontal
#print axioms unitLength
#print axioms straightLengths
#print axioms slopingLengths
#print axioms leg_excess
#print axioms extendBoth
#print axioms halfByCopy
#print axioms effectiveLoss

end WittABC.StackPrice
