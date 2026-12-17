import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Supporting inequality for a four-site carrier
Transport, P1, equation eq:directional-stack. Use the same carrier price
at every placement. A quadratic majorant replaces the limiting argument.
-/
noncomputable section
namespace WittABC.Support

set_option maxHeartbeats 2000000

abbrev Point := ℝ × ℝ
abbrev Placement := Point × Point × Point × Point

def dot (v w : Point) := v.1*w.1 + v.2*w.2
def length (v : Point) := Real.sqrt (dot v v)

def left (z : Placement) := z.2.1 - z.1
def middle (z : Placement) := z.2.2.1 - z.2.1
def right (z : Placement) := z.2.2.2 - z.2.2.1

def straight (a g : ℝ) (e : Point) : Placement :=
  (0, a • e, (a+1) • e, (a+1+g) • e)

def total (x y z : ℝ) (p : Placement) :=
  x*length (left p) + y*length (middle p) + z*length (right p)

def resultant (x y z : ℝ) (p : Placement) :=
  x • left p + y • middle p + z • right p

def cost (l : ℝ) (e w : Point) :=
  dot (w - l • e) (w - l • e) / (2*l)

theorem length_sq (v : Point) : length v ^ 2 = dot v v := by
  apply Real.sq_sqrt
  unfold dot
  nlinarith [sq_nonneg v.1, sq_nonneg v.2]

theorem edge (t l : ℝ) (e w : Point) (hl : 0 < l) (he : dot e e = 1) :
    length ((1+t) • (l • e) - t • w) ≤
      (1+t)*l - t*dot e w + t^2 * cost l e w := by
  let q := (1+t) • (l • e) - t • w
  have hi : length q ^ 2 = (1+2*t)*l^2 - 2*l*t*dot e w +
      t^2 * dot (w - l • e) (w - l • e) := by
    rw [length_sq]
    simp only [q, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    unfold dot at he
    linear_combination (1+2*t)*l^2 * he
  apply le_of_mul_le_mul_left _ (show 0 < 2*l by positivity)
  have hcost : (2*l)*cost l e w = dot (w-l • e) (w-l • e) := by
    unfold cost
    field_simp
  change 2*l * length q ≤ _
  nlinarith only [hi, sq_nonneg (length q - l), congrArg (fun c : ℝ => t^2*c) hcost]

theorem convexStep (f : Placement → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (p q : Placement) (t : ℝ) (ht : 0 < t) :
    (1+t)*f q ≤ t*f p + f ((1+t) • q - t • p) := by
  have hp : 0 < 1+t := by positivity
  have h := hf.2 (Set.mem_univ p) (Set.mem_univ ((1+t) • q - t • p))
    (show 0 ≤ t/(1+t) by positivity) (show 0 ≤ 1/(1+t) by positivity)
    (by field_simp; ring)
  have he : (t/(1+t)) • p + (1/(1+t)) • ((1+t) • q - t • p) = q := by
    rw [smul_sub, smul_smul, smul_smul, one_div, inv_mul_cancel₀ hp.ne', one_smul,
      ← div_eq_inv_mul]
    abel
  rw [he, smul_eq_mul, smul_eq_mul] at h
  field_simp at h
  linarith

theorem removeError (a b c : ℝ)
    (h : ∀ t : ℝ, 0 < t → t*a ≤ t*b + t^2*c) : a ≤ b := by
  by_contra! hb
  let t := (a-b)/(|c|+1)
  have ht : 0 < t := by unfold t; exact div_pos (by linarith) (by positivity)
  have h₁ : t*(|c|+1) = a-b := div_mul_cancel₀ _ (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (le_abs_self c) ht.le
  have h₃ : a ≤ b + t*c := by
    apply le_of_mul_le_mul_left _ ht
    nlinarith only [h t ht]
  linarith


/-- Convexity and the two wire inequalities at fixed carrier imply
a supporting line in the chosen direction. -/
theorem directional {x y z a g : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 < a) (hg : 0 < g)
    (f : Placement → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (upper : ∀ p, f p ≤ total x y z p)
    (e : Point) (he : dot e e = 1)
    (wire : (a+1+g)*y ≤ f (straight a g e) + a*(y-x) + g*(y-z))
    (p : Placement) :
    dot e (resultant x y z p) ≤ f p := by
  have flat : a*x+y+g*z ≤ f (straight a g e) := by linarith
  have split : dot e (resultant x y z p) =
      x*dot e (left p) + y*dot e (middle p) + z*dot e (right p) := by
    simp [dot, resultant]
    ring
  rw [split]
  apply removeError _ _ (x*cost a e (left p) + y*cost 1 e (middle p) + z*cost g e (right p))
  intro t ht
  let q := (1+t) • straight a g e - t • p
  have h₁ : left q = (1+t) • (a • e) - t • left p := by
    change (1+t) • (a • e) - t • p.2.1 - ((1+t) • (0:Point) - t • p.1) = _
    unfold left
    module
  have h₂ : middle q = (1+t) • ((1:ℝ) • e) - t • middle p := by
    change (1+t) • ((a+1) • e) - t • p.2.2.1 - ((1+t) • (a • e) - t • p.2.1) = _
    unfold middle
    module
  have h₃ : right q = (1+t) • (g • e) - t • right p := by
    change (1+t) • ((a+1+g) • e) - t • p.2.2.2 - ((1+t) • ((a+1) • e) - t • p.2.2.1) = _
    unfold right
    module
  have hq := upper q
  unfold total at hq
  rw [h₁, h₂, h₃] at hq
  have hconv : (1+t)*(a*x+y+g*z) ≤ t*f p + f q :=
    (mul_le_mul_of_nonneg_left flat (by positivity)).trans
      (convexStep f hf p (straight a g e) t ht)
  linarith only [hq, hconv,
    mul_le_mul_of_nonneg_left (edge t a e (left p) ha he) hx,
    mul_le_mul_of_nonneg_left (edge t 1 e (middle p) one_pos he) hy,
    mul_le_mul_of_nonneg_left (edge t g e (right p) hg he) hz]

theorem attain (v : Point) : ∃ e : Point, dot e e = 1 ∧ dot e v = length v := by
  by_cases h : length v = 0
  · have hsq := length_sq v
    unfold dot at hsq
    refine ⟨(1,0), by simp [dot], ?_⟩
    simp [dot, h]
    nlinarith [sq_nonneg v.2]
  · refine ⟨(length v)⁻¹ • v, ?_, ?_⟩
    · have hsq := length_sq v
      simp [dot] at hsq ⊢
      field_simp
      nlinarith
    · have hsq := length_sq v
      simp [dot] at hsq ⊢
      field_simp
      nlinarith

theorem support {x y z a g : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 < a) (hg : 0 < g)
    (f : Placement → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (upper : ∀ p, f p ≤ total x y z p)
    (wire : ∀ e : Point, dot e e = 1 →
      (a+1+g)*y ≤ f (straight a g e) + a*(y-x) + g*(y-z))
    (p : Placement) :
    length (resultant x y z p) ≤ f p := by
  obtain ⟨e, he, hv⟩ := attain (resultant x y z p)
  rw [← hv]
  exact directional hx hy hz ha hg f hf upper e he (wire e he) p


def layout (a g t : ℝ) : Placement :=
  ((-a,0), (0,t), (1,t), (1+g,0))

theorem resultantLength (x y z a g t : ℝ) :
    length (resultant x y z (layout a g t)) =
      Real.sqrt ((a*x+y+g*z)^2 + t^2*(x-z)^2) := by
  unfold length
  congr 1
  simp [dot, resultant, layout, left, middle, right]
  ring

/-- Transport P1, eq:directional-stack. The lower bound has only one
copy of the probe loss. The projection inequality and the two wire
bounds are inputs, as is convexity for the same carrier. -/
theorem directionalStack {x y z a g t nr nc price : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : 0 < a) (hg : 0 < g)
    (hr : 0 < nr) (hc : 0 < nc)
    (f : Placement → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (upper : ∀ p, f p ≤ total x y z p)
    (wire : ∀ e : Point, dot e e = 1 →
      (a+1+g)*y ≤ f (straight a g e) + a*(y-x) + g*(y-z))
    (projection : f (layout a g t) + length (right (layout a g t)) * Real.log nc ≤ price) :
    let p := layout a g t
    let l := length (left p)
    let r := length (right p)
    let pc := l*x + y + r*(z + Real.log nr)
    Real.sqrt ((a*x+y+g*z)^2 + t^2*(x-z)^2) + r * Real.log nc ≤ price ∧
    pc - ((l-a)*x + (r-g)*z + r*Real.log (nr/nc)) ≤ price := by
  have hs := support hx hy hz ha hg f hf upper wire (layout a g t)
  rw [resultantLength] at hs
  have hflat : a*x+y+g*z ≤ Real.sqrt ((a*x+y+g*z)^2 + t^2*(x-z)^2) := by
    apply Real.le_sqrt_of_sq_le
    exact le_add_of_nonneg_right (by positivity)
  dsimp only
  rw [Real.log_div hr.ne' hc.ne']
  constructor <;> linarith

#print axioms resultantLength
#print axioms directionalStack

#print axioms length_sq
#print axioms directional
#print axioms attain
#print axioms support
#print axioms edge
#print axioms convexStep
#print axioms removeError
end WittABC.Support
