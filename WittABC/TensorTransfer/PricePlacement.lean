import WittABC.TensorTransfer.PriceGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-! Transport P1. Identify the four ordered pairs used by the supporting
inequality with the four sites of the Euclidean plane used by OpenAI. -/

noncomputable section
namespace WittABC.StackPrice
open Support

abbrev Site := EuclideanSpace ℝ (Fin 2)
def point (v : Point) : Site := !₂[v.1, v.2]
def sites (p : Placement) : Fin 4 → Site :=
  ![point p.1, point p.2.1, point p.2.2.1, point p.2.2.2]

theorem pointDist (v w : Point) : dist (point v) (point w) = length (w-v) := by
  rw [dist_comm, EuclideanSpace.dist_eq]
  simp [point, Fin.sum_univ_two, Real.dist_eq, length, dot, sq]

theorem pointBlend (x y : Point) (a b : ℝ) :
    point (a • x + b • y) = a • point x + b • point y := by
  ext i
  fin_cases i <;> simp [point]

theorem sitesBlend (p q : Placement) (a b : ℝ) :
    sites (a • p + b • q) = a • sites p + b • sites q := by
  funext i
  fin_cases i <;> simp [sites, pointBlend]

theorem pullConvex {F : (Fin 4 → Site) → ℝ} (hf : ConvexOn ℝ Set.univ F) :
    ConvexOn ℝ Set.univ (fun p => F (sites p)) := by
  refine ⟨convex_univ, ?_⟩
  intro p _ q _ a b ha hb hab
  dsimp only
  rw [sitesBlend]
  exact hf.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

theorem distances (p : Placement) :
    dist (sites p 0) (sites p 1) = length (left p) ∧
    dist (sites p 1) (sites p 2) = length (middle p) ∧
    dist (sites p 2) (sites p 3) = length (right p) ∧
    dist (sites p 0) (sites p 3) = length (p.2.2.2 - p.1) :=
  ⟨pointDist _ _, pointDist _ _, pointDist _ _, pointDist _ _⟩

theorem flatDistances {a g : ℝ} (ha : 0 < a) (hg : 0 < g)
    {e : Point} (he : dot e e = 1) :
    let u := sites (straight a g e)
    dist (u 0) (u 1) = a ∧ dist (u 1) (u 2) = 1 ∧
    dist (u 2) (u 3) = g ∧ dist (u 0) (u 3) = a+1+g := by
  obtain ⟨h1,h2,h3,h4⟩ := distances (straight a g e)
  dsimp only
  rw [h1,h2,h3,h4]
  exact straightLengths ha hg he

theorem slopeDistances (a g t : ℝ) :
    let u := sites (layout a g t)
    dist (u 0) (u 1) = leg a t ∧ dist (u 1) (u 2) = 1 ∧
    dist (u 2) (u 3) = leg g t := by
  obtain ⟨h1,h2,h3,_⟩ := distances (layout a g t)
  dsimp only
  rw [h1,h2,h3]
  exact slopingLengths a g t

/-- Moved mask sites lie on the horizontal line through L and M. -/
theorem farDistances (a g t ξ : ℝ) (hξ : 0 < ξ) :
    let u := sites (layout a g t)
    let A' := point (-ξ,t)
    let Z' := point (1+ξ,t)
    dist (u 0) A' = leg (ξ-a) t ∧ dist (u 3) Z' = leg (ξ-g) t ∧
    dist A' (u 1) = ξ ∧ dist (u 2) Z' = ξ ∧ dist A' Z' = ξ+1+ξ := by
  dsimp [sites, layout]
  simp only [pointDist, length, dot, Prod.fst_sub, Prod.snd_sub, leg]
  refine ⟨?_,?_,?_,?_,?_⟩
  · congr 1
    ring
  · congr 1
    ring
  · simpa [sub_self, sq] using Real.sqrt_sq hξ.le
  · simpa [sub_self, sq] using Real.sqrt_sq hξ.le
  · rw [show (1+ξ - -ξ)*(1+ξ - -ξ) + (t-t)*(t-t) = (ξ+1+ξ)^2 by ring]
    exact Real.sqrt_sq (by positivity)

#print axioms pointDist
#print axioms pointBlend
#print axioms sitesBlend
#print axioms pullConvex
#print axioms distances
#print axioms flatDistances
#print axioms slopeDistances
#print axioms farDistances

end WittABC.StackPrice
