import WittABC.TensorTransfer.PriceArray
import OAI.NumberTheory.ABC.Cost.Copy

/-! Transport §§10 and 13. Adapt ABC.Cost.Geometry to a free left
gap. The support integral gives the exact cost of adding L, hence the
partial bonus at A, M and Z for the scaled array layout. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ABC.Cost (Bonus bonus_insert)
open MeasureTheory Flat Cap
open scoped Classical RealInnerProductSpace

set_option maxHeartbeats 1800000

def fullSites (u : Fin 4 → Plane) : Finset Plane :=
  insert (u 1) {u 0,u 2,u 3}

theorem siteSupport (a g t : ℝ) (n N : ℕ) (α D δ R C : Type) :
    (arrayLayout a g t n N α D δ R C).supp ⊆ fullSites (sites (Support.layout a g t)) := by
  unfold arrayLayout placed OAI.NumberTheory.ABC.Cost.StackBound.layout fullSites
  repeat' first
  | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
  | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp

variable {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (t : ℝ)

include ha hg

theorem siteSupportIdentity (v : Plane) :
    let u := sites (Support.layout a g t)
    Cap.support (fullSites u) v + Cap.support {u 0,u 2} v =
      Cap.support {u 0,u 2,u 3} v + Cap.support {u 0,u 2,u 1} v := by
  let u := sites (Support.layout a g t)
  dsimp only
  change Cap.support (fullSites u) v + Cap.support {u 0,u 2} v =
    Cap.support {u 0,u 2,u 3} v + Cap.support {u 0,u 2,u 1} v
  rw [show fullSites u = {u 1,u 3,u 0,u 2} by ext; simp [fullSites]; tauto]
  rw [show ({u 0,u 2,u 3} : Finset Plane) = {u 3,u 0,u 2} by ext; simp; tauto]
  rw [show ({u 0,u 2,u 1} : Finset Plane) = {u 1,u 0,u 2} by ext; simp; tauto]
  rw [ins (Finset.insert_nonempty ..), ins (Finset.insert_nonempty ..),
      ins (Finset.insert_nonempty ..)]
  rcases le_total 0 (v 0) with hv | hv
  · have hl : ⟪u 1, v⟫ ≤ Cap.support {u 0,u 2} v := by
      refine le_trans ?_ (le_support (show u 2 ∈ ({u 0,u 2} : Finset Plane) by simp) v)
      simp [u, sites, Support.layout, point, PiLp.inner_apply, Fin.sum_univ_two, hv]
    rw [max_eq_right (hl.trans (le_max_right ..)), max_eq_right hl]
  · have hz : ⟪u 3, v⟫ ≤ Cap.support {u 0,u 2} v := by
      refine le_trans ?_ (le_support (show u 0 ∈ ({u 0,u 2} : Finset Plane) by simp) v)
      simp [u, sites, Support.layout, point, PiLp.inner_apply, Fin.sum_univ_two]
      linarith only [hv, mul_nonpos_of_nonpos_of_nonneg hv hg.le,
        mul_nonpos_of_nonpos_of_nonneg hv ha.le]
    rw [max_eq_right hz, add_comm]

theorem widthIncrement :
    let u := sites (Support.layout a g t)
    width (fullSites u) = width {u 0,u 2,u 3} +
      (dist (u 0) (u 1) + dist (u 2) (u 1) - dist (u 0) (u 2))/2 := by
  let u := sites (Support.layout a g t)
  have hw : width (fullSites u) + dist (u 0) (u 2) =
      width {u 0,u 2,u 3} + width {u 0,u 2,u 1} := by
    rw [← width_pair, width_eq, width_eq, width_eq, width_eq, ← mul_add, ← mul_add,
      ← integral_add (Cap.integrable _) (Cap.integrable _),
      ← integral_add (Cap.integrable _) (Cap.integrable _)]
    exact congrArg _ (integral_congr_ae (.of_forall (siteSupportIdentity ha hg t)))
  have ht := width_triangle (u 0) (u 2) (u 1)
  rw [perim3, dist_comm (u 1) (u 0)] at ht
  dsimp only
  unfold u at hw ht
  linarith only [hw,ht]

theorem partialBonus :
    let u := sites (Support.layout a g t)
    Bonus (fullSites u) {u 0,u 2,u 3} := by
  let u := sites (Support.layout a g t)
  exact @bonus_insert {u 0,u 2,u 3} (u 0) (u 2) (u 1)
    (by simp) (by simp) (widthIncrement ha hg t)

/-- Distances and width formulas for the same four sites used by the
stack, including a gap a different from 1. -/
theorem widthFormulas :
    let u := sites (Support.layout a g t)
    dist (u 0) (u 3) = a+1+g ∧
    width {u 0,u 2,u 3} = (leg (a+1) t + leg g t + (a+1+g))/2 ∧
    width (fullSites u) = (leg a t + 1 + leg g t + (a+1+g))/2 := by
  let u := sites (Support.layout a g t)
  have hR : dist (u 0) (u 3) = a+1+g := by
    change dist (point (-a,0)) (point (1+g,0)) = _
    rw [pointDist]
    simp only [Support.length, Support.dot, Prod.fst_sub, Prod.snd_sub]
    rw [show (1+g - -a)*(1+g - -a) + (0-0)*(0-0) = (a+1+g)^2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hM : dist (u 0) (u 2) = leg (a+1) t := by
    change dist (point (-a,0)) (point (1,t)) = _
    rw [pointDist]
    simp [Support.length, Support.dot, leg, sq, add_comm]
  obtain ⟨h1,h2,h3⟩ := slopeDistances a g t
  have ht := width_triangle (u 0) (u 2) (u 3)
  rw [perim3, dist_comm (u 3) (u 0), hR, hM] at ht
  unfold u at ht
  rw [h3] at ht
  refine ⟨hR,ht,?_⟩
  unfold u at hM
  rw [widthIncrement ha hg t, ht, hM, h1, dist_comm _ (sites (Support.layout a g t) 1), h2]
  ring

#print axioms siteSupport
#print axioms siteSupportIdentity
#print axioms widthIncrement
#print axioms partialBonus
#print axioms widthFormulas

end WittABC.StackPrice
