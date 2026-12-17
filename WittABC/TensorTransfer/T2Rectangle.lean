import OAI.NumberTheory.ABC.Cost.Scene
import OAI.NumberTheory.ABC.Cost.TailCuts
import OAI.NumberTheory.ABC.Cost.UpperMatrix
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
import WittABC.TensorTransfer.T2Budget

/-!
# Midpoint and packet motion with a freely chosen left gap
Transport §12. Adapted from OpenAI, ABC/Cost/TailRectangle.lean at
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0,
Vendor/OpenAI/LICENSE). The private midpoint and wire arguments below
are reused from that file. The final motion, gap distance, mask wires
and budget use the modified parameters. The source file is unchanged.
-/
noncomputable section
namespace WittABC.TensorTransfer
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.Tensor
open Scene (pt)
open Real (exp log)
set_option maxHeartbeats 1800000

namespace Rectangle

variable {A L M T F : Type}

abbrev quad {S : Type} (a l m t : S) : Layout S (A × L × M × T) :=
  (Layout.atom a _).prod ((Layout.atom l _).prod ((Layout.atom m _).prod (.atom t _)))

theorem map_quad {S S' : Type} (f : S → S') (a l m t : S) :
    (quad a l m t : Layout S (A × L × M × T)).map f =
      quad (f a) (f l) (f m) (f t) := by
  simp only [quad, Layout.map_prod, Layout.map_atom]

variable [Field F] [Fintype A] [Fintype L] [Fintype M] [Fintype T]
variable (R : UpperPrice F)

include R

/-- Horizontal collapse has price bounded by the hcut rank. -/
theorem cheap_horizontal (x y : Plane) {Z : A × L × M × T → F} {h : ℝ}
    (hh : (hcut Z).rank ≤ exp h) :
    R.Cheap (quad x x y y) Z (dist y x * h) := by
  refine (R.matrix_of_rank_le y x hh).of_pull
    (fun (a, l, m, t) => ((m, t), (a, l))) ?_ (fun _ => rfl)
  intro _ _ _ r
  exact ⟨fun e => Prod.ext (r.2.2.1 e) (r.2.2.2 e), fun e => Prod.ext (r.1 e) (r.2.1 e)⟩

/-- Vertical collapse has price bounded by the vcut rank. -/
theorem cheap_vertical (x y : Plane) {Z : A × L × M × T → F} {v : ℝ}
    (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap (quad x y y x) Z (dist y x * v) := by
  refine (R.matrix_of_rank_le y x hv).of_pull
    (fun (a, l, m, t) => ((l, m), (a, t))) ?_ (fun _ => rfl)
  intro _ _ _ r
  exact ⟨fun e => Prod.ext (r.2.1 e) (r.2.2.1 e), fun e => Prod.ext (r.1 e) (r.2.2.2 e)⟩

/-- Midpoint step on the rectangle itself. We take nonnegative height here. -/
theorem cheap_mid (s : Scene) (ht : 0 ≤ s.t) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w) (hn : Nat.card (A × L × M × T) ≤ n)
    {Z : A × L × M × T → F} {h v : ℝ}
    (hh : (hcut Z).rank ≤ exp h) (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap (quad s.L0 s.L s.M s.M0) Z (h + s.t * v + log 2) := by
  let layout : Layout (ℝ × ℝ) (A × L × M × T) :=
    quad (0, 0) (0, s.t) (1, s.t) (1, 0)
  let horizontal : ℝ × ℝ → Plane := fun z => pt (2 * z.1) 0
  let vertical : ℝ × ℝ → Plane := fun z => pt 0 (2 * z.2)
  have dx : dist (pt 2 0) (pt 0 0) = 2 := by
    rw [dist_comm, Scene.dist_pt]
    simp
  have dy : dist (pt 0 (2 * s.t)) (pt 0 0) = 2 * s.t := by
    rw [dist_comm, Scene.dist_pt]
    simpa using Real.sqrt_sq (by positivity : 0 ≤ 2 * s.t)
  have horiz_layout : layout.map horizontal =
      quad (pt 0 0) (pt 0 0) (pt 2 0) (pt 2 0) := by
    simp only [layout, map_quad, horizontal, mul_zero, mul_one]
  have horiz : R.Cheap (layout.map horizontal) Z (2 * h) := by
    simpa only [horiz_layout, dx] using cheap_horizontal R (pt 0 0) (pt 2 0) hh
  have vert : R.Cheap (layout.map vertical) Z (2 * s.t * v) := by
    simpa only [layout, map_quad, vertical, mul_zero, dy] using
      cheap_vertical R (pt 0 0) (pt 0 (2 * s.t)) hv
  let sites : Finset Plane := {pt 2 0, pt 0 0}
  have supp : (layout.map horizontal).supp ⊆ (sites : Set Plane) := by
    rw [horiz_layout]
    unfold quad
    repeat' first
      | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
      | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
    all_goals simp [sites]
  have width : Flat.width sites = 2 := (Flat.Cap.width_pair ..).trans dx
  have middle := mid vert horiz (by simp [sites]) supp (width.le.trans hw) hn
  have point (x y : ℝ) :
      ((2 : ℝ)⁻¹ • vertical + (2 : ℝ)⁻¹ • horizontal) (x, y) = pt x y := by
    ext i
    fin_cases i <;> simp [horizontal, vertical, Scene.pt]
  rw [width] at middle
  simp only [layout, map_quad, point] at middle
  exact middle.mono (by linarith only)

theorem move {a l m t : Plane} (a' t' : Plane) {Z : A × L × M × T → F} {b : ℝ}
    (hc : R.Cheap (quad a l m t) Z b) :
    R.Cheap (quad a' l m t') Z
      (b + (dist a a' * log (Nat.card A) + dist t t' * log (Nat.card T))) := by
  -- Tensor with wires a-a' and t-t'; sum the shared packet indices at
  -- their old positions, exposing them at the outer ends of the wires.
  refine (hc.tmul ((R.wire a a' A).tmul (R.wire t t' T))).of_pull_contract
    ((Layout.atom a A).prod (.atom t T))
    (fun ((i', x, y, j'), (i, j)) => ((i, x, y, j), (i, i'), (j, j'))) (fun _ => 1)
    ?_ (Layout.pure_const ..) ?_
  · intro _ _ _ h
    exact ⟨⟨h.2.1, h.1.2.1, h.1.2.2.1, h.2.2⟩, ⟨h.2.1, h.1.1⟩, h.2.2, h.1.2.2.2⟩
  · rintro ⟨i, x, y, j⟩
    classical
    simp [Fintype.sum_prod_type, OAI.NumberTheory.Transcendence.Tensor.wire]


/-- The left packet moves from (0,0) to (-a,0). -/
theorem shortened (s : Scene) {a : ℝ} (ha : 0 ≤ a)
    (ht : 0 ≤ s.t) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w) (hn : Nat.card (A × L × M × T) ≤ n)
    {Z : A × L × M × T → F} {h v : ℝ}
    (hh : (hcut Z).rank ≤ exp h) (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap (quad (pt (-a) 0) s.L s.M s.T)
      Z (h + s.t * v + log 2 + (a*log (Fintype.card A) + s.g * log (Fintype.card T))) := by
  have hc := cheap_mid R s ht mid hw hn hh hv
  have hdist : dist s.L0 (pt (-a) 0) = a := by
    rw [dist_comm, Scene.L0, Scene.dist_pt]
    simp [Real.sqrt_sq ha]
  simpa only [hdist, s.dist_M0T, Nat.card_eq_fintype_card] using move R (pt (-a) 0) s.T hc

#print axioms map_quad
#print axioms cheap_horizontal
#print axioms cheap_vertical
#print axioms cheap_mid
#print axioms move
#print axioms shortened
end Rectangle
end WittABC.TensorTransfer
