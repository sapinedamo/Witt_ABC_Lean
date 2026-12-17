import WittABC.Project11.JointExclusionH16

/-! Positive slots in the order of integration in Height §6. -/
noncomputable section
namespace WittABC.Project11.Joint
open Finset Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open MeasureTheory WittABC.Project11.Moment
open scoped ENNReal

open WittABC.Project11.ReflectionH16

structure Slot where
  j : ℕ
  rate : ℕ
  a : ℝ
  b : ℝ

def slope (i : ℕ) : ℝ :=
  if i ∈ doubles then 2 else if i ∈ indices then 1/2 else 1

def Slot.scale (v : Slot) := v.a - v.b

def Slot.Valid (v : Slot) : Prop :=
  0 < v.scale ∧ 0 < v.rate ∧ (v.j:ℝ) * v.scale = (v.rate:ℝ)/3 ∧
    v.a-2*v.b = slope v.j * v.scale

def run (L : List Slot) : Event :=
  L.foldr (fun v => applySlot v.rate v.a v.b) empty

def fixed : List Slot :=
  later.map (fun i => ⟨2*i,6*i,0,-1⟩) ++ [⟨6,18,0,-1⟩]

def innerSlot (r : ℕ) : Slot :=
  if r ≤ 48 then ⟨r/2-1,r-2,1,1/3⟩ else ⟨r/3,r,1,0⟩

def order (s : ℕ) : List Slot :=
  fixed ++ (innerRates s).map innerSlot ++ [⟨1,6,3,1⟩,⟨2,6,0,-1⟩]

end WittABC.Project11.Joint
