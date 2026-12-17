import WittABC.TensorTransfer.PriceStack

/-! Full P1 bounds for an actual masked stack. The price, positions and
transport/probe matrices are fixed before the supporting argument. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC.Cost.StackBound
open scoped Classical

set_option maxHeartbeats 2000000

def placed (p : Support.Placement) (α D V δ R : Type) : Layout Plane (Shape α D V δ R) :=
  layout (sites p 0) (sites p 1) (sites p 2) (sites p 3) α D V δ R

abbrev size (X : Type) : ℝ := Real.log (Nat.card X)

def ceiling (a g t : ℝ) (α D δ R : Type) : ℝ :=
  leg a t * size α + size D + leg g t * (size δ + size R)

variable {K α D E V δ R C : Type} [Field K]
variable [Finite α] [Nonempty α] [Finite D] [Nonempty D] [Finite δ] [Nonempty δ]
variable [Finite V] [Fintype R] [Nonempty R]
variable (P : PlanePrice (trivAV K))
variable {mask : D → α} {z : Shape α D V δ R → K}

theorem stackUpper (hc : Copied z mask) (a g t : ℝ) :
    P.val (placed (Support.layout a g t) α D V δ R) z ≤ ↑(ceiling a g t α D δ R) := by
  obtain ⟨d1,d2,d3⟩ := slopeDistances a g t
  let u := sites (Support.layout a g t)
  have hu := (stackBound P (u 0) (u 1) (u 2) (u 3) _ _ hc).1
  unfold u at hu
  rw [benchmark, fee, d1,d2,d3,one_mul,add_assoc] at hu
  unfold placed ceiling size
  rw [mul_add]
  exact hu

variable [Fintype E] [Finite C] [Nonempty C]
variable {out : E → δ} {tr : Matrix E D K} {q : Matrix R C K} {idx : E → C → V}

omit [Nonempty R] in
theorem projection (hb : Block z mask out tr q idx) (p : Support.Placement) :
    z ≠ 0 ∧ value P mask out tr p + Support.length (Support.right p)*size C ≤
      P.real (placed p α D V δ R) z := by
  have hp := projectBlock P hb (sites p 0) (sites p 1) (sites p 2) (sites p 3)
  have hn := carrierNonzero P hb.bal_in hb.bal_out hb.card_eq hb.full_transport
  rw [P.val_eq_real _ hn, ← WithBot.coe_add, (distances p).2.2.1] at hp
  have hz : z ≠ 0 := by
    intro h
    rw [h, P.val_zero] at hp
    exact WithBot.coe_ne_bot (bot_unique hp)
  rw [P.val_eq_real _ hz, WithBot.coe_le_coe] at hp
  exact ⟨hz, hp⟩

/-- Equation eq:directional-stack. Its carrier convexity, upper wire budget,
flat retrieval and probe projection have all been discharged. -/
theorem directionalStack (hb : Block z mask out tr q idx)
    {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (t : ℝ) :
    let price := P.real (placed (Support.layout a g t) α D V δ R) z
    z ≠ 0 ∧
    Real.sqrt ((a*size α + size D + g*size δ)^2 + t^2*(size α-size δ)^2) +
      leg g t * size C ≤ price ∧
    ceiling a g t α D δ R - ((leg a t - a)*size α + (leg g t - g)*size δ +
      leg g t * Real.log ((Nat.card R : ℝ)/Nat.card C)) ≤ price := by
  obtain ⟨hne, hp⟩ := projection P hb (Support.layout a g t)
  have hr : (0 : ℝ) < Nat.card R := by exact_mod_cast Nat.card_pos
  have hc : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos
  have h := Support.directionalStack (logSize α) (logSize D) (logSize δ) ha hg hr hc
    (value P mask out tr) (valueConvex P mask out tr) (valueUpper P mask out tr)
    (carrierWire P hb.bal_in hb.bal_out hb.card_eq hb.full_transport ha hg) hp
  obtain ⟨d1,_,d3⟩ := slopingLengths a g t
  dsimp only at h
  rw [d1, d3] at h
  exact ⟨hne,h⟩

#print axioms stackUpper
#print axioms projection
#print axioms directionalStack

end WittABC.StackPrice
