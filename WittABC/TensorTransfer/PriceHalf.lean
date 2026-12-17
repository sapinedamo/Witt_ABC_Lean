import WittABC.TensorTransfer.PriceCopy

/-! Transport, prop:stack-half and the lower price in §13. Both mask
copying costs are paid at the original, fixed price of the stack. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC.Cost.StackBound
open scoped Classical

set_option maxHeartbeats 2000000

variable {K α D E V δ R C : Type} [Field K]
variable [Finite α] [Nonempty α] [Finite D] [Nonempty D] [Finite δ] [Nonempty δ]
variable [Fintype E] (P : PlanePrice (trivAV K))
variable {mask : D → α} {out : E → δ} {tr : Matrix E D K}

theorem carrierHalf (hm : Balanced mask) (ho : Balanced out)
    (hc : Nat.card D = Nat.card E) (ht : HasLeftInv tr)
    {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (t : ℝ) :
    size D + (leg a t + a)/2 * size α + (leg g t + g)/2 * size δ ≤
      value P mask out tr (Support.layout a g t) := by
  apply halfByCopy ha hg (logSize α) (logSize δ)
  intro ξ hξ _
  let u := sites (Support.layout a g t)
  let A' := point (-ξ,t)
  let Z' := point (1+ξ,t)
  obtain ⟨d1,d2,d3⟩ := slopeDistances a g t
  obtain ⟨e1,e2,e3,e4,e5⟩ := farDistances a g t ξ (lt_trans ha hξ)
  have path : dist A' Z' = dist A' (u 1) + dist (u 1) (u 2) + dist (u 2) Z' := by
    unfold A' Z' u
    rw [e5,e3,d2,e4]
  have flat := carrierFlat P hm ho hc ht path
  have left := copyLeft P mask out tr (u 0) (u 1) (u 2) (u 3) A'
  have right := copyRight P mask out tr A' (u 1) (u 2) (u 3) Z'
  have h := flat.trans (right.trans (add_le_add left le_rfl))
  rw [P.val_eq_real _ (carrierNonzero P hm ho hc ht), ← WithBot.coe_add,
    ← WithBot.coe_add, WithBot.coe_le_coe, fee, dist_comm (u 1) A', dist_comm (u 3) (u 2)] at h
  unfold A' Z' u at h
  rw [e1,e2,e3,e4,d1,d2,d3,one_mul] at h
  exact h

variable [Finite V] [Fintype R] [Nonempty R] [Finite C] [Nonempty C]
variable {z : Shape α D V δ R → K} {q : Matrix R C K} {idx : E → C → V}

theorem stackHalf (hb : Block z mask out tr q idx)
    {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (t : ℝ) :
    z ≠ 0 ∧ ceiling a g t α D δ R -
      ((leg a t - a)*size α + (leg g t - g)*size δ)/2 -
      leg g t * Real.log ((Nat.card R : ℝ)/Nat.card C) ≤
        P.real (placed (Support.layout a g t) α D V δ R) z := by
  obtain ⟨hne, hp⟩ := projection P hb (Support.layout a g t)
  have hr : (0 : ℝ) < Nat.card R := by exact_mod_cast Nat.card_pos
  have hc : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos
  have hw := carrierHalf P hb.bal_in hb.bal_out hb.card_eq hb.full_transport ha hg t
  rw [(slopingLengths a g t).2.2] at hp
  refine ⟨hne, ?_⟩
  rw [ceiling, Real.log_div hr.ne' hc.ne']
  unfold size at *
  linarith only [hp,hw]

/-- The full local interval for a stack, including the probe aspect ratio.
No distance error from the older mirror argument remains. -/
theorem effectiveStack (hb : Block z mask out tr q idx) (hz : Copied z mask)
    {a g n B lambdaR t : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hn : 0 ≤ n) (hB : 0 ≤ B) (hpos : 0 ≤ lambdaR)
    (him : size α ≤ n*B) (hom : size δ ≤ lambdaR*n*g*B)
    (hq : Real.log ((Nat.card R : ℝ)/Nat.card C) ≤ n)
    (ht : t^2 ≤ 1) (hsmall : (g+1)*n ≤ 0.001*(n*t^2*B)) :
    let price := P.real (placed (Support.layout a g t) α D V δ R) z
    z ≠ 0 ∧ ceiling a g t α D δ R - ((1/a + lambdaR)/4 + 0.001)*(n*t^2*B) ≤ price ∧
      price ≤ ceiling a g t α D δ R := by
  obtain ⟨hne, hl⟩ := stackHalf P hb ha hg t
  have h := effectiveLoss ha hg hn hB hpos him hom hq ht hsmall
  have hu := stackUpper P hz a g t
  rw [P.val_eq_real _ hne, WithBot.coe_le_coe] at hu
  refine ⟨hne, ?_, hu⟩
  linarith only [h,hl]

#print axioms carrierHalf
#print axioms stackHalf
#print axioms effectiveStack

end WittABC.StackPrice
