import WittABC.TensorTransfer.PricePlacement
import OAI.NumberTheory.ABC.Cost.StackBoundProof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-! Transport §10, P1. Reuse the audited upper and exactly collinear
stack inequalities. Padding the carrier with a one-dimensional probe makes
the old mirror and aspect-ratio errors vanish in the collinear case.
The projection calculation adapts OpenAI's StackBoundProof.extract to this
format. The support argument then uses one fixed carrier. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC.Cost.StackBound
open scoped Classical

set_option maxHeartbeats 1500000

variable {K α D E V δ R C : Type} [Field K]

def carrier (mask : D → α) (out : E → δ) (tr : Matrix E D K) :
    Shape α D E δ Unit → K :=
  fun ((i,x,y,j),_) => if i = mask x ∧ j = out y then tr y x else 0

theorem carrierCopied (mask : D → α) (out : E → δ) (tr : Matrix E D K) :
    Copied (carrier mask out tr) mask := by
  intro i x y j u h
  by_contra hn
  simp [carrier, hn] at h

theorem carrierBlock [Fintype E] {mask : D → α} {out : E → δ} {tr : Matrix E D K}
    (hm : Balanced mask) (ho : Balanced out)
    (hc : Nat.card D = Nat.card E) (ht : HasLeftInv tr) :
    Block (carrier mask out tr) mask out tr (1 : Matrix Unit Unit K)
      (fun y _ => y) where
  entry i x y c j u := by simp [carrier]
  bal_in := hm
  bal_out := ho
  card_eq := hc
  full_transport := ht
  full_probe := ⟨1, by rw [one_mul]; congr; funext _ _; apply Subsingleton.elim⟩

variable (P : PlanePrice (trivAV K))
variable [Finite α] [Finite D] [Fintype E] [Finite δ]
variable {mask : D → α} {out : E → δ} {tr : Matrix E D K}

def value (mask : D → α) (out : E → δ) (tr : Matrix E D K) (p : Support.Placement) : ℝ :=
  P.real (layout (sites p 0) (sites p 1) (sites p 2) (sites p 3) α D E δ Unit)
    (carrier mask out tr)

theorem valueConvex (mask : D → α) (out : E → δ) (tr : Matrix E D K) :
    ConvexOn ℝ Set.univ (value P mask out tr) := by
  let L : Layout (Fin 4) (Shape α D E δ Unit) :=
    ((Layout.atom 0 α).prod ((Layout.atom 1 D).prod
      ((Layout.atom 2 E).prod (.atom 3 δ)))).prod (.atom 3 Unit)
  have h := pullConvex (P.convexOn_real L (carrier mask out tr))
  unfold value
  simpa only [L, Layout.map_prod, Layout.map_atom, layout] using h

theorem logSize (X : Type) : 0 ≤ Real.log (Nat.card X) := Real.log_natCast_nonneg _

section
variable [Nonempty α] [Nonempty D] [Nonempty δ]

theorem valueUpper (mask : D → α) (out : E → δ) (tr : Matrix E D K)
    (p : Support.Placement) :
    value P mask out tr p ≤ Support.total (Real.log (Nat.card α)) (Real.log (Nat.card D))
      (Real.log (Nat.card δ)) p := by
  obtain ⟨d1,d2,d3,_⟩ := distances p
  have hu := (stackBound P (sites p 0) (sites p 1) (sites p 2) (sites p 3)
    _ _ (carrierCopied mask out tr)).1
  rw [benchmark, fee, d1, d2, d3, show Nat.card Unit = 1 from Nat.card_unique, Nat.cast_one, Real.log_one,
      mul_zero, add_zero] at hu
  by_cases h : carrier mask out tr = 0
  · rw [value, h, P.real_zero]
    unfold Support.total Support.length
    exact add_nonneg (add_nonneg (mul_nonneg (logSize α) (Real.sqrt_nonneg _))
      (mul_nonneg (logSize D) (Real.sqrt_nonneg _))) (mul_nonneg (logSize δ) (Real.sqrt_nonneg _))
  · rw [P.val_eq_real _ h, WithBot.coe_le_coe] at hu
    unfold value Support.total
    linarith only [hu]

theorem carrierFlat (hm : Balanced mask) (ho : Balanced out)
    (hc : Nat.card D = Nat.card E) (ht : HasLeftInv tr)
    {A L M Z : Plane} (path : dist A Z = dist A L + dist L M + dist M Z) :
    ↑(fee A L M Z α D δ) ≤
      P.val (layout A L M Z α D E δ Unit) (carrier mask out tr) := by
  have mid (x : Plane) : x = (1/2 : ℝ) • x + (1/2 : ℝ) • x := by
    rw [← add_smul]
    norm_num
  have mirror : Mirror A L M Z L M L M := ⟨rfl, rfl, rfl, mid L, mid M, path⟩
  have h := (stackBound P A L M Z _ _ (carrierCopied mask out tr)).2
    mirror (carrierBlock hm ho hc ht)
  simpa [benchmark, Nat.card_unique] using h

theorem carrierWire (hm : Balanced mask) (ho : Balanced out)
    (hc : Nat.card D = Nat.card E) (ht : HasLeftInv tr)
    {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (e : Support.Point) (he : Support.dot e e = 1) :
    (a+1+g)*Real.log (Nat.card D) ≤ value P mask out tr (Support.straight a g e) +
      a*(Real.log (Nat.card D)-Real.log (Nat.card α)) +
      g*(Real.log (Nat.card D)-Real.log (Nat.card δ)) := by
  obtain ⟨h1,h2,h3,h4⟩ := flatDistances ha hg he
  let u := sites (Support.straight a g e)
  have path : dist (u 0) (u 3) = dist (u 0) (u 1) + dist (u 1) (u 2) + dist (u 2) (u 3) := by
    unfold u
    rw [h1,h2,h3,h4]
  have h := (carrierFlat P hm ho hc ht path).trans (P.val_le_real _ _)
  rw [WithBot.coe_le_coe, fee] at h
  unfold u at h
  rw [h1,h2,h3] at h
  unfold value
  linarith only [h]

include P in
theorem carrierNonzero (hm : Balanced mask) (ho : Balanced out)
    (hc : Nat.card D = Nat.card E) (ht : HasLeftInv tr) : carrier mask out tr ≠ 0 := by
  have path : dist (0 : Plane) 0 = dist (0 : Plane) 0 + dist (0 : Plane) 0 + dist (0 : Plane) 0 :=
    by simp
  have h := carrierFlat P hm ho hc ht path
  intro hz
  rw [hz, P.val_zero] at h
  exact WithBot.coe_ne_bot (bot_unique h)

end

variable [Finite V] [Fintype R] [Finite C] [Nonempty C]
variable {z : Shape α D V δ R → K} {q : Matrix R C K} {idx : E → C → V}

/-- The only operation at the last site is the left inverse of the selected
probe. The auxiliary row in the recovered carrier is a singleton. -/
theorem projectBlock (hb : Block z mask out tr q idx) (A L M Z : Plane) :
    P.val (layout A L M Z α D E δ Unit) (carrier mask out tr) +
      ↑(dist M Z * Real.log (Nat.card C)) ≤
    P.val (layout A L M Z α D V δ R) z := by
  rw [← Flat.Cap.width_pair, ← P.val_wire, ← P.val_tmul]
  obtain ⟨inv, hinv⟩ := hb.full_probe
  refine P.val_le_of_pull_contract (.atom Z R)
    (fun ((((i,x,y,j),_),c,_),r) => ((i,x,idx y c,j),r))
    (fun ((_,_,c'),r) => inv c' r)
    ?_ (Layout.At.pure (s := Z) ?_) (fun _ => trivAV_le_one _) ?_
  · rintro s u v ⟨⟨⟨⟨hi,hx,hy,hj⟩,_⟩,hc,_⟩,hr⟩
    exact ⟨⟨hi,hx,(fun h => congrArg₂ idx (hy h) (hc h)),hj⟩,hr⟩
  · intro u v h
    exact congrArg₂ inv (h.1.2.2 rfl) (h.2 rfl)
  · rintro ⟨⟨⟨i,x,y,j⟩,_⟩,c,c'⟩
    simp only [tmul_apply, carrier, wire, hb.entry]
    split
    · rw [eq_comm (a := c), ← Matrix.one_apply, ← hinv, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp

#print axioms carrierCopied
#print axioms carrierBlock
#print axioms valueConvex
#print axioms logSize
#print axioms valueUpper
#print axioms carrierFlat
#print axioms carrierWire
#print axioms carrierNonzero
#print axioms projectBlock

end WittABC.StackPrice
