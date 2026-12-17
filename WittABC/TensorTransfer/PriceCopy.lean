import WittABC.TensorTransfer.PriceDirection
import OAI.NumberTheory.ABC.Cost.Switch

/-! Transport §10, prop:stack-half. Copy a mask value known at two
sites to a new site, then sum out the old copy. Each contraction has just
one surviving summand. This avoids any extra factor from the mask size. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.ABC.Cost (copy_filter_bound)
open scoped Classical

set_option maxHeartbeats 1800000

variable {K X I : Type} [Field K] (P : PlanePrice (trivAV K))

/-- A local mask at A, known on the support at B, may be relocated to C.
The map replace updates the old copy while leaving the remaining legs fixed. -/
theorem relocate [Finite X] [Finite I] [Nonempty I] {L L' : Layout Plane X}
    {A B C : Plane} {T : X → K} (f g : X → I) (replace : X → I → X)
    (hf : L.At A f) (hg : L.At B g) (hc : L'.At C f)
    (hfg : ∀ x, T x ≠ 0 → f x = g x)
    (hl : (L'.prod (.atom A I)).Local L (fun x => replace x.1 x.2))
    (hr : ∀ x i, f (replace x i) = i) (hid : ∀ x, replace x (f x) = x) :
    P.val L' T ≤ P.val L T + ↑((dist A C + dist B C - dist A B)/2 * size I) := by
  let := Fintype.ofFinite I
  let M := L.prod (Layout.atom C I)
  let U : X × I → K := fun x => if f x.1 = x.2 then T x.1 else 0
  have hu : P.val M U ≤ P.val M (T ∘ Prod.fst) +
      ↑((dist A C + dist B C - dist A B)/2 * Real.log (Fintype.card I)) :=
    copy_filter_bound (a := A) (b := B) (c := C)
      (f := f ∘ Prod.fst) (g := g ∘ Prod.fst) (h := Prod.snd) P
      (fun _ _ h => hf _ _ h.1) (fun _ _ h => hg _ _ h.1) (fun _ _ h => h.2 rfl)
      (fun x => hfg x.1) (fun _ => rfl)
  have hd : P.val M (T ∘ Prod.fst) ≤ P.val L T := P.val_pull_le _ (fun _ _ _ h => h.1)
  rw [size, Nat.card_eq_fintype_card]
  refine le_trans ?_ (hu.trans (add_le_add hd le_rfl))
  refine P.val_le_of_pull_contract (.atom A I) (fun x => (replace x.1 x.2, f x.1))
    (fun _ => 1) ?_ (Layout.pure_const ..) (fun _ => trivAV_le_one _) ?_
  · intro s x y h
    refine ⟨hl s h, ?_⟩
    intro heq
    subst s
    exact hc _ _ h.1
  · intro x
    simp [U, hr, hid]

variable {α D E δ : Type} [Finite α] [Nonempty α] [Finite D] [Fintype E] [Finite δ] [Nonempty δ]
variable (mask : D → α) (out : E → δ) (tr : Matrix E D K)

omit [Nonempty δ] in
theorem copyLeft (A L M Z A' : Plane) :
    P.val (layout A' L M Z α D E δ Unit) (carrier mask out tr) ≤
      P.val (layout A L M Z α D E δ Unit) (carrier mask out tr) +
        ↑((dist A A' + dist L A' - dist A L)/2 * size α) := by
  refine relocate P (A := A) (B := L) (C := A')
    (fun x => x.1.1) (fun x => mask x.1.2.1)
    (fun x i => ((i,x.1.2),x.2))
    (fun _ _ h => h.1.1 rfl) (fun _ _ h => congrArg mask (h.1.2.1 rfl))
    (fun _ _ h => h.1.1 rfl) ?_ ?_ (fun _ _ => rfl) (fun _ => rfl)
  · rintro ⟨⟨i,x,y,j⟩,u⟩ h
    exact carrierCopied mask out tr i x y j u h
  · intro _ _ _ h
    exact ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩

omit [Nonempty α] in
theorem copyRight (A L M Z Z' : Plane) :
    P.val (layout A L M Z' α D E δ Unit) (carrier mask out tr) ≤
      P.val (layout A L M Z α D E δ Unit) (carrier mask out tr) +
        ↑((dist Z Z' + dist M Z' - dist Z M)/2 * size δ) := by
  refine relocate P (A := Z) (B := M) (C := Z')
    (fun x => x.1.2.2.2) (fun x => out x.1.2.2.1)
    (fun x j => ((x.1.1,x.1.2.1,x.1.2.2.1,j),x.2))
    (fun _ _ h => h.1.2.2.2 rfl) (fun _ _ h => congrArg out (h.1.2.2.1 rfl))
    (fun _ _ h => h.1.2.2.2 rfl) ?_ ?_ (fun _ _ => rfl) (fun _ => rfl)
  · rintro ⟨⟨i,x,y,j⟩,u⟩ h
    change j = out y
    by_contra hn
    simp [carrier, hn] at h
  · intro _ _ _ h
    exact ⟨⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2.1,h.2⟩,fun _ => Subsingleton.elim ..⟩

#print axioms relocate
#print axioms copyLeft
#print axioms copyRight

end WittABC.StackPrice
