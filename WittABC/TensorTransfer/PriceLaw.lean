import WittABC.TensorTransfer.PriceResidue
import WittABC.TensorTransfer.PriceSharp

/-! Transport §10, common rational price. The existential witness
precedes every choice of list, format, placement and selected block. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

set_option maxHeartbeats 2000000

def StackLaw (P : ColdPrice ℚ) : Prop :=
  ∀ {α D δ R C : Type} [Finite α] [Nonempty α] [Fintype D] [Nonempty D]
    [Finite δ] [Nonempty δ] [Fintype R] [Nonempty R] [Finite C] [Nonempty C]
    {n N : ℕ} (m : D → α) (o : D → δ) (A : Fin N → Fin n → Matrix D D ℤ)
    (Q : Probes N R C ℚ) {a g : ℝ} (_ha : 0 < a) (_hg : 0 < g) (t : ℝ),
    let z := array m o (fun i j => (A i j).map (Int.castRingHom ℚ)) Q
    let J := arrayLayout a g t n N α D δ R C
    let pc := budget n a g t α D δ R
    let x := (n : ℝ)*size α
    let y := (n : ℝ)*size D
    let w := (n : ℝ)*size δ
    P.val J z ≤ ↑pc ∧
      ∀ i l, Balanced m → Balanced o → (∀ j, (A i j).det ≠ 0) → HasLeftInv (Q i l) →
      z ≠ 0 ∧
      Real.sqrt ((a*x + y + g*w)^2 + t^2*(x-w)^2) + leg g t*size C ≤ P.real J z ∧
      pc - ((leg a t-a)*x + (leg g t-g)*w)/2 -
        leg g t*Real.log ((Nat.card R : ℝ)/Nat.card C) ≤ P.real J z

theorem stackLaw (P : ColdPrice ℚ) : StackLaw P := by
  intro α D δ R C _ _ _ _ _ _ _ _ _ _ n N m o A Q a g ha hg t z J pc x y w
  constructor
  · have h := stackUpper P.toPrice
      (arrayCopied m o (fun i j => (A i j).map (Int.castRingHom ℚ)) Q) a g t
    simp only [ceiling,sizeTuples] at h
    exact h
  · intro i l hm ho hA hQ
    have h := arrayDirection P.toPrice hm ho hA hQ ha hg t
    have h' := stackHalf P.toPrice (arrayBlock hm ho hA hQ) ha hg t
    simp only [ceiling,sizeTuples] at h'
    exact ⟨h.1,h.2.1,h'.2⟩

#print axioms stackLaw

end WittABC.StackPrice
