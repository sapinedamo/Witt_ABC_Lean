import WittABC.TensorTransfer.PriceHalf
import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker

/-! Transport §10, arrays and the residue test. Product transport, paired
mask, position, alternative, row and column are explicit. The proofs of
balance and inverse adapt ABC.Cost.StackBoundApply to arbitrary scales. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Classical

set_option maxHeartbeats 1500000

variable {K α D δ R C : Type} {n N : ℕ}

abbrev Middle (n N : ℕ) (D C : Type) := Fin N × Fin 3 × (Fin n → D) × C

abbrev Format (n N : ℕ) (α D δ R C : Type) :=
  Shape (Fin n → α) (Fin n → D) (Middle n N D C) (Fin n → δ) R

abbrev Probes (N : ℕ) (R C K : Type) := Fin N → Fin 3 → Matrix R C K

def array [CommRing K] (m : D → α) (o : D → δ)
    (A : Fin N → Fin n → Matrix D D K) (Q : Probes N R C K) :
    Format n N α D δ R C → K :=
  fun ((a,x,(i,l,y,c),b),r) =>
    if a = m ∘ x ∧ b = o ∘ y then (∏ j, A i j (y j) (x j))*Q i l r c else 0

theorem arrayMap {S : Type} [CommRing K] [CommRing S] (f : K →+* S)
    (m : D → α) (o : D → δ) (A : Fin N → Fin n → Matrix D D K) (Q : Probes N R C K) :
    f ∘ array m o A Q =
      array m o (fun i j => (A i j).map f) (fun i l => (Q i l).map f) := by
  funext ⟨⟨a,x,⟨i,l,y,c⟩,b⟩,r⟩
  simp [array,apply_ite f,map_prod]

theorem arrayCopied [CommRing K] (m : D → α) (o : D → δ)
    (A : Fin N → Fin n → Matrix D D K) (Q : Probes N R C K) :
    Copied (array m o A Q) (fun x => m ∘ x) := by
  rintro a x ⟨i,l,y,c⟩ b r
  simp only [array]
  split
  · rename_i h
    exact fun _ => h.1
  · exact fun h => (h rfl).elim

theorem balancedTuples {m : D → α} (h : Balanced m) (n : ℕ) :
    Balanced (fun x : Fin n → D => m ∘ x) := by
  obtain ⟨I,_,_,e,he⟩ := h
  exact ⟨Fin n → I, inferInstance, inferInstance,
    (Equiv.piCongrRight (fun _ => e)).trans (.arrowProdEquivProdArrow _ _ _),
    fun _ => funext (fun _ => he _)⟩

theorem sizeTuples (α : Type) [Finite α] (n : ℕ) : size (Fin n → α) = n*size α := by
  rw [size,size,Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow]

variable [Field K] [Fintype D] [Fintype R]

theorem leftInv {I J : Type} [Fintype I] [DecidableEq J]
    {T : Matrix I J K} (h : ∃ S : Matrix J I K, S * T = 1) : HasLeftInv T := by
  obtain ⟨S,hS⟩ := h
  refine ⟨S, ?_⟩
  rw [hS]
  congr
  funext _ _
  exact Subsingleton.elim ..

theorem transportInv [CharZero K] (A : Fin n → Matrix D D ℤ)
    (hA : ∀ j, (A j).det ≠ 0) :
    HasLeftInv (piKronecker fun j => (A j).map (Int.castRingHom K)) := by
  apply leftInv
  apply IsUnit.exists_left_inv
  apply isUnit_piKronecker
  intro j
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change ((Int.castRingHom K).mapMatrix _).det ≠ 0
  rw [← RingHom.map_det, Int.coe_castRingHom]
  exact Int.cast_ne_zero.mpr (hA j)

variable {m : D → α} {o : D → δ} {A : Fin N → Fin n → Matrix D D ℤ}
variable {Q : Probes N R C K} {i : Fin N} {l : Fin 3}

theorem arrayBlock [CharZero K] (hm : Balanced m) (ho : Balanced o)
    (hA : ∀ j, (A i j).det ≠ 0) (hQ : HasLeftInv (Q i l)) :
    Block (array m o (fun i j => (A i j).map (Int.castRingHom K)) Q)
      (fun x => m ∘ x) (fun y => o ∘ y)
      (piKronecker fun j => (A i j).map (Int.castRingHom K)) (Q i l)
      (fun y c => (i,l,y,c)) where
  entry _ _ _ _ _ _ := by
    simp only [array]
    split <;> rfl
  bal_in := balancedTuples hm n
  bal_out := balancedTuples ho n
  card_eq := rfl
  full_transport := transportInv _ hA
  full_probe := hQ

variable [CharZero K] [Finite α] [Nonempty α] [Nonempty D] [Finite δ] [Nonempty δ]
variable [Finite C] [Nonempty C] [Nonempty R] (P : PlanePrice (trivAV K))

def budget (n : ℕ) (a g t : ℝ) (α D δ R : Type) : ℝ :=
  leg a t * (n*size α) + n*size D + leg g t * (n*size δ + size R)

def arrayLayout (a g t : ℝ) (n N : ℕ) (α D δ R C : Type) :
    Layout Plane (Format n N α D δ R C) :=
  placed (Support.layout a g t) (Fin n → α) (Fin n → D) (Middle n N D C) (Fin n → δ) R

/-- Apply the directional support theorem to the actual array.
The index of the full block is arbitrary. -/
theorem arrayDirection (hm : Balanced m) (ho : Balanced o)
    (hA : ∀ j, (A i j).det ≠ 0) (hQ : HasLeftInv (Q i l))
    {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (t : ℝ) :
    let z := array m o (fun i j => (A i j).map (Int.castRingHom K)) Q
    let price := P.real (arrayLayout a g t n N α D δ R C) z
    z ≠ 0 ∧
    Real.sqrt ((a*(n*size α) + n*size D + g*(n*size δ))^2 +
      t^2*(n*size α-n*size δ)^2) + leg g t * size C ≤ price ∧
    budget n a g t α D δ R - ((leg a t - a)*(n*size α) + (leg g t - g)*(n*size δ) +
      leg g t * Real.log ((Nat.card R : ℝ)/Nat.card C)) ≤ price := by
  have h := directionalStack P (arrayBlock hm ho hA hQ) ha hg t
  simp only [ceiling, sizeTuples] at h
  exact h

/-- Lower and upper estimates for an explicit product stack. -/
theorem arrayPrice (hm : Balanced m) (ho : Balanced o)
    (hA : ∀ j, (A i j).det ≠ 0) (hQ : HasLeftInv (Q i l))
    {a g B lambdaR t : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hB : 0 ≤ B) (hpos : 0 ≤ lambdaR)
    (him : size α ≤ B) (hom : size δ ≤ lambdaR*g*B)
    (hq : Real.log ((Nat.card R : ℝ)/Nat.card C) ≤ n)
    (ht : t^2 ≤ 1) (hsmall : g+1 ≤ 0.001*(t^2*B)) :
    let z := array m o (fun i j => (A i j).map (Int.castRingHom K)) Q
    let price := P.real (arrayLayout a g t n N α D δ R C) z
    z ≠ 0 ∧ budget n a g t α D δ R - ((1/a + lambdaR)/4 + 0.001)*(n*t^2*B) ≤ price ∧
      price ≤ budget n a g t α D δ R := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h := effectiveStack P (arrayBlock hm ho hA hQ) (arrayCopied _ _ _ _)
    ha hg hn hB hpos
    (by rw [sizeTuples]; exact mul_le_mul_of_nonneg_left him hn)
    (by rw [sizeTuples]; linarith only [mul_le_mul_of_nonneg_left hom hn])
    hq ht (by linarith only [mul_le_mul_of_nonneg_left hsmall hn])
  simp only [ceiling, sizeTuples] at h
  exact h

#print axioms arrayMap
#print axioms arrayCopied
#print axioms balancedTuples
#print axioms sizeTuples
#print axioms leftInv
#print axioms transportInv
#print axioms arrayBlock
#print axioms arrayDirection
#print axioms arrayPrice

end WittABC.StackPrice
