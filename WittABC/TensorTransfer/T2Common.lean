import WittABC.TensorTransfer.T2Blocks

/-!
# A uniform test for the two probe types
Transport §§11–12. Restoring gives one decoding map per output mask.
This map works simultaneously for every prefix difference, the first
spike, all input masks and all pairs of transport indices.
-/
noncomputable section
namespace WittABC.TensorTransfer
open Letter Matrix Finset
open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open scoped Kronecker

variable {𝕜 B V H X Y J D Z W A T : Type} [Field 𝕜] {n : ℕ}
    [Fintype V] [Fintype H] [Fintype B] [Fintype D] [Fintype J]
    [DecidableEq B] [DecidableEq D]

set_option maxHeartbeats 1200000

theorem commonTest {β : ℝ} {d e : ℕ}
    (hcut : ((d+e : ℕ) : ℝ) ≤ β*n)
    (L : T → Fin n → Matrix Y J 𝕜) (U : Fin n → Matrix J X 𝕜)
    (f : Fin n → Z → Matrix V B 𝕜) (g : T → Fin n → W → Matrix V B 𝕜)
    (hub : Fin n → J → Matrix V B 𝕜) {π : Matrix B V 𝕜}
    (hm : ∀ i z, π * f i z = 1) (hp : ∀ t i w, π * g t i w = 1)
    (hh : ∀ i j, π * hub i j = 1)
    (S : T → A → Matrix H D 𝕜) (first : A)
    (hd : Decoder.HasDecode β S first π g) (target : T) :
    ∃ dec : (Fin n → W) → Matrix ((Fin n → B) × H) ((Fin n → V) × H) 𝕜,
    ∀ (δ : Fin n → W) (α : Fin n → Z) (y : Fin n → Y) (x : Fin n → X)
      (t : T) (P Q : Matrix H D 𝕜),
      ((∃ a, P = S t first - S t a ∧ Q = 0) ∨
        (t = target ∧ P = S t first ∧ Q = S t first)) →
      let input := fun i => f i (α i)
      let v := fun i => pieces (L t i) (U i) (input i) (g t i (δ i)) (hub i) (y i) (x i)
      (∏ i, (L t i * U i) (y i) (x i)) •
        (dec δ * (piKronecker input ⊗ₖ P) - ((1 : Matrix (Fin n → B) (Fin n → B) 𝕜) ⊗ₖ Q)) =
      -(∑ w ∈ survivors n d e, coefficient d e w •
          (dec δ * (piKronecker (fun i => v i (readSlot F (w i))) ⊗ₖ P))) := by
  choose dec h1 h2 using Restore.restoring_decoder hd target
  refine ⟨dec, ?_⟩
  intro δ α y x t P Q h
  apply matrixTest hcut (L t) U (fun i => f i (α i)) (fun i => g t i (δ i))
    hub y x (fun i => hm i (α i)) (fun i => hp t i (δ i)) hh
  rcases h with ⟨a, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact h1 δ t a
  · exact h2 δ

#print axioms commonTest
end WittABC.TensorTransfer
