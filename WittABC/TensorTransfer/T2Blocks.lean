import WittABC.TensorTransfer.T2Decoder
import OAI.NumberTheory.ABC.Cost.RestoreDecoder

/-!
# Matrix realization of the two-budget test
Transport, eq:tel and §§11–12. In each channel the common transport
U ends at a hub, then L connects the hub to the specified output.
The decoder hypothesis is exactly the upstream Restore.Robust witness.
-/
noncomputable section
namespace WittABC.TensorTransfer
open Letter Matrix Finset
open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Cost
open scoped Kronecker

set_option maxHeartbeats 1000000

variable {𝕜 B V H X Y J D : Type} [Field 𝕜] {n : ℕ}

def leftMul {α β γ : Type} [Fintype β] (L : Matrix α β 𝕜) :
    Matrix β γ 𝕜 →ₗ[𝕜] Matrix α γ 𝕜 where
  toFun A := L * A
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

/-- At a fixed input and output transport index, the two pieces
are the row/column contraction through the common intermediate label. -/
def pieces [Fintype J] (L : Matrix Y J 𝕜) (U : Matrix J X 𝕜)
    (input proper : Matrix V B 𝕜) (hub : J → Matrix V B 𝕜)
    (y : Y) (x : X) : Letter → Matrix V B 𝕜
  | F => (L * U) y x • input
  | G => (L * U) y x • proper
  | C => ∑ j, (L y j * U j x) • (input - hub j)
  | I => ∑ j, (L y j * U j x) • (hub j - proper)

theorem telescope [Fintype J] (L : Matrix Y J 𝕜) (U : Matrix J X 𝕜)
    (input proper : Matrix V B 𝕜) (hub : J → Matrix V B 𝕜)
    (y : Y) (x : X) :
    let v := pieces L U input proper hub y x
    v F = v G + v C + v I := by
  dsimp only [pieces]
  rw [add_assoc, ← Finset.sum_add_distrib]
  simp_rw [← smul_add, sub_add_sub_cancel]
  rw [← Finset.sum_smul, ← Matrix.mul_apply, smul_sub]
  abel

theorem projectionZero [Fintype J] [Fintype V] [DecidableEq B]
    (L : Matrix Y J 𝕜) (U : Matrix J X 𝕜)
    (input proper : Matrix V B 𝕜) (hub : J → Matrix V B 𝕜)
    (y : Y) (x : X) (π : Matrix B V 𝕜)
    (hm : π * input = 1) (hp : π * proper = 1) (hh : ∀ j, π * hub j = 1) :
    let v := pieces L U input proper hub y x
    π * v C = 0 ∧ π * v I = 0 := by
  dsimp only [pieces]
  simp [Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_sub, hm, hp, hh]

/-- Tensor packets in channel order, then attach the probe at the end. -/
def withProbe (P : Matrix H D 𝕜) :
    MultilinearMap 𝕜 (fun _ : Fin n => Matrix V B 𝕜)
      (Matrix ((Fin n → V) × H) ((Fin n → B) × D) 𝕜) :=
  ((kroneckerBilinear (R := 𝕜)).flip P).compMultilinearMap piKroneckerMulti

variable [Fintype V] [Fintype H]

def tested (dec : Matrix ((Fin n → B) × H) ((Fin n → V) × H) 𝕜)
    (P : Matrix H D 𝕜) :
    MultilinearMap 𝕜 (fun _ : Fin n => Matrix V B 𝕜)
      (Matrix ((Fin n → B) × H) ((Fin n → B) × D) 𝕜) :=
  (leftMul dec).compMultilinearMap (withProbe P)

theorem bridge {β : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ β*n)
    {dec : Matrix ((Fin n → B) × H) ((Fin n → V) × H) 𝕜}
    {P Q : Matrix H D 𝕜} {π : Matrix B V 𝕜} {proper : Fin n → Matrix V B 𝕜}
    (h : Restore.Robust β dec π proper P Q) :
    Robust (tested dec P) (withProbe Q) (fun _ => leftMul π) proper k := by
  intro g S hs hg
  exact h g S (le_trans (by exact_mod_cast hs) hk) hg

theorem matrixTest [Fintype J] [DecidableEq B] {β : ℝ} {d e : ℕ}
    (hcut : ((d+e : ℕ) : ℝ) ≤ β*n)
    (L : Fin n → Matrix Y J 𝕜) (U : Fin n → Matrix J X 𝕜)
    (input proper : Fin n → Matrix V B 𝕜) (hub : Fin n → J → Matrix V B 𝕜)
    (y : Fin n → Y) (x : Fin n → X) {π : Matrix B V 𝕜}
    (hm : ∀ i, π * input i = 1) (hp : ∀ i, π * proper i = 1)
    (hh : ∀ i j, π * hub i j = 1)
    {dec : Matrix ((Fin n → B) × H) ((Fin n → V) × H) 𝕜}
    {P Q : Matrix H D 𝕜} (rob : Restore.Robust β dec π proper P Q) :
    let v := fun i => pieces (L i) (U i) (input i) (proper i) (hub i) (y i) (x i)
    (∏ i, (L i * U i) (y i) (x i)) •
      (dec * (piKronecker input ⊗ₖ P) - ((1 : Matrix (Fin n → B) (Fin n → B) 𝕜) ⊗ₖ Q)) =
    -(∑ w ∈ survivors n d e, coefficient d e w •
        (dec * (piKronecker (fun i => v i (readSlot F (w i))) ⊗ₖ P))) := by
  let v := fun i => pieces (L i) (U i) (input i) (proper i) (hub i) (y i) (x i)
  have hz (i : Fin n) := projectionZero (L i) (U i) (input i) (proper i)
      (hub i) (y i) (x i) π (hm i) (hp i) (hh i)
  have h := (bridge hcut rob).test (fun i => (L i * U i) (y i) (x i)) input v
      (fun _ => rfl) (fun _ => rfl) (fun _ => telescope ..)
      (fun i => (hz i).1) (fun i => (hz i).2) (le_refl (d+e))
  rw [nonempty_sum] at h
  simp only [channelEntries] at h
  have ht : (fun i => leftMul π (proper i)) = (fun _ : Fin n => (1 : Matrix B B 𝕜)) :=
    funext hp
  rw [ht] at h
  have hone : withProbe Q (fun _ : Fin n => (1 : Matrix B B 𝕜)) =
      (1 : Matrix (Fin n → B) (Fin n → B) 𝕜) ⊗ₖ Q := by
    change piKronecker (fun _ : Fin n => (1 : Matrix B B 𝕜)) ⊗ₖ Q = _
    rw [piKronecker_one]
  rw [hone] at h
  exact h

#print axioms telescope
#print axioms projectionZero
#print axioms bridge
#print axioms matrixTest
end WittABC.TensorTransfer
