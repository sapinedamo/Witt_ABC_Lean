import WittABC.H16.EncodingArray
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Composition, reindexing and independent blocks

The estimates apply to arbitrary packet sections over any field. A block
extension preserves the relative rank because the rank sum is exact.
-/
noncomputable section
namespace WittABC.H16.Encoding
open Matrix Finset Real
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.Transcendence.MatrixApprox
set_option maxHeartbeats 1400000

variable {D P k V B : Type} [Fintype D] [Fintype P]
  [Field k] [Fintype V] [Fintype B]

/-- Product rule with the internal section at the intermediate index. -/
theorem rank_mul (x y z : D → Matrix V B k) (L R : Matrix D D k) :
    (discrepancy x z (L*R)).rank ≤
    (discrepancy y z L).rank + (discrepancy x y R).rank := by
  classical
  let L' : Matrix (D × V) (D × V) k :=
    .of fun i j => if i.2 = j.2 then L i.1 j.1 else 0
  let R' : Matrix (D × B) (D × B) k :=
    .of fun i j => if i.2 = j.2 then R i.1 j.1 else 0
  have e : discrepancy x z (L*R) =
      discrepancy y z L * R' + L' * discrepancy x y R := by
    ext ⟨i,v⟩ ⟨j,b⟩
    simp only [discrepancy, L', R', Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, mem_univ, ite_true, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e]
  exact (rank_add_le _ _).trans (Nat.add_le_add
    (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _))

def twist (D V P : Type) : (D × P) × V ≃ (D × V) × P where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableEq P]

theorem rank_blocks (x y : D × P → Matrix V B k) (L : P → Matrix D D k) :
    (discrepancy x y (blockDiagonal L)).rank =
    ∑ p, (discrepancy (fun i => x (i,p)) (fun i => y (i,p)) (L p)).rank := by
  let T := blockDiagonal (fun p => discrepancy (fun i => x (i,p)) (fun i => y (i,p)) (L p))
  have h : discrepancy x y (blockDiagonal L) =
      T.submatrix (twist D V P) (twist D B P) := by
    ext ⟨⟨i,p⟩,v⟩ ⟨⟨j,q⟩,b⟩
    by_cases hp : p = q
    · subst q; simp [discrepancy, T, twist]
    · simp [discrepancy, T, twist, blockDiagonal_apply', hp]
  rw [h, Matrix.rank_submatrix, rank_blockDiagonal]

variable [DecidableEq D]

def blocks (L : P → Move D) (r : ℝ) (h : ∀ p, (L p).cost ≤ r) : Move (D × P) where
  mat := blockDiagonal fun p => (L p).mat
  cost := r
  nonsing := by
    rw [Matrix.det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun p _ => (L p).nonsing
  rows := by
    rintro ⟨i,p⟩
    rw [Fintype.sum_prod_type]
    simp only [blockDiagonal_apply', Int.cast_ite, Int.cast_zero, apply_ite abs, abs_zero,
      Finset.sum_ite_eq, mem_univ, ite_true]
    exact ((L p).rows i).trans (exp_le_exp.mpr (h p))

theorem red_blocks (ℓ : ℕ) (L : P → Move D) (r : ℝ) (h : ∀ p, (L p).cost ≤ r) :
    red ℓ (blocks L r h).mat = blockDiagonal (fun p => red ℓ (L p).mat) :=
  Matrix.blockDiagonal_map (fun p => (L p).mat) (Int.castRingHom (ZMod ℓ)) (map_zero _)

def relabel (e : D ≃ P) (L : Move P) : Move D where
  mat := L.mat.submatrix e e
  cost := L.cost
  nonsing := by rw [Matrix.det_submatrix_equiv_self]; exact L.nonsing
  rows := by
    intro i
    exact (e.sum_comp (fun j => |(L.mat (e i) j : ℝ)|)).le.trans (L.rows _)

omit [DecidableEq D] [DecidableEq P] [Fintype V] in
theorem rank_relabel (e : D ≃ P) (x y : D → Matrix V B k) (L : Matrix P P k) :
    (discrepancy x y (L.submatrix e e)).rank =
      (discrepancy (x ∘ e.symm) (y ∘ e.symm) L).rank := by
  let T := discrepancy (x ∘ e.symm) (y ∘ e.symm) L
  have h : discrepancy x y (L.submatrix e e) =
      T.submatrix (e.prodCongr (Equiv.refl V)) (e.prodCongr (Equiv.refl B)) := by
    ext ⟨i,v⟩ ⟨j,b⟩
    simp [T, discrepancy]
  rw [h, Matrix.rank_submatrix]

#print axioms rank_mul
#print axioms rank_blocks
#print axioms blocks
#print axioms red_blocks
#print axioms relabel
#print axioms rank_relabel
end WittABC.H16.Encoding
