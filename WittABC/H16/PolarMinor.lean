import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Positivity

/-! Determinants of selected minors of homogeneous linear matrices.
The empty minor is allowed and has determinant one. -/
noncomputable section
namespace WittABC.H16.Polar
open MvPolynomial Finset
set_option maxHeartbeats 1400000

structure Minor (ι : Type) where
  size : ℕ
  mat : Matrix (Fin size) (Fin size) (MvPolynomial ι ℤ)
  degree : ∀ i j, (mat i j).totalDegree ≤ 1
  homogeneous : ∀ (x : ι → ℤ) (c : ℤ) i j, eval (c • x) (mat i j) = c * eval x (mat i j)

variable {ι α β : Type}

def column [Fintype β] (f : Fin (Fintype.card β) → α) : Minor (α × β) where
  size := Fintype.card β
  mat := Matrix.of fun i j => X (f i,(Fintype.equivFin β).symm j)
  degree := by simp
  homogeneous := by simp

namespace Minor

def test (B : Minor ι) := B.mat.det

theorem degree_test (B : Minor ι) : B.test.totalDegree ≤ B.size := by
  classical
  rw [test, Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  exact (sum_le_sum (fun i _ => B.degree (σ i) i)).trans (by simp)

theorem scale (B : Minor ι) (x : ι → ℤ) (c : ℤ) :
    eval (c • x) B.test = c^B.size * eval x B.test := by
  rw [test,RingHom.map_det,RingHom.map_det]
  have hs : (eval (c • x)).mapMatrix B.mat = c • (eval x).mapMatrix B.mat := by
    ext i j
    exact B.homogeneous x c i j
  rw [hs,Matrix.det_smul,Fintype.card_fin]

theorem survives (a : ℤ) (ha : a ≠ 0) {p : ℕ} (hp : a.natAbs < p) :
    (a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  have h' : p ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h')

theorem rank_lower {p : ℕ} [Fact p.Prime] {r s : Type} [Fintype s]
    (B : Minor ι) (x : ι → ℤ) (L : Matrix r s (ZMod p))
    (u : Fin B.size → r) (v : Fin B.size → s)
    (he : ∀ i j, L (u i) (v j) = (eval x (B.mat i j) : ZMod p))
    (h : (eval x B.test : ZMod p) ≠ 0) : B.size ≤ L.rank := by
  have hs : L.submatrix u v = (Int.castRingHom (ZMod p)).mapMatrix ((eval x).mapMatrix B.mat) := by
    ext i j
    exact he i j
  have hn : (L.submatrix u v).det ≠ 0 := by
    rw [hs, ← RingHom.map_det, ← RingHom.map_det]
    exact h
  have hh := L.rank_submatrix_le u v
  rw [Matrix.rank_of_det_ne_zero hn,Fintype.card_fin] at hh
  exact hh

end Minor
#print axioms Minor.degree_test
#print axioms Minor.scale
#print axioms Minor.survives
#print axioms Minor.rank_lower
end WittABC.H16.Polar
