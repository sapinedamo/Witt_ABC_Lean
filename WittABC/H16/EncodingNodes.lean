import OAI.NumberTheory.ABC.Transport.Core
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Integral sampling at translated nodes
Transport §9, lem:int-interp. Slot order is (node, Taylor order).
The determinant proof factors both H(0) and H(w) through the same
monomial samples and inserts a triangular translation matrix.
-/
noncomputable section
namespace WittABC.H16.Encoding
open Polynomial Finset Matrix
set_option maxHeartbeats 800000

abbrev Slot (m ν : ℕ) := Fin m × Fin ν

variable {m ν : ℕ} {R : Type} [CommRing R]

def basisPoly (a : Fin m → R) (c : Slot m ν) : R[X] :=
  (X - C (a c.1))^c.2.val *
    ∏ j ∈ univ.erase c.1, (X - C (a j))^ν

def sample (a : Fin m → R) (ν : ℕ) (w : R) :
    Matrix (Slot m ν) (Slot m ν) R :=
  .of fun r c => (taylor (a r.1+w) (basisPoly a c)).coeff r.2.val

def H (m ν : ℕ) (w : ℤ) : Matrix (Slot m ν) (Slot m ν) ℤ :=
  sample (fun j => (j.val : ℤ)) ν w

theorem sample_map {S : Type} [CommRing S] (a : Fin m → R) (w : R)
    (φ : R →+* S) :
    (sample a ν w).map φ = sample (φ ∘ a) ν (φ w) := by
  ext r c
  simp only [sample, Matrix.map_apply, Matrix.of_apply, ← Polynomial.coeff_map,
    Polynomial.map_taylor, basisPoly, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_C, Polynomial.map_X,
    Function.comp_apply, map_add]

theorem entryPolynomial (r c : Slot m ν) :
    ∃ P : ℤ[X], ∀ w, H m ν w r c = P.eval w := by
  let a := fun j : Fin m => (j.val : ℤ)
  refine ⟨taylor (a r.1) (hasseDeriv r.2.val (basisPoly a c)), fun w => ?_⟩
  change (taylor (a r.1+w) (basisPoly a c)).coeff r.2.val = _
  rw [taylor_coeff, taylor_eval, add_comm w]

theorem degree_basis (a : Fin m → R) (c : Slot m ν) :
    (basisPoly a c).natDegree < m*ν := by
  have aux (j : Fin m) (d : ℕ) : ((X-C (a j))^d).natDegree ≤ d := by
    exact natDegree_pow_le.trans ((Nat.mul_le_mul_left d (natDegree_X_sub_C_le _)).trans
      (Nat.mul_one d).le)
  apply lt_of_le_of_lt (natDegree_mul_le.trans
    (Nat.add_le_add (aux _ _) ((natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun i _ => aux i ν))))
  rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hm : 1 ≤ m := by have := c.1.isLt; omega
  rw [Nat.sub_mul, one_mul]
  have := Nat.mul_le_mul_right ν hm
  rw [one_mul] at this
  omega

theorem atNode (a : Fin m → R) (r c : Slot m ν)
    (hne : r.1 ≠ c.1) : sample a ν 0 r c = 0 := by
  have hd : (X - C (a r.1))^ν ∣ basisPoly a c :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (mem_erase.mpr ⟨hne,mem_univ _⟩)) _
  obtain ⟨g,hg⟩ := hd
  simp only [sample, Matrix.of_apply, add_zero, hg, taylor_mul, taylor_pow,
    map_sub, taylor_X, taylor_C, add_sub_cancel_right, coeff_X_pow_mul',
    ite_eq_right (not_le.mpr r.2.isLt)]

theorem atSelf (a : Fin m → R) (r c : Slot m ν) (he : r.1 = c.1) :
    sample a ν 0 r c =
      if c.2.val ≤ r.2.val then
        (taylor (a c.1) (∏ j ∈ univ.erase c.1, (X - C (a j))^ν)).coeff (r.2.val-c.2.val)
      else 0 := by
  simp only [sample, Matrix.of_apply, he, basisPoly, add_zero, taylor_mul, taylor_pow,
    map_sub, taylor_X, taylor_C, add_sub_cancel_right, coeff_X_pow_mul']

theorem diagonal (a : Fin m → R) (r : Slot m ν) :
    sample a ν 0 r r = ∏ j ∈ univ.erase r.1, (a r.1-a j)^ν := by
  rw [atSelf a r r rfl, ite_eq_left le_rfl, Nat.sub_self, taylor_coeff_zero]
  simp only [eval_prod, eval_pow, eval_sub, eval_X, eval_C]

theorem lowerDet {I O : Type} [Fintype I] [DecidableEq I] [LinearOrder O]
    (M : Matrix I I R) (u : I → O) (hu : Function.Injective u)
    (h : ∀ i j, u i < u j → M i j = 0) : M.det = ∏ i, M i i := by
  let :=  LinearOrder.lift' u hu
  exact Matrix.det_of_isLowerTriangular M (fun i j hij => h i j hij)

theorem atZero_det [IsDomain R] {a : Fin m → R} (ha : Function.Injective a) (ν : ℕ) :
    (sample a ν 0).det ≠ 0 := by
  rw [lowerDet _ (toLex : Slot m ν → _) toLex.injective]
  · refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
    rw [diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j hj =>
      pow_ne_zero ν (sub_ne_zero.mpr (fun he => (mem_erase.mp hj).1 (ha he).symm))
  · intro r c h
    rcases Prod.Lex.toLex_lt_toLex.mp h with h | ⟨he,hlt⟩
    · exact atNode _ _ _ h.ne
    · rw [atSelf _ _ _ he, ite_eq_right (not_le.mpr (show r.2.val < c.2.val from hlt))]

#print axioms sample_map
#print axioms entryPolynomial
#print axioms degree_basis
#print axioms atNode
#print axioms atSelf
#print axioms diagonal
#print axioms lowerDet
#print axioms atZero_det
end WittABC.H16.Encoding

/-!
# Determinant and interpolation at translated Taylor samples
Transport §9, lem:int-interp. The factorization uses an arbitrary ordering
of the monomials. The determinant is independent of the translation.
-/
noncomputable section
namespace WittABC.H16.Encoding
open Polynomial Finset Matrix
set_option maxHeartbeats 900000
variable {m ν : ℕ} {R : Type} [CommRing R]

def order (m ν : ℕ) : Slot m ν ≃ Fin (m*ν) :=
  Fintype.equivFinOfCardEq (by simp [Slot])

def coeffs (a : Fin m → R) (ν : ℕ) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i c => (basisPoly a c).coeff (order m ν i).val

def vand (a : Fin m → R) (ν : ℕ) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun r i => (taylor (a r.1) (X ^ (order m ν i).val)).coeff r.2.val

def translate (m ν : ℕ) (w : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => (taylor w (X ^ (order m ν j).val)).coeff (order m ν i).val

theorem byCoeffs {f : R[X]} (hf : f.natDegree < m*ν) (w : R) (k : ℕ) :
    (taylor w f).coeff k = ∑ i : Slot m ν,
      (taylor w (X ^ (order m ν i).val)).coeff k * f.coeff (order m ν i).val := by
  rw [(order m ν).sum_comp
    (fun j => (taylor w (X ^ j.val)).coeff k * f.coeff j.val)]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => (taylor w (X ^ j)).coeff k * f.coeff j)]
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' hf]
  rw [map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [taylor_mul, taylor_C, coeff_C_mul, mul_comm]

theorem factor_zero (a : Fin m → R) (ν : ℕ) :
    sample a ν 0 = vand a ν * coeffs a ν := by
  ext r c
  simp only [sample, vand, coeffs, Matrix.of_apply, add_zero, Matrix.mul_apply]
  exact byCoeffs (degree_basis a c) _ _

theorem factor_sample (a : Fin m → R) (ν : ℕ) (w : R) :
    sample a ν w = vand a ν * (translate m ν w * coeffs a ν) := by
  ext r c
  have h : (taylor w (basisPoly a c)).natDegree < m*ν := by
    rw [natDegree_taylor]; exact degree_basis a c
  simp only [sample, vand, coeffs, translate, Matrix.of_apply, Matrix.mul_apply]
  rw [← taylor_taylor, byCoeffs h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [byCoeffs (degree_basis a c)]

theorem det_translate [Nontrivial R] (m ν : ℕ) (w : R) : (translate m ν w).det = 1 := by
  rw [← Matrix.det_transpose, lowerDet _ (order m ν) (order m ν).injective]
  · apply Finset.prod_eq_one
    intro i _
    change (taylor w (X ^ (order m ν i).val)).coeff (order m ν i).val = 1
    have hx := coeff_taylor_natDegree w (X ^ (order m ν i).val)
    simpa using hx
  · intro i j hij
    change (taylor w (X ^ (order m ν i).val)).coeff (order m ν j).val = 0
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_taylor, natDegree_X_pow]
    exact hij

theorem det_sample [Nontrivial R] (a : Fin m → R) (ν : ℕ) (w : R) :
    (sample a ν w).det = (sample a ν 0).det := by
  rw [factor_sample, factor_zero, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_mul, det_translate, one_mul]

theorem det_H (m ν : ℕ) (w : ℤ) : (H m ν w).det ≠ 0 := by
  unfold H
  rw [det_sample]
  exact atZero_det (by intro i j h; exact Fin.ext (Int.ofNat_injective h)) _

#print axioms byCoeffs
#print axioms factor_zero
#print axioms factor_sample
#print axioms det_translate
#print axioms det_sample
#print axioms det_H
end WittABC.H16.Encoding
