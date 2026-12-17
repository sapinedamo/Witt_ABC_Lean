import WittABC.H16.EncodingCost
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Integral correction of the interpolation matrix
Transport, lem:int-interp. The modular inverse acts only within each
node. Its integral lift therefore leaves the discrepancy rank bound
unchanged for every destination indexed by the nodes.
-/
noncomputable section
namespace WittABC.H16.Encoding
open Polynomial Matrix Finset Real
open OAI.NumberTheory.ABC.Transport
set_option maxHeartbeats 1300000

variable {m ν ℓ : ℕ}
theorem red_H (m ν ℓ : ℕ) (w : ℤ) :
    red ℓ (H m ν w) =
      sample (fun j => (j.val : ZMod ℓ)) ν (w : ZMod ℓ) := by
  unfold red H
  rw [sample_map]
  simp [Function.comp_def]

theorem red_H_eq {w z : ℤ} (h : (w : ZMod ℓ) = z) (m ν : ℕ) :
    red ℓ (H m ν w) = red ℓ (H m ν z) := by rw [red_H, red_H, h]

theorem det_red [Fact ℓ.Prime] (hm : m ≤ ℓ) (ν : ℕ) (w : ℤ) :
    (red ℓ (H m ν w)).det ≠ 0 := by
  rw [red_H, det_sample]
  refine atZero_det ?_ _
  intro i j hij
  have hv := congrArg ZMod.val hij
  change (i.val : ZMod ℓ).val = (j.val : ZMod ℓ).val at hv
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hm),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hm)] at hv
  exact Fin.ext hv

def correction (m ν ℓ : ℕ) [Fact ℓ.Prime] : Matrix (Slot m ν) (Slot m ν) ℤ :=
  (red ℓ (H m ν 0))⁻¹.map (fun a => (a.val:ℤ))

theorem red_correction [Fact ℓ.Prime] (m ν : ℕ) :
    red ℓ (correction m ν ℓ) = (red ℓ (H m ν 0))⁻¹ := by
  ext i j
  simp [red, correction]

theorem correction_identity [Fact ℓ.Prime] (hm : m ≤ ℓ) (ν : ℕ)
    (w : ℤ) (hw : (ℓ:ℤ) ∣ w) :
    red ℓ (correction m ν ℓ * H m ν w) = 1 := by
  have hw' : (w : ZMod ℓ) = ((0 : ℤ):ZMod ℓ) := by
    obtain ⟨a,rfl⟩ := hw
    simp
  have h : red ℓ (correction m ν ℓ * H m ν w) =
      red ℓ (correction m ν ℓ) * red ℓ (H m ν w) := Matrix.map_mul
  rw [h, red_correction, red_H_eq hw']
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_red hm ν 0))

theorem correction_det [Fact ℓ.Prime] (hm : m ≤ ℓ) (ν : ℕ)
    (w : ℤ) (hw : (ℓ:ℤ) ∣ w) :
    (correction m ν ℓ * H m ν w).det ≠ 0 := by
  intro h
  have hd := congrArg (Int.castRingHom (ZMod ℓ)) h
  rw [RingHom.map_det, map_zero] at hd
  change (red ℓ _).det = 0 at hd
  rw [correction_identity hm ν w hw, Matrix.det_one] at hd
  exact one_ne_zero hd

theorem correction_node [Fact ℓ.Prime] (hm : m ≤ ℓ)
    (i j : Slot m ν) (hne : i.1 ≠ j.1) : correction m ν ℓ i j = 0 := by
  let A := red ℓ (H m ν 0)
  let E : Matrix (Slot m ν) (Slot m ν) (ZMod ℓ) :=
    Matrix.diagonal (fun r => if r.1 = i.1 then 1 else 0)
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr (det_red hm ν 0)
  have hc : A * E = E * A := by
    ext r c
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : r.1 = c.1
    · rw [h, mul_comm]
    · have hz : A r c = 0 := by
        unfold A
        rw [red_H, Int.cast_zero]
        exact atNode _ _ _ h
      rw [hz,zero_mul,mul_zero]
  have hi : E * A⁻¹ = A⁻¹ * E := by
    calc
      _ = (A⁻¹ * A) * E * A⁻¹ := by rw [A.nonsing_inv_mul hdet, one_mul]
      _ = _ := by rw [Matrix.mul_assoc A⁻¹ A E, hc, ← Matrix.mul_assoc A⁻¹ E A,
        Matrix.mul_assoc, A.mul_nonsing_inv hdet, Matrix.mul_one]
  have hij := congrArg (fun B => B i j) hi
  change (E*A⁻¹) i j = (A⁻¹*E) i j at hij
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
  have h0 : A⁻¹ i j = 0 := by simpa [hne.symm] using hij
  change ((A⁻¹ i j).val:ℤ) = 0
  rw [h0]; simp

theorem correction_cost [Fact ℓ.Prime] (m ν : ℕ) :
    RowCost (correction m ν ℓ) (log (1+(ℓ:ℝ)*m*ν)) := by
  intro i
  rw [exp_log (by positivity)]
  have h (j : Slot m ν) : |(correction m ν ℓ i j : ℝ)| ≤ (ℓ:ℝ) := by
    unfold correction
    rw [Matrix.map_apply, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt _).le
  refine (sum_le_sum (fun j _ => h j)).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul]
  linarith

theorem corrected_cost [Fact ℓ.Prime] (m ν : ℕ) (w : ℤ) :
    RowCost (correction m ν ℓ * H m ν w)
      (10*(m:ℝ)*ν*log (scale m w)+log (1+(ℓ:ℝ)*m*ν)) := by
  rw [add_comm]
  exact rowCost_mul (correction_cost _ _) (rowCost_H _ _ _)

variable {k V B : Type} [Field k] [Fintype V] [Fintype B]

/-- The correction mixes slots with the same destination. -/
theorem corrected_rank [Fact ℓ.Prime] (hm : m ≤ ℓ)
    (x : Slot m ν → Matrix V B k) (y : Fin m → Matrix V B k) (w : ℤ) :
    (discrepancy x (fun i => y i.1)
      ((correction m ν ℓ * H m ν w).map (Int.castRingHom k))).rank ≤
      (discrepancy x (fun i => y i.1) ((H m ν w).map (Int.castRingHom k))).rank := by
  classical
  let C := (correction m ν ℓ).map (Int.castRingHom k)
  let A := (H m ν w).map (Int.castRingHom k)
  let D : Matrix (Slot m ν × V) (Slot m ν × V) k :=
    .of fun iv jv => if jv.2 = iv.2 then C iv.1 jv.1 else 0
  rw [Matrix.map_mul]
  have h : discrepancy x (fun i => y i.1) (C*A) =
      D * discrepancy x (fun i => y i.1) A := by
    ext ⟨i,v⟩ ⟨j,b⟩
    simp only [discrepancy, D, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
      Finset.sum_mul, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_eq_left]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hr : i.1 = r
    · rw [hr,mul_assoc]
    · have hz : C i (r,t) = 0 := by simp [C, correction_node hm i (r,t) hr]
      rw [hz,zero_mul,zero_mul,zero_mul]
  rw [h]
  exact Matrix.rank_mul_le_right _ _

#print axioms red_H
#print axioms red_H_eq
#print axioms det_red
#print axioms red_correction
#print axioms correction_identity
#print axioms correction_det
#print axioms correction_node
#print axioms correction_cost
#print axioms corrected_cost
#print axioms corrected_rank
end WittABC.H16.Encoding
