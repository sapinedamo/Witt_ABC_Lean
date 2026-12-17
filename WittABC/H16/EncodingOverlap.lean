import WittABC.H16.EncodingNodes
import WittABC.H16.EncodingRank

/-!
# Independent vector samples in the intersection
Transport §9, lem:int-interp. Extract low coefficients by inverse
sampling and apply the projection on constant columns. The resulting
matrix is triangular by power of X with identity diagonal blocks.
-/
noncomputable section
namespace WittABC.H16.Encoding
open Matrix Polynomial Finset Module
set_option maxHeartbeats 1300000

variable {m ν R : ℕ} {k V B : Type} [Field k]

theorem vand_unit {a : Fin m → k} (ha : Function.Injective a) (ν : ℕ) :
    IsUnit (vand a ν).det := by
  have h := atZero_det ha ν
  rw [factor_zero, Matrix.det_mul] at h
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul h)

theorem extract {a : Fin m → k} (ha : Function.Injective a)
    {g : k[X]} (hg : g.natDegree < m*ν) (d : Fin (m*ν)) :
    (∑ i : Slot m ν, (vand a ν)⁻¹ ((order m ν).symm d) i *
      (taylor (a i.1) g).coeff i.2.val) = g.coeff d.val := by
  let v := fun i : Slot m ν => g.coeff (order m ν i).val
  have h : (fun i : Slot m ν => (taylor (a i.1) g).coeff i.2.val) = vand a ν *ᵥ v := by
    ext r
    exact byCoeffs hg _ _
  change ((vand a ν)⁻¹ *ᵥ (fun i : Slot m ν =>
      (taylor (a i.1) g).coeff i.2.val)) ((order m ν).symm d) = _
  rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (vand_unit ha ν), Matrix.one_mulVec]
  simp [v]

def samples (a : Fin m → k) (f : Matrix V B k[X]) (ν R : ℕ) :
    Matrix (Slot m ν × V) (Fin R × B) k :=
  .of fun iv rb => (taylor (a iv.1.1) (X ^ rb.1.val * f iv.2 rb.2)).coeff iv.1.2.val

variable [Fintype V] [Fintype B] [DecidableEq B]

theorem independent_samples {a : Fin m → k} (ha : Function.Injective a)
    (f : Matrix V B k[X]) (π : Matrix B V k)
    (hπ : π * f.map (fun g => g.coeff 0) = 1)
    (hR : R ≤ m*ν) (hd : ∀ v b, R + (f v b).natDegree ≤ m*ν) :
    (samples a f ν R).rank = R * Fintype.card B := by
  let T : Matrix (Fin R × B) (Slot m ν × V) k :=
    .of fun rb iv => (vand a ν)⁻¹ ((order m ν).symm (Fin.castLE hR rb.1)) iv.1 * π rb.2 iv.2
  let S := samples a f ν R
  have hentry (i j : Fin R × B) :
      (T*S) i j = ∑ v, π i.2 v * (X^j.1.val * f v j.2).coeff i.1.val := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hg : (X^j.1.val * f v j.2).natDegree < m*ν := by
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X_pow]
      exact lt_of_lt_of_le (Nat.add_lt_add_right j.1.isLt _) (hd v j.2)
    change _ = π i.2 v * (X^j.1.val * f v j.2).coeff (Fin.castLE hR i.1).val
    rw [← extract ha hg (Fin.castLE hR i.1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [T, S, samples, Matrix.of_apply]
    ring
  have he (i j : Fin R × B) (h : i.1 = j.1) : (T*S) i j = (1 : Matrix B B k) i.2 j.2 := by
    rw [hentry, h, ← hπ, Matrix.mul_apply]
    simp [coeff_X_pow_mul']
  let e := (Equiv.refl (Fin R)).prodCongr (Fintype.equivFin B)
  have hdet : (T*S).det = 1 := by
    rw [lowerDet _ (toLex ∘ e) (toLex.injective.comp e.injective)]
    · exact Finset.prod_eq_one fun i _ => by rw [he i i rfl, Matrix.one_apply_eq]
    · intro i j hij
      rcases Prod.Lex.toLex_lt_toLex.mp hij with h | ⟨h,h'⟩
      · have hl : i.1.val < j.1.val := h
        rw [hentry]
        simp [coeff_X_pow_mul', not_le.mpr hl]
      · have hn : i.2 ≠ j.2 := by
          intro hb
          exact h'.ne (congrArg (Fintype.equivFin B) hb)
        rw [he i j h, Matrix.one_apply_ne hn]
  have hl := Matrix.rank_mul_le_right T S
  rw [Matrix.rank_of_isUnit _ ((T*S).isUnit_iff_isUnit_det.mpr (by rw [hdet]; exact isUnit_one))] at hl
  simpa [S] using le_antisymm S.rank_le_card_width hl

theorem overlap {a : Fin m → k} (ha : Function.Injective a)
    (f : Matrix V B k[X]) (π : Matrix B V k)
    (hπ : π * f.map (fun g => g.coeff 0) = 1)
    (hR : R ≤ m*ν) (hd : ∀ v b, R + (f v b).natDegree ≤ m*ν)
    (U W : Submodule k (Slot m ν × V → k))
    (hu : ∀ c, (samples a f ν R).col c ∈ U)
    (hw : ∀ c, (samples a f ν R).col c ∈ W) :
    R * Fintype.card B ≤ finrank k ↥(U ⊓ W) := by
  rw [← independent_samples ha f π hπ hR hd, Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨c,rfl⟩
  exact ⟨hu c,hw c⟩

#print axioms vand_unit
#print axioms extract
#print axioms independent_samples
#print axioms overlap
end WittABC.H16.Encoding
