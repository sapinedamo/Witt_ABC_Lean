import WittABC.AuxiliaryForms.Leading
import WittABC.AuxiliaryForms.SimultaneousBlocks
import WittABC.AuxiliaryForms.SimultaneousTop

/-! Transport A.3, eq:span-project. The affine slot formula and
the top-weight projection prove covariance over the coefficient domain,
with no division by the determinant. -/
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt MvPolynomial Finset
noncomputable section
variable {s p : ℕ}

theorem sumBlockExponents (hp : 1 < p) (s : ℕ) :
    (∑ j : Fin s, p^j.val*(p-1)) = p^s-1 := by
  have h : (∑ j ∈ range s, p^j*(p-1))+1 = p^s := by
    induction s with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.mul_sub, mul_one, pow_succ]
      have hle : p^k ≤ p^k*p := Nat.le_mul_of_pos_right _ (by omega)
      omega
  rw [Fin.sum_univ_eq_sum_range (fun j => p^j*(p-1)) s]
  omega

variable {K R : Type} [Field K] [CommRing R] [Fact p.Prime]

def linearSlot [NeZero s] (M : MatW p s R) (k : Fin 2 × Fin s) : WP (Fin 2) s R :=
  C (W.base (M k.1 0) ^ (p^k.2.val))*X (0, k.2) +
    C (W.base (M k.1 1) ^ (p^k.2.val))*X (1, k.2)

variable [NeZero s] [CharP R p]

theorem determinantLevel (M : MatW p s R) (j : Fin s) :
    W.base (M 0 0) ^ (p^j.val) * W.base (M 1 1) ^ (p^j.val) -
      W.base (M 0 1) ^ (p^j.val) * W.base (M 1 0) ^ (p^j.val) =
      (detBase M)^(p^j.val) := by
  rw [detBase_eq, Matrix.det_fin_two]
  simp only [Matrix.map_apply, ← iterateFrobenius_def, map_sub, map_mul]

variable [IsDomain R]

theorem productBlockCoeff (M : MatW p s R) (T : Finset (Fin s)) (f : WP (Fin 2) s R) :
    ((∏ j ∈ T, linearSlot M (0,j)^(p-1) * linearSlot M (1,j)^(p-1)) * f).coeff
        (lastResidue p) =
      detBase M ^ (∑ j ∈ T, p^j.val*(p-1)) *
        ((∏ j ∈ T, (X (0,j) * X (1,j))^(p-1)) * f).coeff (lastResidue p) := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | @insert j T hj ih =>
    rw [prod_insert hj, sum_insert hj, prod_insert hj, pow_add]
    let Xj : WP (Fin 2) s R := (X (0,j) * X (1,j))^(p-1)
    let U := ∏ k ∈ T, linearSlot M (0,k)^(p-1) * linearSlot M (1,k)^(p-1)
    let V : WP (Fin 2) s R := ∏ k ∈ T, (X (0,k) * X (1,k))^(p-1)
    have step : (linearSlot M (0,j)^(p-1)*linearSlot M (1,j)^(p-1)*(U*f)).coeff
        (lastResidue p) = (detBase M)^(p^j.val*(p-1)) * (Xj*(U*f)).coeff (lastResidue p) := by
      rw [pow_mul, ← determinantLevel M j]
      exact pairBlockCoeff p ((0,j) : Fin 2 × Fin s) (1,j)
        (W.base (M 0 0) ^ (p^j.val)) (W.base (M 0 1) ^ (p^j.val))
        (W.base (M 1 0) ^ (p^j.val)) (W.base (M 1 1) ^ (p^j.val)) (U*f)
    change (linearSlot M (0,j)^(p-1)*linearSlot M (1,j)^(p-1)*U*f).coeff
      (lastResidue p) = _ * _ * (Xj*V*f).coeff (lastResidue p)
    rw [mul_assoc _ U f, mul_assoc Xj V f, step, mul_left_comm Xj U, mul_left_comm Xj V,
      mul_assoc (detBase M ^ (p^j.val*(p-1)))]
    exact congrArg (fun x => detBase M ^ (p^j.val*(p-1)) * x) (ih (Xj*f))

theorem linearSlotCoeff (M : MatW p s R) :
    (∏ k, linearSlot M k ^ (p-1)).coeff (lastResidue p) =
      detBase M ^ (p^s-1) := by
  have h := productBlockCoeff M univ 1
  rw [mul_one, mul_one, sumBlockExponents (Fact.out (p := p.Prime)).one_lt] at h
  have hmon : (∏ j : Fin s, (X (0,j) * X (1,j))^(p-1) : WP (Fin 2) s R) =
      monomial (lastResidue p) 1 := by
    rw [monomialFull, Fintype.prod_prod_type_right]
    simp only [lastResidue_apply, Fin.prod_univ_two, mul_pow]
  have hcoef : (monomial (lastResidue p) 1 : WP (Fin 2) s R).coeff (lastResidue p) = 1 := by
    simp
  rw [hmon, hcoef, mul_one] at h
  rw [Fintype.prod_prod_type_right]
  simpa only [Fin.prod_univ_two] using h

variable [Algebra K R]

set_option maxHeartbeats 1000000 in
omit [IsDomain R] in
theorem affineSlotBound (M : MatW p s R) (b : Fin 2 → W p s R) (k : Fin 2 × Fin s) :
    Lead (wt p + energy p) (wt p k + energy p k)
      (affine (K := K) M b (X k)) (linearSlot M k) := by
  obtain ⟨i, j⟩ := k
  refine ⟨?_, ?_⟩
  · unfold linearSlot
    apply Deg.add <;> apply Deg.C_mul <;> exact Deg.X le_rfl
  · have hp := (Fact.out (p := p.Prime)).one_lt
    have h₁ : 1 ≤ (p : ℝ)^j.val :=
      one_le_pow₀ (by exact_mod_cast hp.le)
    apply (affine_leading (K := K) M b i j).mono
    simp only [wt, energy]
    linarith

/-- Equation eq:span-project in arbitrary positive Witt length. -/
theorem affineCovariance [CharP K p] (M : MatW p s R) (b : Fin 2 → W p s R) :
    Covariant p (affine (K := K) M b).toRingHom
      ((C (detBase M) : WP (Fin 2) s R) ^ (p^s-1)) := by
  have hp := (Fact.out (p := p.Prime)).pos
  rw [← map_pow]
  refine covariantLeading (w := wt p + energy p) ?_ (affine M b)
    (linearSlot M) (affineSlotBound M b) _ (linearSlotCoeff M)
  intro i
  simp only [Pi.add_apply, wt, energy]
  positivity

#print axioms sumBlockExponents
#print axioms determinantLevel
#print axioms productBlockCoeff
#print axioms linearSlotCoeff
#print axioms affineSlotBound
#print axioms affineCovariance
end
end WittABC.Generic
