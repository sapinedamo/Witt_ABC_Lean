import WittABC.AuxiliaryForms.GeneratorEnergy
import OAI.NumberTheory.ABC.Count.Pull
import OAI.NumberTheory.ABC.Vanishing.Stability
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! A.3. Diagonal substitution and a right inverse up to a scalar. -/
noncomputable section
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial

variable {s p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [CharP R p]

omit [CharP R p] in
theorem coeff_scale (r : R) (m : Slots s →₀ ℕ) (f : WP (Fin 2) s R) :
    (waeval (fun i => W.map C (W.teich (p := p) (s := s) r) * wx i) f :
      WP (Fin 2) s R).coeff m = r ^ slotWeight p m * f.coeff m := by
  classical
  unfold MvPolynomial.coeff
  induction f using MvPolynomial.induction_on generalizing m with
  | C a =>
    rw [waeval_C, algebraMap_eq, coeff_C]
    split
    · subst m
      simp [slotWeight]
    · simp
  | add f g hf hg => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, mul_add]
  | mul_X f i hf =>
    rw [map_mul, waeval, aeval_X, W.map_teich, W.slot_teich_mul, slot_wx, ← map_pow,
      mul_left_comm _ (C _), coeff_C_mul, coeff_mul_X' m i, coeff_mul_X' m i]
    split
    · rename_i hi
      have hm : Finsupp.single i 1 ≤ m :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
      have he : slotWeight p (m - Finsupp.single i 1) + p^i.2.val = slotWeight p m := by
        unfold slotWeight
        conv_rhs => rw [← tsub_add_cancel_of_le hm, map_add, Finsupp.weight_single, one_smul]
      rw [← he, pow_add]
      unfold waeval at hf
      simp only [W.map_teich] at hf
      rw [hf]
      ring
    · simp

variable [NeZero s]

abbrev MatW (p s : ℕ) [Fact p.Prime] (R : Type) [CommRing R] :=
  Matrix (Fin 2) (Fin 2) (W p s R)

def detBase (M : MatW p s R) := W.base M.det

omit [CharP R p] in
theorem detBase_eq (M : MatW p s R) :
    detBase M = (M.map W.base).det := RingHom.map_det _ _

theorem adjugate_substitution (M : MatW p s R) :
    ∃ N : MatW p s R, M * N = W.teich (p := p) (s := s) (detBase M ^ s) • (1 : MatW p s R) := by
  have hd : M.det ^ 1 ∣ W.teich (p := p) (s := s) (detBase M) ^ s := by
    apply (Commute.all _ _).pow_dvd_pow_of_sub_pow_eq_zero (le_refl (s+1))
    exact W.pow_s_eq_zero (by simp [detBase])
  rw [pow_one] at hd
  obtain ⟨a, ha⟩ := hd
  exact ⟨a • M.adjugate, by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, map_pow, ha, mul_comm a]⟩

theorem pull_injective [IsDomain R] (M : MatW p s R) (hd : detBase M ≠ 0) :
    Function.Injective (pull M) := by
  obtain ⟨N, hn⟩ := adjugate_substitution M
  intro P Q he
  have h := congrArg (pull N) he
  rw [pull_pull, pull_pull, hn, pull, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.smul_mulVec, Matrix.one_mulVec] at h
  ext m
  have ht := congrArg (fun f : WP (Fin 2) s R => f.coeff m) h
  change coeff m (waeval (fun i => W.map C (W.teich (p := p) (s := s) (detBase M ^ s)) * wx i) P : WP (Fin 2) s R) = coeff m (waeval (fun i => W.map C (W.teich (p := p) (s := s) (detBase M ^ s)) * wx i) Q : WP (Fin 2) s R) at ht
  rw [coeff_scale, coeff_scale] at ht
  exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hd)) ht


/-- Extension of coefficients is followed by a Witt shift and then by
the linear pullback. This is a K-algebra map on the original polynomial ring. -/
def affine {K : Type} [Field K] [Algebra K R] (M : MatW p s R)
    (b : Fin 2 → W p s R) : WP (Fin 2) s K →ₐ[K] WP (Fin 2) s R :=
  waeval (fun i => W.map C (b i) + (M.map (W.map C)).mulVec wx i)

omit [CharP R p] [NeZero s] in
theorem affine_eq {K : Type} [Field K] [Algebra K R] (M : MatW p s R)
    (b : Fin 2 → W p s R) (f : WP (Fin 2) s K) :
    affine M b f = pull M (shift b (map (algebraMap K R) f)) := by
  rw [pull, waeval_shift, waeval, aeval_map_algebraMap]
  rfl

theorem affine_injective {K : Type} [Field K] [Algebra K R] [IsDomain R]
    (M : MatW p s R) (b : Fin 2 → W p s R) (hd : detBase M ≠ 0) :
    Function.Injective (affine (K := K) M b) := by
  intro f g h
  rw [affine_eq, affine_eq] at h
  exact MvPolynomial.map_injective _ (algebraMap K R).injective
    (shift_injective b (pull_injective M hd h))

end WittABC.Generic
