import OAI.NumberTheory.ABC.Transport.Core
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Discrepancy rank from overlapping sample spaces
Transport §9, lem:int-interp. The lower intersection estimate may be
zero. Projection is applied to each individual sampled column.
-/
noncomputable section
namespace WittABC.H16.Encoding
open Matrix Finset Module
open OAI.NumberTheory.ABC.Transport
set_option maxHeartbeats 1200000

variable {k I V B : Type} [Field k] [Fintype I] [Fintype V] [Fintype B]

def project (π : Matrix B V k) : (I × V → k) →ₗ[k] (I × B → k) where
  toFun x p := ∑ v, π p.2 v * x (p.1,v)
  map_add' x y := by ext; simp [mul_add, sum_add_distrib]
  map_smul' t x := by ext; simp [Finset.mul_sum, mul_left_comm]

omit [Fintype I] [Fintype B] in
theorem project_zero (π : Matrix B V k) [DecidableEq B]
    (x y : I → Matrix V B k) (A : Matrix I I k)
    (hx : ∀ i, π * x i = 1) (hy : ∀ i, π * y i = 1) (p : I × B) :
    project π ((discrepancy x y A).col p) = 0 := by
  ext ⟨i,b⟩
  change (∑ v, π b v * (A i p.1 * (x p.1 v p.2 - y i v p.2))) = 0
  simp_rw [mul_left_comm (π b _), ← Finset.mul_sum, ← Matrix.sub_apply,
    ← Matrix.mul_apply, Matrix.mul_sub, hx, hy, sub_self, Matrix.zero_apply, mul_zero]

theorem rank_of_spaces [DecidableEq B] (π : Matrix B V k)
    (x y : I → Matrix V B k) (A : Matrix I I k)
    (hx : ∀ i, π * x i = 1) (hy : ∀ i, π * y i = 1)
    (U W : Submodule k (I × V → k))
    (hin : ∀ j b, (fun p : I × V => A p.1 j * x j p.2 b) ∈ U)
    (hout : ∀ j b, (fun p : I × V => A p.1 j * y p.1 p.2 b) ∈ W)
    (hsurj : ∀ b : I × B → k, ∃ v ∈ W, project π v = b) :
    (discrepancy x y A).rank + Fintype.card I * Fintype.card B +
       finrank k ↥(U ⊓ W) ≤ finrank k U + finrank k W := by
  let S := U ⊔ W
  let T := (project π).comp S.subtype
  have hsur : Function.Surjective T := by
    intro b
    obtain ⟨v,hv,he⟩ := hsurj b
    exact ⟨⟨v,(show W ≤ S from le_sup_right) hv⟩,he⟩
  have hspan : Submodule.span k (Set.range (discrepancy x y A).col) ≤
      (LinearMap.ker T).map S.subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j,b⟩,rfl⟩
    have hm : (discrepancy x y A).col (j,b) ∈ S := by
      have h₁ := (show U ≤ S from le_sup_left) (hin j b)
      have h₂ := (show W ≤ S from le_sup_right) (hout j b)
      convert! S.sub_mem h₁ h₂ using 1
      ext ⟨i,v⟩
      exact mul_sub ..
    exact ⟨⟨_,hm⟩,LinearMap.mem_ker.mpr (project_zero π x y A hx hy (j,b)),rfl⟩
  have hr := (Submodule.finrank_mono hspan).trans
    (Submodule.finrank_map_le _ _)
  rw [← Matrix.rank_eq_finrank_span_cols] at hr
  have hdim := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur,finrank_top,finrank_pi,Fintype.card_prod] at hdim
  have hsum := U.finrank_sup_add_finrank_inf_eq W
  change finrank k S + _ = _ at hsum
  omega

omit [Fintype I] in
theorem projected_onto [DecidableEq B] (π : Matrix B V k)
    (y : I → Matrix V B k) (hy : ∀ i, π * y i = 1)
    (W : Submodule k (I × V → k))
    (hw : ∀ u : I × B → k, (fun iv : I × V =>
      ∑ b, y iv.1 iv.2 b * u (iv.1,b)) ∈ W) :
    ∀ u : I × B → k, ∃ v ∈ W, project π v = u := by
  intro u
  refine ⟨_, hw u, ?_⟩
  ext ⟨i,b⟩
  change (∑ v, π b v * (∑ a, y i v a * u (i,a))) = u (i,b)
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Matrix.mul_apply, hy]
  simp [Matrix.one_apply]

theorem rank_interpolation [DecidableEq B] (π : Matrix B V k)
    (x y : I → Matrix V B k) (A : Matrix I I k)
    (hx : ∀ i, π * x i = 1) (hy : ∀ i, π * y i = 1)
    (U W : Submodule k (I × V → k))
    (hin : ∀ j b, (fun p : I × V => A p.1 j * x j p.2 b) ∈ U)
    (hw : ∀ u : I × B → k, (fun iv : I × V =>
      ∑ b, y iv.1 iv.2 b * u (iv.1,b)) ∈ W)
    (s σ η q : ℝ)
    (hU : (finrank k U:ℝ) ≤ Fintype.card I * (1+4*s^3*σ/η) * Fintype.card B)
    (hW : (finrank k W:ℝ) ≤ Fintype.card I * (1+4*s^3*σ/η) * Fintype.card B)
    (hinter : ((Fintype.card I:ℝ)-4*s^2*q) * Fintype.card B ≤ finrank k ↥(U ⊓ W)) :
    ((discrepancy x y A).rank:ℝ) ≤
      ((Fintype.card I:ℝ)*(8*s^3*σ/η)+4*s^2*q) * Fintype.card B := by
  have hout : ∀ j b, (fun p : I × V => A p.1 j * y p.1 p.2 b) ∈ W := by
    intro j b
    simpa [mul_ite, mul_comm] using hw (fun p => if p.2 = b then A p.1 j else 0)
  have h := rank_of_spaces π x y A hx hy U W hin hout (projected_onto π y hy W hw)
  have hr : ((discrepancy x y A).rank:ℝ) + (Fintype.card I:ℝ) * Fintype.card B +
       finrank k ↥(U ⊓ W) ≤ finrank k U + (finrank k W : ℝ) := by exact_mod_cast h
  simp only [div_eq_mul_inv] at *
  linarith only [hr,hU,hW,hinter]

theorem full_bound {s σ η q M : ℝ} (hs : 2*η ≤ s) (hη : 0 < η)
    (hq : 0 ≤ q) (hM : q ≤ M*σ) :
    M*(8*s^3*σ/η)+4*s^2*q ≤ M*(10*s^3*σ/η) := by
  field_simp
  have hs' : 0 ≤ s := by linarith
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ s^2*q by positivity)
  have h' := mul_le_mul_of_nonneg_left hM (show 0 ≤ s^3 by positivity)
  linarith only [h,h']

#print axioms project_zero
#print axioms rank_of_spaces
#print axioms projected_onto
#print axioms rank_interpolation
#print axioms full_bound
end WittABC.H16.Encoding
