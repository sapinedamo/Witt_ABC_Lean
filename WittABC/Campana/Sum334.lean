import WittABC.Campana.Relations334
import WittABC.Campana.Direct334
import WittABC.Campana.SlotWeights334

/-! Campana §3.3. Keep the two binary coefficients evaluated at the
original slots. Only the moving linear factor and determinant have to
be expanded in the formal relation variable. -/
noncomputable section
namespace WittABC.Campana.OneRow.Assembly
open ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Finset

variable {m : Fin 3 → ℕ} {p : ℕ} [Fact p.Prime]

open Polynomial
set_option maxHeartbeats 380000

def motion (d : ℕ) (A B : RingAt m p) (c : (PrimeFieldClosure p)[X]) :
    (RingAt m p)[X] :=
  (X+C (base m p 2))^d * C A + C B *
    (C (base m p 1 ^ p) * (C (slotOne m p 2) -
      sumCarry p (base m p 2) (fun i => algebraMap (PrimeFieldClosure p) (RingAt m p) (c.coeff i))) -
        (X+C (base m p 2))^p * C (slotOne m p 1))

theorem motion_low (hm : Signature m) {d : ℕ} (hd : G m 2*p ≤ 24*d)
    (A B : RingAt m p) (c : (PrimeFieldClosure p)[X]) {h : ℕ} (hh : h < p) :
    gen m p 2 ∣ ((motion d A B c)^24).coeff h := by
  apply gen_dvd
  intro j
  simp only [exponent, ite_true]
  exact sum_dvd hm (Nat.le_add_right _ j.val) hd hh
    (base_dvd m p 2 j) (slotOne_dvd m p 2 j) _ _ _ _ _

theorem rel_bound (hm : Signature m) (p : ℕ) [Fact p.Prime] :
    Wt p 1 (22/p) ((relVec m p).coeff 0) := by
  rw [rel_zero]
  exact ((baseWt hm p 0).add (baseWt hm p 1)).sub (baseWt hm p 2)

theorem motion_weight (hm : Signature m) {d : ℕ} {A B : RingAt m p}
    (ha : Wt p 1 (38.75-d*(22/p)) A) (hb : Wt p 1 4.75 B)
    (c : (PrimeFieldClosure p)[X]) :
    Moving 38.75 (motion d A B c) := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := Moving.var.add (Moving.const (baseWt hm p 2))
  have hy : Wt p 1 12 (base m p 1 ^ p) := ((baseWt1 hm p).pow p).mono (by field_simp; exact le_rfl)
  have hu : Moving 22 ((X+C (base m p 2))^p) := (h.pow p).mono (by field_simp; exact le_rfl)
  have hs := (Moving.const (slotWt hm p 2)).sub (Moving.carry (baseWt hm p 2) c)
  apply Moving.add
  · exact ((h.pow d).mul (Moving.const ha)).mono (by linarith)
  · have hv := ((Moving.const hy).mul hs).sub
      ((hu.mul (Moving.const (slotWt1 hm p))).mono (by norm_num : (22:ℝ)+12 ≤ 12+22))
    exact ((Moving.const hb).mul hv).mono (by norm_num)

theorem rel_slot_bound (hm : Signature m) {T : ℤ[X]}
    (hT : (X+1)^p - X^p - 1 = C (p:ℤ)*T) :
    Wt p 1 22 ((relVec m p).coeff 1) := by
  let c := T.map (Int.castRingHom (PrimeFieldClosure p))
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx := ((baseWt hm p 0).homog (baseWt hm p 1) p c).mono
    (show (p:ℝ)*(22/p) ≤ 22 by field_simp; exact le_rfl)
  have hy := ((baseWt hm p 2).homog (rel_bound hm p) p c).mono
    (show (p:ℝ)*(22/p) ≤ 22 by field_simp; exact le_rfl)
  have hr := rel_one m p hT
  dsimp only at hr
  rw [show (relVec m p).coeff 1 = _ from
    (eq_sub_of_add_eq' (eq_add_of_sub_eq hr.symm))]
  exact ((((slotWt hm p 0).add (slotWt hm p 1)).sub hx).add hy).sub (slotWt hm p 2)

theorem eval_motion (d : ℕ) (A B : RingAt m p) {T : ℤ[X]}
    (hT : (X+1)^p - X^p - 1 = C (p:ℤ)*T) :
    let c := T.map (Int.castRingHom (PrimeFieldClosure p))
    let x := base m p 0
    let y := base m p 1
    (motion d A B c).eval ((relVec m p).coeff 0) + (relVec m p).coeff 1 * (B*y^p) =
      (x+y)^d*A + B * (alternating m p - y^p * hom p c x y) := by
  dsimp only
  simp only [motion, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_sumCarry]
  rw [show (relVec m p).coeff 0 + base m p 2 = base m p 0 + base m p 1 by
    rw [rel_zero, sub_add_cancel], add_pow_char (base m p 0) (base m p 1) p]
  have hs := rel_one m p hT
  dsimp only at hs
  unfold hom alternating
  linear_combination - B * base m p 1 ^ p * hs

theorem sum_test {d : ℕ} {A B : RingAt m p} {T : ℤ[X]}
    (hm : Signature m) (hd : G m 2*p ≤ 24*d)
    (ha : Wt p 1 (38.75-d*(22/p)) A) (hb : Wt p 1 4.75 B)
    (hT : (X+1)^p - X^p - 1 = C (p:ℤ)*T) :
    let c := T.map (Int.castRingHom (PrimeFieldClosure p))
    let x := base m p 0
    let y := base m p 1
    ((x+y)^d*A + B * (alternating m p - y^p * hom p c x y))^24 ∈ test m p 2 := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  intro c x y
  have hmove := eval_motion d A B hT
  dsimp only at hmove
  rw [← hmove]
  have hv := motion_weight hm ha hb c
  have he := hv.eval (rel_bound hm p)
  have hq : Wt p 1 16.75 (B*y^p) := (hb.mul ((baseWt1 hm p).pow p)).mono (by
    rw [show (p:ℝ)*(12/p) = 12 by field_simp]
    norm_num)
  have hf := he.add (((rel_slot_bound hm hT).mul hq).mono (by norm_num))
  refine split_slot hf he (hq.mono (by norm_num)) rfl (by norm_num) ?_
  rw [← eval_pow]
  exact split_base ((hv.pow 24).mono (by norm_num)) (rel_bound hm p)
    (fun _ h => motion_low hm hd A B c h)

#print axioms sum_test
end WittABC.Campana.OneRow.Assembly
