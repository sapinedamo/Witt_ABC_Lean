import WittABC.Campana.RelationsExtra
import WittABC.Campana.DegreesExtra
import WittABC.Campana.OrdersExtra
import WittABC.Campana.Sum334

/-! Campana Lemma 3.3, third column. Use the moving determinant identity
from the first row. Budget the second group at its own degree. -/
noncomputable section
namespace WittABC.Campana.Extra.Assembly
open OneRow (base slotOne relVec rel_zero rel_one Wt base_dvd slotOne_dvd RingAt alternating hom)
open OneRow.Assembly (motion eval_motion)
open ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Finset

variable {r : Row} {m : Fin 3 → ℕ} {p : ℕ} [Fact p.Prime]

open Polynomial
set_option maxHeartbeats 1200000

theorem motion_low (hm : Signature r m) {d : ℕ} (hd : G r m 2*p ≤ r.t*d)
    (A B : RingAt m p) (c : (PrimeFieldClosure p)[X]) {h : ℕ} (hh : h < p) :
    gen r m p 2 ∣ ((motion d A B c)^r.t).coeff h := by
  apply gen_dvd
  intro j
  simp only [exponent, ite_true]
  exact sum_dvd hm (Nat.le_add_right _ j.val) hd hh
    (base_dvd m p 2 j) (slotOne_dvd m p 2 j) _ _ _ _ _

theorem rel_bound (hm : Signature r m) (p : ℕ) [Fact p.Prime] :
    Wt p 1 ((r.deg:ℝ)/p) ((relVec m p).coeff 0) := by
  rw [rel_zero]
  exact (((unit_group hm p 0).1).add ((unit_group hm p 1).1)).sub ((unit_group hm p 2).1)

theorem motion_weight (hm : Signature r m) {d : ℕ} {A B : RingAt m p}
    (ha : Wt p 1 (r.allowance-d*((r.deg:ℝ)/p)) A) (hb : Wt p 1 (r.allowance-r.deg-second m) B)
    (c : (PrimeFieldClosure p)[X]) :
    Moving r r.allowance (motion d A B c) := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := (Moving.var r).add (Moving.const ((unit_group hm p 2).1))
  have hy : Wt p 1 (second m:ℝ) (base m p 1 ^ p) := (((second_group m p).1).pow p).mono (by field_simp; exact le_rfl)
  have hu : Moving r (r.deg:ℝ) ((X+C (base m p 2))^p) := (h.pow p).mono (by field_simp; exact le_rfl)
  have hs := (Moving.const (row := r) (unit_group hm p 2).2).sub (Moving.carry (row := r) ((unit_group hm p 2).1) c)
  apply Moving.add
  · exact ((h.pow d).mul (Moving.const ha)).mono (by linarith)
  · have hv := ((Moving.const (row := r) hy).mul hs).sub
      ((hu.mul (Moving.const ((second_group m p).2))).mono (add_comm _ _).le)
    exact ((Moving.const (row := r) hb).mul hv).mono (by linarith)

theorem rel_slot_bound (hm : Signature r m) {T : ℤ[X]}
    (hT : (X+1)^p - X^p - 1 = C (p:ℤ)*T) :
    Wt p 1 (r.deg:ℝ) ((relVec m p).coeff 1) := by
  let c := T.map (Int.castRingHom (PrimeFieldClosure p))
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx := (((unit_group hm p 0).1).homog ((unit_group hm p 1).1) p c).mono
    (show (p:ℝ)*((r.deg:ℝ)/p) ≤ (r.deg:ℝ) by field_simp; exact le_rfl)
  have hy := (((unit_group hm p 2).1).homog (rel_bound hm p) p c).mono
    (show (p:ℝ)*((r.deg:ℝ)/p) ≤ (r.deg:ℝ) by field_simp; exact le_rfl)
  have hr := rel_one m p hT
  dsimp only at hr
  rw [show (relVec m p).coeff 1 = _ from
    (eq_sub_of_add_eq' (eq_add_of_sub_eq hr.symm))]
  exact (((((unit_group hm p 0).2).add ((unit_group hm p 1).2)).sub hx).add hy).sub ((unit_group hm p 2).2)

theorem sum_test {d : ℕ} {A B : RingAt m p} {T : ℤ[X]}
    (hm : Signature r m) (hd : G r m 2*p ≤ r.t*d)
    (ha : Wt p 1 (r.allowance-d*((r.deg:ℝ)/p)) A) (hb : Wt p 1 (r.allowance-r.deg-second m) B)
    (hT : (X+1)^p - X^p - 1 = C (p:ℤ)*T) :
    let c := T.map (Int.castRingHom (PrimeFieldClosure p))
    let x := base m p 0
    let y := base m p 1
    ((x+y)^d*A + B * (alternating m p - y^p * hom p c x y))^r.t ∈ test r m p 2 := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  intro c x y
  have hmove := eval_motion d A B hT
  dsimp only at hmove
  rw [← hmove]
  have hv := motion_weight hm ha hb c
  have he := hv.eval (rel_bound hm p)
  have hq : Wt p 1 (r.allowance-r.deg) (B*y^p) := (hb.mul (((second_group m p).1).pow p)).mono (by
    rw [show (p:ℝ)*((second m:ℝ)/p) = (second m:ℝ) by field_simp]
    linarith)
  have hf := he.add (((rel_slot_bound hm hT).mul hq).mono (by linarith))
  refine split_slot hf he (hq.mono (sub_le_self _ (Nat.cast_nonneg _))) rfl r.total.le ?_
  rw [← eval_pow]
  exact split_base ((hv.pow r.t).mono r.total.le) (rel_bound hm p)
    (fun _ h => motion_low hm hd A B c h)

#print axioms motion_low
#print axioms rel_bound
#print axioms motion_weight
#print axioms rel_slot_bound
#print axioms sum_test
end WittABC.Campana.Extra.Assembly
