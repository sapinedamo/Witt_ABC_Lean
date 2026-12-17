import WittABC.Campana.WeightTools334
import WittABC.Campana.LowOrders334

/-! Campana §3.3, moving the sum by one formal base slot.
The coefficient of index h is charged h times the bound on that slot. -/
noncomputable section
namespace WittABC.Campana.OneRow.Assembly
open ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Finset

variable {m : Fin 3 → ℕ} {p : ℕ} [Fact p.Prime]

open Polynomial

def Moving (w : ℝ) (P : (RingAt m p)[X]) : Prop :=
  ∀ n : ℕ, Wt p 1 (w - n * (22 / p)) (P.coeff n)

namespace Moving
variable {w v : ℝ} {P Q : (RingAt m p)[X]}

theorem mono (ha : Moving w P) (h : w ≤ v) : Moving v P :=
  fun n => (ha n).mono (by linarith)

theorem add (ha : Moving w P) (hb : Moving w Q) : Moving w (P + Q) := by
  intro n
  rw [coeff_add]
  exact (ha n).add (hb n)

theorem sub (ha : Moving w P) (hb : Moving w Q) : Moving w (P - Q) := by
  intro n
  rw [coeff_sub]
  exact (ha n).sub (hb n)

theorem mul (ha : Moving w P) (hb : Moving v Q) : Moving (w+v) (P*Q) := by
  intro n
  rw [coeff_mul]
  apply Wt.sum
  intro a h
  have he := mem_antidiagonal.mp h
  exact ((ha a.1).mul (hb a.2)).mono (by rw [← he, Nat.cast_add]; exact le_of_eq (by ring))

theorem const {r : RingAt m p} (ha : Wt p 1 w r) : Moving w (C r) := by
  intro n
  rw [coeff_C]
  split
  · subst n; simpa using ha
  · exact Submodule.zero_mem _

theorem var : Moving (22/(p:ℝ)) (X : (RingAt m p)[X]) := by
  intro n
  rw [coeff_X]
  split
  · subst n; simpa using (Wt.one (p := p) (ω := 1) (dep := fun _ : Slot m => 2)
      (K := PrimeFieldClosure p))
  · exact Submodule.zero_mem _

theorem pow (ha : Moving w P) (n : ℕ) : Moving (n*w) (P^n) := by
  induction n with
  | zero =>
    simpa using (const (Wt.one (p := p) (ω := 1) (dep := fun _ : Slot m => 2)
      (K := PrimeFieldClosure p)))
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul ha

theorem eval {r : RingAt m p} (ha : Moving w P) (hr : Wt p 1 (22/p) r) :
    Wt p 1 w (P.eval r) := by
  rw [eval_eq_sum, Polynomial.sum]
  exact Wt.sum _ fun n _ => ((ha n).mul (hr.pow n)).mono (by linarith)

theorem carry {U : RingAt m p} (hU : Wt p 1 (22/p) U)
    (c : (PrimeFieldClosure p)[X]) :
    Moving 22 (sumCarry p U (fun i => algebraMap (PrimeFieldClosure p) (RingAt m p) (c.coeff i))) := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  intro n
  rw [sumCarry, finsetSum_coeff]
  apply Wt.sum
  intro l hl
  have hle : l ≤ p := by simpa using hl
  have hc : Wt p 1 0 (algebraMap (PrimeFieldClosure p) (RingAt m p) (c.coeff (p-l))) :=
    Wt.C _
  exact (((const ((hU.pow (p-l)).mul hc)).mul (var.pow l)) n).mono (by
    rw [Nat.cast_sub hle]
    field_simp
    exact le_of_eq (by ring))

end Moving
#print axioms Moving.eval
#print axioms Moving.carry
end WittABC.Campana.OneRow.Assembly
