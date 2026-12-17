import WittABC.H16.Fixed
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Transfer of the integral labels through the polarization matrix. -/
noncomputable section
namespace WittABC.H16.Polar
open Matrix Finset Real
set_option maxHeartbeats 1400000
variable {α β : Type} [Fintype β] {A : Matrix α β ℤ} {J D : ℤ}

theorem labelCongr {z y : β → ℤ} {M : ℤ} (h : ∀ j, M ∣ z j-y j) (i : α) :
    M ∣ (A *ᵥ z) i - (A *ᵥ y) i := by
  simp only [mulVec,dotProduct,← sum_sub_distrib,← mul_sub]
  exact dvd_sum (fun j _ => dvd_mul_of_dvd_right (h j) _)

theorem labelDiv (z : β → ℤ) (i : α) :
    J ∣ ((J • A) *ᵥ z) i := by
  simp only [mulVec,dotProduct,Matrix.smul_apply,smul_eq_mul]
  exact dvd_sum (fun j _ => dvd_mul_of_dvd_left (dvd_mul_right J _) _)

theorem rowBound (hj : 0 ≤ J) (hb : ∀ i j, 0 ≤ A i j ∧ A i j ≤ D) (i : α) :
    (∀ j, 0 ≤ (J • A) i j ∧ (J • A) i j ≤ J * D) ∧
    ∑ j, |(J • A) i j| ≤ (Fintype.card β:ℤ) * J * D := by
  have he (j) : 0 ≤ (J • A) i j ∧ (J • A) i j ≤ J * D :=
    ⟨mul_nonneg hj (hb i j).1,mul_le_mul_of_nonneg_left (hb i j).2 hj⟩
  refine ⟨he,?_⟩
  calc
    _ ≤ ∑ _j : β, J * D := sum_le_sum fun j _ => (abs_of_nonneg (he j).1).le.trans (he j).2
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

theorem centerBound (i : α) {w : ℝ} (z : β → ℤ) (hz : ∀ j, |(z j:ℝ)| ≤ w) :
    |((A *ᵥ z) i:ℝ)| ≤ ((∑ j, |A i j| : ℤ):ℝ) * w := by
  simp only [mulVec,dotProduct,Int.cast_sum,Int.cast_abs,Int.cast_mul,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)

def channelOrder (H : ℝ) := ⌈4.085*(len:ℝ)/L⌉₊ * ⌈H^3⌉₊

#print axioms labelCongr
#print axioms labelDiv
#print axioms rowBound
#print axioms centerBound
end WittABC.H16.Polar