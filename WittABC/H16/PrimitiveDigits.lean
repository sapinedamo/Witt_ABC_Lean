import WittABC.H16.PrimitiveDefs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Realizing a prescribed vector of values by changing the units digit.
All other digits and the base are reduced simultaneously. -/
namespace WittABC.H16
open Finset
set_option maxHeartbeats 1400000
variable {E k : ℕ} {d : Slot E → ℕ} {M : ℤ}

def reduce (z : Coord d → ℤ) (M : ℤ) (j : Coord d) := z j % M

def shift (r : Coord d → ℤ) (y : Slot E → ℤ) : Coord d → ℤ
  | none => r none
  | some ⟨i,j⟩ => r (some ⟨i,j⟩) + if j.val = 0 then y i - read r i else 0

theorem readReduce (z : Coord d → ℤ) (M : ℤ) (i : Slot E) :
    read (reduce z M) i ≡ read z i [ZMOD M] := by
  unfold read reduce
  generalize (univ : Finset (Fin (d i))) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact ((Int.mod_modEq _ _).mul ((Int.mod_modEq _ _).pow _)).add ih

theorem readShift (hd : ∀ i, 0 < d i) (r : Coord d → ℤ) (y : Slot E → ℤ) :
    read (shift r y) = y := by
  funext i
  have h : (∑ j : Fin (d i), (if j.val = 0 then y i - read r i else 0) * r none ^ j.val)
      = y i - read r i := by
    rw [sum_eq_single (⟨0,hd i⟩ : Fin (d i))]
    · simp
    · intro j _ hj
      have hne : j.val ≠ 0 := fun e => hj (Fin.ext e)
      simp [hne]
    · simp
  change (∑ j : Fin (d i), (r (some ⟨i,j⟩) +
    (if j.val = 0 then y i - read r i else 0)) * r none ^ j.val) = _
  simp only [add_mul,sum_add_distrib,h]
  change read r i + (y i - read r i) = _
  ring

theorem shiftCongr (z : Coord d → ℤ) (y : Slot E → ℤ)
    (h : ∀ i, y i ≡ read z i [ZMOD M]) (j : Coord d) :
    M ∣ z j - shift (reduce z M) y j := by
  apply Int.modEq_iff_dvd.mp
  cases j with
  | none => exact Int.mod_modEq _ _
  | some t =>
    obtain ⟨i,j⟩ := t
    have h₀ : (if j.val = 0 then y i - read (reduce z M) i else 0) ≡ 0 [ZMOD M] := by
      split
      · simpa using (h i).sub (readReduce z M i)
      · exact Int.ModEq.refl _
    exact ((Int.mod_modEq _ _).add h₀).trans (by rw [add_zero])

theorem shiftBound (z : Coord d → ℤ) (hm : 0 < M) (hd : ∀ i, d i ≤ k+1)
    (y : Slot E → ℤ) {L : ℤ} (hL : 0 ≤ L) (hy : ∀ i, |y i| ≤ L) (j : Coord d) :
    |shift (reduce z M) y j| ≤ M + (L + ((k:ℤ)+1)*M^(k+1)) := by
  let r := reduce z M
  have hM : 1 ≤ M := by omega
  have hr (j : Coord d) : |r j| ≤ M := by
    unfold r reduce
    rw [abs_of_nonneg (Int.emod_nonneg _ hm.ne')]
    exact (Int.emod_lt_of_pos _ hm).le
  have hread (i : Slot E) : |read r i| ≤ ((k:ℤ)+1)*M^(k+1) := by
    unfold read
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin (d i), M^(k+1) := by
        apply sum_le_sum
        intro l _
        rw [abs_mul,abs_pow,pow_succ']
        exact mul_le_mul (hr _) ((pow_le_pow_left₀ (abs_nonneg _) (hr _) _).trans
          (pow_le_pow_right₀ hM (by have := l.isLt; have := hd i; omega))) (by positivity) hm.le
      _ ≤ _ := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd i) (by positivity)
  cases j with
  | none => exact (hr none).trans (le_add_of_nonneg_right (by positivity))
  | some t =>
    obtain ⟨i,j⟩ := t
    rw [shift]
    refine (abs_add_le _ _).trans (add_le_add (hr _) ?_)
    split
    · exact (abs_sub _ _).trans (add_le_add (hy i) (hread i))
    · rw [abs_zero]
      positivity

#print axioms readReduce
#print axioms readShift
#print axioms shiftCongr
#print axioms shiftBound
end WittABC.H16