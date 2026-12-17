import WittABC.Project11.LaurentLists
import WittABC.Project11.LaurentPair

/-! Direct kernel checks of the four signed definite-integral lower bounds.
The first product has 63,504 summands. Split it into four contiguous blocks
to limit peak memory during reduction. No unverified numerical input is used. -/
noncomputable section
namespace WittABC.Project11.Laurent
open Finset Real MeasureTheory
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

set_option maxRecDepth 30000
set_option maxHeartbeats 500000000

theorem middle_check :
    -415410 * (D:ℤ)^2 ≤ (Q:ℤ) * sums 9680000 10917900 mid rhs := by decide +kernel

theorem negative_check :
    -12536195 * (D:ℤ)^2 ≤ (Q:ℤ) * sums 10917900 55000000 (minusTau 6) (tau 60) := by
  decide +kernel

theorem positive_check :
    2665 * (D:ℤ)^2 ≤ (Q:ℤ) * sums 10917900 47540000 posTail (tau 60) := by decide +kernel

private theorem split_rows (L : List Term) :
    sums (-10358000) 9680000 L rhs =
      sums (-10358000) 9680000 (L.take 63) rhs +
      sums (-10358000) 9680000 (L.drop 63) rhs := by
  unfold sums
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

private abbrev more (L : List Term) := L.drop 63
private theorem first :
    1289335708001 * 10^100 ≤ sums (-10358000) 9680000 (lhs.take 63) rhs := by decide +kernel
private theorem second :
    5700946800 * 10^100 ≤ sums (-10358000) 9680000 ((more lhs).take 63) rhs := by decide +kernel
private theorem third :
    -140704332 * 10^100 ≤ sums (-10358000) 9680000 ((more (more lhs)).take 63) rhs := by
  decide +kernel
private theorem fourth :
    4240503 * 10^100 ≤ sums (-10358000) 9680000 (more (more (more lhs))) rhs := by decide +kernel

theorem left_check :
    12949000 * (D:ℤ)^2 ≤ (Q:ℤ) * sums (-10358000) 9680000 lhs rhs := by
  rw [split_rows lhs,split_rows (more lhs),split_rows (more (more lhs))]
  have h := add_le_add first (add_le_add second (add_le_add third fourth))
  exact le_trans (by decide +kernel) (mul_le_mul_of_nonneg_left h (by decide : (0:ℤ) ≤ Q))

#print axioms left_check
#print axioms middle_check
#print axioms negative_check
#print axioms positive_check

/- Tighter roundings to recover the original comparison interface as well. -/
theorem fine_left :
    12949001 * (D:ℤ)^2 ≤ (Q:ℤ) * sums (-10358000) 9680000 lhs rhs := by
  rw [split_rows lhs,split_rows (more lhs),split_rows (more (more lhs))]
  have h := add_le_add first (add_le_add second (add_le_add third fourth))
  exact le_trans (by decide +kernel) (mul_le_mul_of_nonneg_left h (by decide : (0:ℤ) ≤ Q))

theorem fine_middle :
    -415408 * (D:ℤ)^2 ≤ (Q:ℤ) * sums 9680000 10917900 mid rhs := by decide +kernel

theorem fine_negative :
    -12536191 * (D:ℤ)^2 ≤ (Q:ℤ) * sums 10917900 55000000 (minusTau 6) (tau 60) := by
  decide +kernel

theorem fine_positive :
    2668 * (D:ℤ)^2 ≤ (Q:ℤ) * sums 10917900 47540000 posTail (tau 60) := by decide +kernel

end WittABC.Project11.Laurent
