import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! The coordinates and two exact identities of Transport §6. -/
namespace WittABC.H16

abbrev Slot (E : ℕ) := (Fin 3 × Fin E) ⊕ Fin 2
abbrev Coord {E : ℕ} (d : Slot E → ℕ) := Option (Σ i, Fin (d i))

def read {E : ℕ} {d : Slot E → ℕ} (z : Coord d → ℤ) (i : Slot E) : ℤ :=
  ∑ j : Fin (d i), z (some ⟨i,j⟩) * z none ^ j.val

def entry {E : ℕ} (v : Slot E → ℤ) (i : Fin 3) : ℤ :=
  ∏ j : Fin E, v (.inl (i,j)) ^ (j.val+1)

def Valid {E : ℕ} (v : Slot E → ℤ) : Prop :=
  (∀ i, entry v i ≠ 0) ∧ entry v 0 + entry v 1 = entry v 2 ∧
    entry v 0 * v (.inr 0) + entry v 1 * v (.inr 1) = 1

end WittABC.H16