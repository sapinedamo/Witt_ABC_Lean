import WittABC.Campana.Jets334

/-! S. Pineda Montoya, Campana (16 December 2026), §3.2, rows two and three,
and the three refined budgets. Normalize the two summands so that the
second has smaller or equal threshold. -/
noncomputable section
namespace WittABC.Campana.Extra

inductive Row where
  | s245
  | s237
  | refined334
  | refined245
  | refined237

namespace Row
def t : Row → ℕ
  | .refined334 => 24
  | .s245 | .refined245 => 40
  | .s237 | .refined237 => 84
def k : Row → ℕ
  | .s245 => 2500
  | .s237 => 9300
  | .refined334 => 920
  | .refined245 => 2447
  | .refined237 => 9102
def dim : Row → ℕ
  | .refined334 => 10
  | .s245 | .refined245 => 11
  | .s237 | .refined237 => 12
def scale : Row → ℕ
  | .refined334 => 72
  | .s245 | .refined245 => 128
  | .s237 | .refined237 => 288
def deg : Row → ℕ
  | .refined334 => 22
  | .s245 | .refined245 => 35
  | .s237 | .refined237 => 70
def W : Row → ℝ
  | .refined334 => 49.060
  | .s245 | .refined245 => 81.041
  | .s237 | .refined237 => 169.023

theorem t_pos (r : Row) : 0 < r.t := by cases r <;> decide
theorem k_pos (r : Row) : 0 < r.k := by cases r <;> decide
theorem scale_pos (r : Row) : 0 < r.scale := by cases r <;> decide
end Row

def Signature (r : Row) (m : Fin 3 → ℕ) : Prop :=
  match r with
  | .refined334 => m = ![3,3,4] ∨ m = ![4,3,3] ∨ m = ![4,3,3]
  | .s245 | .refined245 => m = ![4,2,5] ∨ m = ![5,2,4] ∨ m = ![5,4,2]
  | .s237 | .refined237 => m = ![3,2,7] ∨ m = ![7,2,3] ∨ m = ![7,3,2]

def G (r : Row) (m : Fin 3 → ℕ) (i : Fin 3) : ℕ := r.t - r.t / m i

variable {r : Row} {m : Fin 3 → ℕ}

theorem Signature.lower (hm : Signature r m) : ∀ i, 2 ≤ m i := by
  cases r <;> rcases hm with rfl | rfl | rfl <;> decide

theorem Signature.card (hm : Signature r m) : Fintype.card (Slot m) ≤ r.dim := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_succ]
  cases r <;> rcases hm with rfl | rfl | rfl <;> decide

#print axioms Row.t_pos
#print axioms Row.k_pos
#print axioms Row.scale_pos
#print axioms Signature.lower
#print axioms Signature.card
end WittABC.Campana.Extra
