import WittABC.ABC.Effective

/-! The two integer clocks and the strict price increment in Transport §13. -/
noncomputable section
namespace WittABC.Transport
open Real

def marking (μ y : ℝ) : ℕ := ⌈exp (μ*y)⌉₊
def steps (μ y : ℝ) : ℕ := ⌈exp ((μ+0.01)*y)⌉₊
def copies (w m : ℝ) : ℕ := ⌊600 * (w+1) * m⌋₊ + 1

theorem marking_pos (μ y : ℝ) : 0 < (marking μ y : ℝ) :=
  (exp_pos _).trans_le (Nat.le_ceil _)

theorem steps_pos (μ y : ℝ) : 0 < steps μ y :=
  Nat.ceil_pos.mpr (exp_pos _)

theorem exp_gap {y : ℝ} (hy : 10^5 ≤ y) : 120000 * y < exp (0.01 * y) := by
  have he := add_one_le_exp (y/1000)
  calc
    _ < (100:ℝ)^9 * (y/1000) := by linarith
    _ ≤ exp (y/1000)^9 * exp (y/1000) := by gcongr <;> linarith
    _ = _ := by
      rw [← pow_succ, ← exp_nat_mul]
      congr 1
      push_cast
      ring

theorem growth {μ y : ℝ} (hμ : 0 ≤ μ) (hy : 10^5 ≤ y) :
    15000 * y < ((steps μ y : ℝ) - 1) / (2 * marking μ y) := by
  have hm := marking_pos μ y
  have h : 1 ≤ exp (μ*y) := one_le_exp_iff.mpr (mul_nonneg hμ (by linarith))
  have hceil : (marking μ y : ℝ) ≤ 2 * exp (μ*y) :=
    (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith)
  have hN : exp (μ*y) * exp (0.01*y) ≤ (steps μ y : ℝ) := by
    rw [← exp_add, ← add_mul]
    exact Nat.le_ceil _
  rw [lt_div_iff₀ (by positivity)]
  have h1 := mul_lt_mul_of_pos_left (exp_gap hy) (exp_pos (μ*y))
  have h2 := mul_le_mul_of_nonneg_left hceil (show 0 ≤ y by linarith)
  have h3 := mul_le_mul_of_nonneg_left h (show 0 ≤ y by linarith)
  linarith

/-- Induction selects an actual prefix at every length. -/
theorem exhaust {ι : Type} {μ y Δ d pc : ℝ} (hμ : 0 ≤ μ) (hy : 10^5 ≤ y)
    (hΔ : Δ ≤ y) (hd : 0 ≤ d) (hd' : d < 15000)
    (price : List ι → ℝ)
    (start : ∃ i, pc - d * Δ ≤ price [i])
    (finish : ∀ a : List ι, a.length = steps μ y → price a ≤ pc)
    (step : ∀ a : List ι, 1 ≤ a.length → a.length < steps μ y →
      ∃ i, price a + 1 / (2 * marking μ y) < price (a ++ [i])) : False := by
  let m : ℝ := marking μ y
  have chain (j : ℕ) (hj : j + 1 ≤ steps μ y) :
      ∃ a : List ι, a.length = j + 1 ∧ pc - d * Δ + j / (2 * m) ≤ price a := by
    induction j with
    | zero =>
      obtain ⟨i, hi⟩ := start
      exact ⟨[i], rfl, by simpa using hi⟩
    | succ j ih =>
      obtain ⟨a, hlen, h⟩ := ih (by omega)
      obtain ⟨i, hi⟩ := step a (by omega) (by omega)
      refine ⟨a ++ [i], by simp [hlen], ?_⟩
      rw [Nat.cast_succ, add_div, ← add_assoc]
      exact (add_le_add_left h _).trans hi.le
  have hp := steps_pos μ y
  obtain ⟨a, hlen, h⟩ := chain (steps μ y - 1) (by omega)
  rw [Nat.cast_sub hp, Nat.cast_one] at h
  have hb := (mul_le_mul_of_nonneg_left hΔ hd).trans
    (mul_le_mul_of_nonneg_right hd'.le (by linarith : 0 ≤ y))
  unfold m at h
  linarith [growth hμ hy, finish a (by omega)]

end WittABC.Transport
