import WittABC.Project11.Application
import WittABC.Campana.Columns334
import WittABC.ExcessMultiplicities.Rows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Campana §3.4. The one-row criterion at k = 930 is applied to the
integral point and the three actual polynomial columns of (3.3). -/
noncomputable section
namespace WittABC.Campana.OneRow
open MvPolynomial Real Arithmetic Project11 ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

def Signature (m : Fin 3 → ℕ) : Prop :=
  m = ![3,3,4] ∨ m = ![4,3,3]

def G (m : Fin 3 → ℕ) (i : Fin 3) := if m i = 3 then 16 else 18

def input (m x : Fin 3 → ℕ) : System (Slot m) Unit (Fin 3) where
  point := point m x
  rel := fun _ => relation m
  col := fun _ => column m (G m 2)
  mult := fun _ i => if i = 2 then 1 else G m i
  weight := fun j => log (coord (m j.1) (x j.1) j.2) / (72 * log (x 2))
  cap := fun _ => (49.065 * log (x 2) - G m 0 * (log (x 2) - log (x 0))
    - G m 1 * (log (x 2) - log (x 1))) / (72 * log (x 2))
  avoid := ↑(x 0 * x 1 * x 2)

variable {m x : Fin 3 → ℕ}

theorem Signature.lower (hm : Signature m) : ∀ i, 3 ≤ m i := by
  rcases hm with rfl|rfl <;> decide

theorem Signature.upper (hm : Signature m) : ∀ i, m i ≤ 4 := by
  rcases hm with rfl|rfl <;> decide

theorem Signature.card (hm : Signature m) : Fintype.card (Slot m) ≤ 10 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_succ]
  rcases hm with rfl|rfl <;> decide

theorem columnLog (hm : Signature m) (hf : ∀ i, Full (m i) (x i)) :
    let L := log (lastValue (m 2) (G m 2) (x 2))
    (G m 2 - 1 + 1/7 : ℝ) * log (x 2) ≤ L ∧ L ≤ 18 * log (x 2) := by
  dsimp only
  rw [lastValue, Nat.cast_mul, Nat.cast_pow, log_mul
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hf 2).1.ne'))
    (Nat.cast_ne_zero.mpr (bundle_pos _ _).ne'), log_pow]
  have h := bundle_bounds (hf 2) (show 0 < m 2 from lt_of_lt_of_le (by decide) (hm.lower 2))
  have hh := log_natCast_nonneg (x 2)
  rcases hm with rfl | rfl <;> norm_num [G] at h ⊢ <;> constructor <;> linarith

set_option maxHeartbeats 800000

theorem oneRow (hm : Signature m) (hf : ∀ i, Full (m i) (x i))
    (hs : x 0 + x 1 = x 2) (hab : Nat.Coprime (x 0) (x 1)) :
    (input m x).Valid 1 930 (72 * log (x 2)) := by
  have lo := hm.lower
  have hi := hm.upper
  have pos (i) := (hf i).1
  have hh : 0 < log (x 2) := log_pos (by exact_mod_cast (show 1 < x 2 by
    have := pos 0; have := pos 1; omega))
  have hj : 0 < 72 * log (x 2) := by positivity
  have le (i) : x i ≤ x 2 := by fin_cases i <;> simp <;> omega
  have ll (i) : log (x i) ≤ log (x 2) :=
    log_le_log (by exact_mod_cast pos i) (by exact_mod_cast le i)
  have ge : G m 2 ≤ 18 := by unfold G; split <;> decide
  have hc := columnLog hm hf
  have he (i) := eval_column lo hf (G m 2) i
  constructor
  · rintro ⟨i,j⟩
    simp only [input, point, height_nat (coord_pos ..), div_mul_cancel₀ _ hj.ne', le_refl, true_and]
    have hle := (coord_le (hf i) (lt_of_lt_of_le (by decide) (lo i)) j).trans (le i)
    rw [div_le_iff₀ hj]
    linarith [log_le_log (by exact_mod_cast coord_pos (m i) (x i) j :
      (0:ℝ) < coord (m i) (x i) j) (by exact_mod_cast hle : (coord (m i) (x i) j : ℝ) ≤ x 2)]
  · intro i
    exact ⟨smallCoeffs (degree_relation hi) (coeff_relation lo) hj.le, eval_relation lo hf hs⟩
  · intro r _ i
    refine ⟨smallCoeffs (degree_column hi ge i) (coeff_column m (G m 2) i) hj.le, ?_, ?_⟩
    · simp only [input, G]
      split <;> first | decide | split <;> decide
    · simp only [input, he]
      split
      · rw [height_nat (lastValue_pos (hf 2) _)]
        exact ⟨by exact_mod_cast lastValue_pos (hf 2) _, by linarith [hc.2]⟩
      · rw [height_nat (pos i)]
        exact ⟨by exact_mod_cast pos i, by linarith [ll i]⟩
  · intro r _ i j hij
    have hac : Nat.Coprime (x 0) (x 2) := by rw [← hs]; exact Nat.coprime_self_add_right.mpr hab
    have hbc : Nat.Coprime (x 1) (x 2) := by rw [← hs]; exact Nat.coprime_add_self_right.mpr hab.symm
    have h0 := lastValue_coprime (hf 2) (by have := lo 2; omega) hac (G m 2)
    have h1 := lastValue_coprime (hf 2) (by have := lo 2; omega) hbc (G m 2)
    simp only [input, he, Nat.isCoprime_iff_coprime]
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact hab | exact hab.symm | exact h0 | exact h1 | exact h0.symm | exact h1.symm
  · intro r _
    simp only [input, he, Fin.sum_univ_three]
    norm_num [height_nat (pos 0), height_nat (pos 1), height_nat (lastValue_pos (hf 2) _)]
    have h0 := log_natCast_nonneg (x 0)
    have h1 := log_natCast_nonneg (x 1)
    have h2 := hc.1
    rcases hm with rfl|rfl <;> norm_num [G] at h2 ⊢ <;> constructor
    all_goals field_simp; linarith
  · exact Int.ofNat_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos (pos 0) (pos 1)) (pos 2)).ne'
  · have nz (i) : (x i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos i).ne'
    simp only [input, height_nat (Nat.mul_pos (Nat.mul_pos (pos 0) (pos 1)) (pos 2))]
    norm_num only [Nat.cast_mul, Nat.cast_ofNat,
      log_mul (mul_ne_zero (nz 0) (nz 1)) (nz 2), log_mul (nz 0) (nz 1)]
    linarith [ll 0,ll 1]

#print axioms oneRow
end WittABC.Campana.OneRow
