import WittABC.H16.FormsBlocks

/-! Transport A.1 and B.1. Explicit truncation of the pure power tests.

The moving weight calculation of Orders §3.2 separates the base exponent.
The characteristic-p Witt energy bound gives a uniform cutoff depending
only on the length, also for exponents divisible by the characteristic. -/
noncomputable section
namespace WittABC.H16
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial
open WittABC.Generic Finset Real
set_option maxHeartbeats 1200000

variable {p s N n k : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
  {f : WP (Fin 2) s K}

omit [NeZero s] in
theorem moving_weight {P : ℝ} (hd : Low (xWt p) P f) (n : ℕ) :
    Low (xWt p) (n * P) (powX p n f) := by
  have h : WLow (xWt p) 1 (wx (s := s) (R := K) (p := p) (0:Fin 2)) := by
    intro j
    rw [one_mul]
    exact Low.X (by simp [xWt,wt])
  unfold powX
  apply (hd.scaled (Nat.cast_nonneg (α := ℝ) n)).waeval
  intro i j
  fin_cases i
  · simpa [xWt,wt] using h.pow n j
  · simp [xWt]
    exact Low.X (by simp [xWt])

omit [NeZero s] [Fact p.Prime] in
theorem energy_of_weight {D : ℝ} (h : Deg (wt p) D f) :
    Deg (energy p) (s*D) f := by
  apply (h.scaled (Nat.cast_nonneg (α := ℝ) s)).mono_weight
  intro i
  simp only [energy, Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.isLt.le) (by unfold wt; positivity)

variable [CharP K p]

omit [NeZero s] in
theorem energy_chart {E : ℝ} (he : Deg (energy p) E f) (M : MatW p s K) :
    Deg (energy p) E (pull M f) := by
  unfold pull
  apply he.waeval_energy
  intro i
  apply WEnergy.sum
  intro j _
  exact WEnergy.map_C.mul WEnergy.wx

/-- At a given cutoff only powers with nP − Qₙ < E can impose a row. -/
theorem power_with_energy {P E : ℝ} (hd : Low (xWt p) P f)
    (he : Deg (energy p) E f) (n : ℕ) :
    Low xBase (n*P-E) (powX p n f) := by
  have he' : Deg (energy p) E (powX p n f) := by
    unfold powX
    apply he.waeval_energy
    intro i
    fin_cases i
    · exact WEnergy.wx.pow n
    · exact WEnergy.wx
  apply ((moving_weight hd n).sub_weight he').mono_weight
  rintro ⟨i,j⟩
  simp only [Pi.sub_apply, xWt, energy, xBase, wt]
  by_cases h : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j; simp
    have hv : (1:ℝ) ≤ j.val := by
      exact_mod_cast Nat.pos_of_ne_zero (fun e => hj (Fin.ext e))
    simp [hj]
    exact le_mul_of_one_le_left (by positivity) hv
  · simp [h]
    positivity

omit [NeZero s] in
theorem cut_in_square (hs : 10^5 ≤ s) : 11*(s:ℝ)*scale s ≤ (s:ℝ)^2 := by
  have hs' : (100000:ℝ) ≤ s := by exact_mod_cast hs
  have h0 : 0 < (s:ℝ) := by linarith
  have h := log_le_sub_one_of_pos (show 0 < (s:ℝ)/22 by positivity)
  rw [log_div h0.ne' (by norm_num)] at h
  have hl : 11*scale s ≤ s := by
    unfold scale
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 22 by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_left hl h0.le]

omit [NeZero s] in
theorem threshold_gap (hs : 10^5 ≤ s) (hn : 11*(s:ℝ)*scale s ≤ n) (i j : Fin 3) :
    test s N i j n ≤ n*dir s N i j - s*(N:ℝ) := by
  have hL := (scale_bounds hs).1
  have hB : 0 ≤ bed s N := by unfold bed; positivity
  have hN : 2*scale s * bed s N = N := mul_div_cancel₀ _ (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hn hB
  have h₂ : 11 * (s:ℝ) * N / 2 ≤ n * bed s N := by
    linarith only [h₁, congrArg (fun x => (s:ℝ)*x) hN]
  have h₃ : 2.754 ≤ scale s := by
    unfold scale
    exact le_add_of_nonneg_left (log_nonneg (by exact_mod_cast (show 1 ≤ s by omega)))
  have h₄ : 2.754 * bed s N ≤ N/2 := by
    linarith only [hN, mul_le_mul_of_nonneg_right h₃ hB]
  have h₅ : 0 ≤ (s:ℝ)*N := by positivity
  unfold test dir
  by_cases h : i = j <;> by_cases he : n = 2 <;>
    simp only [h, he, ite_true, ite_false] at * <;> linarith only [h₂,h₄,h₅,hB]

theorem large_power {i j : Fin 3} (hs : 10^5 ≤ s)
    (hd : Low (xWt p) (dir s N i j) f) (he : Deg (energy p) (s*(N:ℝ)) f)
    (hn : 11*(s:ℝ)*scale s ≤ n) :
    Low xBase (test s N i j n) (powX p n f) :=
  (power_with_energy hd he n).mono (threshold_gap hs hn i j)

theorem finite_chart_iff (Γ : Fin 3 → MatW p s K) (i j : Fin 3)
    (hs : 10^5 ≤ s) (x : forms p s N K) :
    x ∈ oneChart Γ N i j ↔
      Low (xWt p) (dir s N i j) (pull (Γ j) x.val) ∧
      ∀ n ∈ Ico 2 (s^2), Low xBase (test s N i j n) (powX p n (pull (Γ j) x.val)) := by
  rw [oneChart_iff]
  constructor
  · exact fun ⟨hd,h⟩ => ⟨hd,fun n hn => h n (mem_Ico.mp hn).1⟩
  rintro ⟨hd,h⟩
  refine ⟨hd,fun n hn => ?_⟩
  by_cases h' : n < s^2
  · exact h n (mem_Ico.mpr ⟨hn,h'⟩)
  exact large_power hs hd (energy_chart (energy_of_weight (formsHomog x).deg) _)
    ((cut_in_square hs).trans (by exact_mod_cast le_of_not_gt h'))

#print axioms moving_weight
#print axioms energy_of_weight
#print axioms energy_chart
#print axioms power_with_energy
#print axioms cut_in_square
#print axioms threshold_gap
#print axioms large_power
#print axioms finite_chart_iff
end WittABC.H16
