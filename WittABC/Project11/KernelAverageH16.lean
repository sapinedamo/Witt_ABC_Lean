import WittABC.Project11.MomentBoundsH16
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace WittABC.Project11.Moment
open Finset Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open MeasureTheory
open scoped ENNReal

/-! Rate r/3. Positive convolutions permit a signed minorant without
expanding the positive part of every successive convolution. -/

def weight (r : ℕ) (t : ℝ) := (r:ℝ)/3 * exp (-((r:ℝ)/3)*t)
def atom (i : ℕ) (x : ℝ) := exp (-x/3)^i
def conv (r : ℕ) (F : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (weight r t) * F (x-t)

def Average (r : ℕ) (x : ℝ) (S : Set ℝ) (g : ℝ → ℝ) (v : ℝ) :=
  IntegrableOn (fun t => weight r t * g (x-t)) S ∧
  (∫ t in S, weight r t * g (x-t)) = v

namespace Average
variable {r i : ℕ} {x a b : ℝ} {S : Set ℝ} {f g : ℝ → ℝ}

theorem add (hf : Average r x S f a) (hg : Average r x S g b) :
    Average r x S (fun u => f u + g u) (a + b) := by
  simp only [Average,mul_add]
  exact ⟨hf.1.add hg.1, (integral_add hf.1 hg.1).trans (congrArg₂ (· + ·) hf.2 hg.2)⟩

theorem sub (hf : Average r x S f a) (hg : Average r x S g b) :
    Average r x S (fun u => f u - g u) (a - b) := by
  simp only [Average,mul_sub]
  exact ⟨hf.1.sub hg.1, (integral_sub hf.1 hg.1).trans (congrArg₂ (· - ·) hf.2 hg.2)⟩

theorem scale (hf : Average r x S f a) (b : ℝ) :
    Average r x S (fun u => b * f u) (b*a) := by
  simp only [Average, mul_left_comm (weight r _) b]
  refine ⟨hf.1.const_mul _, ?_⟩
  rw [integral_const_mul, hf.2]

theorem lower (hf : Average r x S f a) {F : ℝ → ℝ≥0∞}
    (hm : MeasurableSet S) (hs : S ⊆ Set.Ioi 0)
    (h : ∀ t ∈ S, ENNReal.ofReal (f (x-t)) ≤ F (x-t)) :
    ENNReal.ofReal a ≤ conv r F x := by
  let w := fun t => weight r t * f (x-t)
  have hw : Integrable w (volume.restrict S) := hf.1
  have hp := hw.pos_part
  rw [← hf.2]
  apply le_trans (ENNReal.ofReal_le_ofReal (integral_mono hw hp (fun t => le_max_left _ _)))
  rw [ofReal_integral_eq_lintegral_ofReal hp (Filter.Eventually.of_forall (fun t => le_max_right _ _))]
  refine le_trans (setLIntegral_mono' (g := fun t =>
    ENNReal.ofReal (weight r t) * F (x-t)) hm ?_) (lintegral_mono' (Measure.restrict_mono hs le_rfl) le_rfl)
  intro t ht
  change ENNReal.ofReal (max (weight r t * f (x-t)) 0) ≤ _
  by_cases hh : 0 ≤ weight r t * f (x-t)
  · rw [max_eq_left hh, ENNReal.ofReal_mul (by unfold weight; positivity)]
    exact mul_le_mul_right (h t ht) _
  · rw [max_eq_right (le_of_not_ge hh), ENNReal.ofReal_zero]
    exact zero_le

theorem density (r i : ℕ) (x t : ℝ) : weight r t * atom i (x-t) =
    ((r:ℝ)/3 * atom i x) * exp (((i:ℝ)-r)/3 * t) := by
  unfold weight atom
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
  congr 2
  ring

theorem full (hi : i < r) (x : ℝ) :
    Average r x (Set.Ioi 0) (atom i) ((r:ℝ)/(r-i:ℝ) * atom i x) := by
  have hi' : (i:ℝ) < r := by exact_mod_cast hi
  have hn : ((i:ℝ)-r)/3 < 0 := by linarith
  simp only [Average, density]
  refine ⟨(integrableOn_exp_mul_Ioi hn 0).const_mul _,?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi hn, mul_zero, exp_zero, ← neg_sub (r:ℝ)]
  field_simp

theorem cut (hi : i < r) (hx : 0 ≤ x) :
    Average r x (Set.Ioc 0 x) (atom i) ((r:ℝ)/(r-i:ℝ) * (atom i x - atom r x)) := by
  have hi' : (i:ℝ) < r := by exact_mod_cast hi
  have hn : ((i:ℝ)-r)/3 < 0 := by linarith
  simp only [Average, density]
  refine ⟨(Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self, ?_⟩
  rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left exp hn.ne, smul_eq_mul, integral_exp, mul_zero, exp_zero]
  have he : atom i x * exp (((i:ℝ)-r)/3*x) = atom r x := by
    rw [atom, atom, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← exp_add]
    congr 1
    ring
  rw [← he, ← neg_sub (r:ℝ)]
  field_simp
  ring

end Average
end WittABC.Project11.Moment
