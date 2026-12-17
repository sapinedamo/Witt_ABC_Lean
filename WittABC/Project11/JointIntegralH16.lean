import WittABC.Project11.KernelPolyH16

/-! Height §6, reflected event. The two thresholds are x+d and x+2d.
On the first pair V=Z₁/2, W=Z₂ have common rate two. -/
noncomputable section
namespace WittABC.Project11.Joint
open Finset Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open MeasureTheory WittABC.Project11.Moment
open scoped ENNReal

abbrev Event := ℝ → ℝ → ℝ≥0∞

def applySlot (r : ℕ) (a b : ℝ) (F : Event) : Event := fun x d =>
  ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (weight r t) * F (x-a*t) (d+b*t)

def empty : Event := fun x d => if 0 ≤ x+d ∧ x+2*d < 0 then 1 else 0
def W (i : ℕ) := applySlot (6*i) 0 (-1)
def firstPair := applySlot 6 3 1 (W 1 empty)

theorem integral_lower {f : ℝ → ℝ} {F : ℝ → ℝ≥0∞} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ t ∈ Set.Ioc a b, ENNReal.ofReal (f t) ≤ F t) :
    ENNReal.ofReal (∫ t in a..b, f t) ≤ ∫⁻ t in Set.Ioi (0:ℝ), F t := by
  rw [intervalIntegral.integral_of_le hab]
  have hw : IntegrableOn f (Set.Ioc a b) := (hf.integrableOn_Icc (a := a) (b := b)).mono_set Set.Ioc_subset_Icc_self
  have hp := hw.pos_part
  apply le_trans (ENNReal.ofReal_le_ofReal (integral_mono hw hp (fun t => le_max_left _ _)))
  rw [ofReal_integral_eq_lintegral_ofReal hp (Filter.Eventually.of_forall (fun t => le_max_right _ _))]
  have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := fun _ ht => ha.trans_lt ht.1
  refine le_trans (setLIntegral_mono' (g := F) measurableSet_Ioc ?_)
    (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)
  intro t ht
  by_cases hh : 0 ≤ f t
  · simpa only [max_eq_left hh] using h t ht
  · rw [max_eq_right (le_of_not_ge hh), ENNReal.ofReal_zero]
    exact zero_le

theorem exp_int (a b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    (∫ t in a..b, exp (c*t)) = (exp (c*b)-exp (c*a))/c := by
  rw [intervalIntegral.integral_comp_mul_left exp hc, smul_eq_mul,integral_exp]
  ring

theorem density_int (a b : ℝ) {r : ℕ} (hr : 0 < r) :
    (∫ t in a..b, weight r t) = exp (-((r:ℝ)/3)*a) - exp (-((r:ℝ)/3)*b) := by
  unfold weight
  rw [intervalIntegral.integral_const_mul, exp_int _ _ (by exact neg_ne_zero.mpr (by positivity))]
  field_simp
  ring

theorem first_W {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) :
    ENNReal.ofReal (exp (-2*d) * (exp (-x) - exp (-2*x))) ≤ W 1 empty x d := by
  have he : exp (-2*d) * (exp (-x) - exp (-2*x)) =
      ∫ t in (d+x/2)..(d+x), weight 6 t := by
    rw [density_int _ _ (by decide),mul_sub, ← exp_add, ← exp_add]
    push_cast
    congr 2 <;> ring
  rw [he]
  apply integral_lower (by linarith) (by linarith) (by unfold weight; fun_prop)
  intro t ht
  have h : 0 ≤ x-0*t+(d+ -1*t) ∧ x-0*t+2*(d+ -1*t) < 0 := by
    constructor <;> linarith only [ht.1,ht.2]
  rw [empty, ite_eq_left h, mul_one]

def inside (x d t : ℝ) :=
  2*exp (-2*d) * (exp (-x)*exp (-1*t)-exp (-2*x)*exp (2*t))

theorem first_integral (x d : ℝ) :
    (∫ t in 0..x/3, inside x d t) = exp (-2*d) * G x := by
  unfold inside
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    exp_int _ _ (by norm_num),exp_int _ _ (by norm_num),mul_zero,mul_zero, exp_zero]
  have ha : exp (-x)*exp (-1*(x/3)) = atom 4 x := by
    rw [atom, ← exp_nat_mul, ← exp_add]; push_cast; congr 1; ring
  have hb : exp (-2*x)*exp (2*(x/3)) = atom 4 x := by
    rw [atom, ← exp_nat_mul, ← exp_add]; push_cast; congr 1; ring
  have hc : exp (-x) = atom 3 x := by
    rw [atom, ← exp_nat_mul]; push_cast; congr 1; ring
  have he : exp (-2*x) = atom 6 x := by
    rw [atom, ← exp_nat_mul]; push_cast; congr 1; ring
  unfold G
  linear_combination -2 * exp (-2*d) * ha - exp (-2*d) * hb + 2 * exp (-2*d) * hc + exp (-2*d) * he

theorem pair_lower (x : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ENNReal.ofReal (exp (-2*d)) * kernel x ≤ firstPair x d := by
  by_cases hx : 0 ≤ x
  · rw [kernel, ite_eq_left hx, ← ENNReal.ofReal_mul (exp_pos _).le, ← first_integral]
    apply integral_lower le_rfl (by positivity) (by unfold inside; fun_prop)
    intro t ht
    have he : inside x d t = weight 6 t *
        (exp (-2*(d+1*t)) * (exp (-(x-3*t)) - exp (-2*(x-3*t)))) := by
      norm_num [inside,weight]
      simp only [mul_sub, mul_assoc, ← exp_add]
      congr 3 <;> ring
    rw [he, ENNReal.ofReal_mul (by unfold weight; positivity)]
    exact mul_le_mul_right (first_W (by linarith only [ht.2]) (by linarith only [ht.1,hd])) _
  · rw [kernel, ite_eq_right hx, mul_zero]
    exact zero_le

#print axioms pair_lower
end WittABC.Project11.Joint
