import WittABC.Project11.JointIntegralH16
import WittABC.Project11.KernelBoundH16

/-! Height §6. Perform the change of rate inside the positive iterated
integral. A paired input slot is parametrized by 3V, an unpaired slot
by its original value. The first three paired inputs are integrated first. -/
noncomputable section
namespace WittABC.Project11.Joint
open Finset Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open MeasureTheory WittABC.Project11.Moment
open scoped ENNReal

def coeff (r : ℕ) : ℝ := if r ≤ 48 then ((r:ℝ)-2)/r else 1

def next (r : ℕ) := if r ≤ 48 then applySlot (r-2) 1 (1/3) else applySlot r 1 0

def inner (L : List ℕ) : Event := L.foldr next firstPair
def mult (L : List ℕ) := (L.map coeff).prod

theorem change_of_rate {r : ℕ} (hr : 2 < r) (d t : ℝ) :
    weight (r-2) t * exp (-2*(d+1/3*t)) =
      ((r:ℝ)-2)/r * exp (-2*d) * weight r t := by
  unfold weight
  rw [Nat.cast_sub hr.le, Nat.cast_ofNat, mul_assoc, ← exp_add,
      show -(((r:ℝ)-2)/3)*t + -2*(d+1/3*t) = -2*d + -(r/3:ℝ)*t by ring, exp_add]
  have hr' : (0:ℝ) < r := by exact_mod_cast Nat.zero_lt_of_lt hr
  field_simp

def Lower (F : Event) (g : ℝ → ℝ≥0∞) (b : ℝ) :=
  ∀ x d : ℝ, 0 ≤ d → ENNReal.ofReal (b*exp (-2*d))*g x ≤ F x d

theorem lower_next {F : Event} {g : ℝ → ℝ≥0∞} {b : ℝ} {r : ℕ}
    (hr : 2 < r) (h : Lower F g b) : Lower (next r F) (conv r g) (coeff r*b) := by
  intro x d hd
  rw [conv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold next coeff
  by_cases hu : r ≤ 48
  · rw [ite_eq_left hu, ite_eq_left hu]
    apply setLIntegral_mono' measurableSet_Ioi
    intro t ht
    change 0 < t at ht
    rw [one_mul]
    refine le_trans ?_ (mul_le_mul_right (h (x-t) (d+1/3*t) (by positivity)) _)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul' (by unfold weight; positivity),
      ← ENNReal.ofReal_mul (by unfold weight; positivity)]
    apply le_of_eq
    congr 2
    linear_combination -b * change_of_rate hr d t
  · rw [ite_eq_right hu,ite_eq_right hu, one_mul]
    apply lintegral_mono
    intro t
    simp only [one_mul,zero_mul,add_zero]
    rw [mul_left_comm]
    exact mul_le_mul_right (h (x-t) d hd) _

theorem inner_lower (L : List ℕ) (h : ∀ r ∈ L, 2 < r) :
    Lower (inner L) (L.foldr conv kernel) (mult L) := by
  induction L with
  | nil =>
    intro x d hd
    simpa only [mult,List.map_nil,List.prod_nil,one_mul,List.foldr_nil,inner] using pair_lower x hd
  | cons r l ih =>
    exact lower_next (h r List.mem_cons_self)
      (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

def innerRates (s : ℕ) := rates s ++ [12,10,8]

theorem inner_const {s : ℕ} (hs : 47 ≤ s) :
    mult (innerRates s) = mult (frontRates ++ [12,10,8]) := by
  have hx : mult ((List.range' 47 (s-47)).map (3*·)) = 1 := by
    unfold mult
    apply List.prod_eq_one
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have hi' := List.mem_range'.mp hi
    exact ite_eq_right (by omega)
  simp only [innerRates,rates,mult,List.map_append,List.prod_append] at hx ⊢
  rw [hx,mul_one]

theorem inner_bound {s : ℕ} (hs : 10^10 ≤ s) {d : ℝ} (hd : 0 ≤ d) :
    ENNReal.ofReal (mult (frontRates ++ [12,10,8]) * exp (-2*d) * 0.051673) ≤
      inner (innerRates s) (shift + log s) d := by
  have hs' : 47 ≤ s := by omega
  have h : ∀ r ∈ innerRates s, 2 < r := by
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact lt_trans (by decide) (admissible hs' r h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
  rw [← inner_const hs', ENNReal.ofReal_mul' (by norm_num)]
  refine le_trans ?_ (inner_lower _ h _ _ hd)
  rw [innerRates,List.foldr_append]
  exact mul_le_mul_right (kernel_lower hs) _

#print axioms inner_bound
end WittABC.Project11.Joint
