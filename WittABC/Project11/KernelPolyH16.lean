import WittABC.Project11.KernelAverageH16

/-! Height §6. Perform just the first three convolutions. The polynomial
continuation is nonpositive to the left of the support boundary. -/
noncomputable section
namespace WittABC.Project11.Moment
open Finset Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open MeasureTheory
open scoped ENNReal

def G (x : ℝ) := 2*atom 3 x - 3*atom 4 x + atom 6 x
def G₁ (x : ℝ) := 16/5*atom 3 x - 6*atom 4 x + 4*atom 6 x - 6/5*atom 8 x
def G₂ (x : ℝ) := 32/7*atom 3 x - 10*atom 4 x + 10*atom 6 x -
    6*atom 8 x + 10/7*atom 10 x
def P (x : ℝ) := 128/21*atom 3 x - 15*atom 4 x + 20*atom 6 x -
    18*atom 8 x + 60/7*atom 10 x - 5/3*atom 12 x

def kernel (x : ℝ) : ℝ≥0∞ := if 0 ≤ x then ENNReal.ofReal (G x) else 0

theorem left_sign {x : ℝ} (h : x < 0) : P x ≤ 0 := by
  let z := exp (-x/3)
  have hz : 0 ≤ z := (exp_pos _).le
  have hn : z-1 ≥ 0 := sub_nonneg.mpr (one_le_exp_iff.mpr (by linarith))
  have he : P x = -(z^3 * (z-1)^5 * (35*z^4+175*z^3+345*z^2+325*z+128) / 21) := by
    unfold P atom z
    ring
  rw [he]
  exact neg_nonpos.mpr (by positivity)

theorem first {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (G₁ x) ≤ conv 8 kernel x := by
  have ha (i : ℕ) (h : i < 8) := Average.cut h hx
  have he := (((ha 3 (by decide)).scale 2).sub ((ha 4 (by decide)).scale 3)).add (ha 6 (by decide))
  have hv : Average 8 x (Set.Ioc 0 x) G (G₁ x) := by
    convert he using 1 <;> try rfl
    norm_num [G₁]
    <;> ring
  apply hv.lower measurableSet_Ioc (fun _ ht => ht.1)
  intro t ht
  rw [kernel, ite_eq_left (sub_nonneg.mpr ht.2)]

theorem second {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (G₂ x) ≤ conv 10 (conv 8 kernel) x := by
  have ha (i : ℕ) (h : i < 10) := Average.cut h hx
  have he := ((((ha 3 (by decide)).scale (16/5)).sub ((ha 4 (by decide)).scale 6)).add
    ((ha 6 (by decide)).scale 4)).sub ((ha 8 (by decide)).scale (6/5))
  have hv : Average 10 x (Set.Ioc 0 x) G₁ (G₂ x) := by
    convert he using 1 <;> try rfl
    norm_num [G₂]
    <;> ring
  exact hv.lower measurableSet_Ioc (fun _ ht => ht.1)
    (fun _ ht => first (sub_nonneg.mpr ht.2))

theorem third (x : ℝ) :
    ENNReal.ofReal (P x) ≤ conv 12 (conv 10 (conv 8 kernel)) x := by
  by_cases hx : 0 ≤ x
  · have ha (i : ℕ) (h : i < 12) := Average.cut h hx
    have he := (((((ha 3 (by decide)).scale (32/7)).sub ((ha 4 (by decide)).scale 10)).add
      ((ha 6 (by decide)).scale 10)).sub ((ha 8 (by decide)).scale 6)).add
      ((ha 10 (by decide)).scale (10/7))
    have hv : Average 12 x (Set.Ioc 0 x) G₂ (P x) := by
      convert he using 1 <;> try rfl
      norm_num [P]
      <;> ring
    exact hv.lower measurableSet_Ioc (fun _ ht => ht.1)
      (fun _ ht => second (sub_nonneg.mpr ht.2))
  · rw [ENNReal.ofReal_of_nonpos (left_sign (lt_of_not_ge hx))]
    exact zero_le

#print axioms third
end WittABC.Project11.Moment
