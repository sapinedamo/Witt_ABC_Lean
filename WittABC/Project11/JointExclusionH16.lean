import WittABC.Project11.JointTiltH16

/-! Height §6. Isolate W₃ and integrate the exclusion directly with its
sign. Each outer factor now needs two elementary exponential integrals. -/
noncomputable section
namespace WittABC.Project11.Joint
open Finset Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open MeasureTheory WittABC.Project11.Moment
open scoped ENNReal

theorem W_eq (i : ℕ) (F : Event) (x d : ℝ) : W i F x d = conv (6*i) (F x) d := by
  simp only [W,applySlot,conv,zero_mul,neg_zero,add_zero,neg_one_mul,sub_eq_add_neg]

theorem W_three {F : Event} {x b : ℝ} (hb : 0 ≤ b)
    (h : ∀ d : ℝ, 0 ≤ d → ENNReal.ofReal (b * atom 6 d) ≤ F x d) (d : ℝ) :
    ENNReal.ofReal (b*(18/12)*(atom 6 d - atom 18 d)) ≤ W 3 F x d := by
  rw [W_eq]
  by_cases hd : 0 ≤ d
  · have he := (Average.cut (show 6 < 18 by decide) hd).scale b
    rw [show b*(18/12)*(atom 6 d - atom 18 d) =
        b*((↑(18:ℕ):ℝ)/(↑(18:ℕ)-↑(6:ℕ):ℝ)*(atom 6 d - atom 18 d)) by push_cast; ring]
    exact he.lower measurableSet_Ioc (fun _ ht => ht.1) (fun _ ht => h _ (sub_nonneg.mpr ht.2))
  · have hu : atom 6 d ≤ atom 18 d := by
      apply pow_le_pow_right₀ _ (by decide)
      exact one_le_exp_iff.mpr (by linarith)
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr hu))]
    exact zero_le

def transform (i j : ℕ) : ℝ := ((6*i:ℕ):ℝ)/(((6*i:ℕ):ℝ)-j)

theorem W_later {F : Event} {x b c : ℝ} {i : ℕ} (hi : 3 < i)
    (h : ∀ d, ENNReal.ofReal (b * atom 6 d - c * atom 18 d) ≤ F x d) (d : ℝ) :
    ENNReal.ofReal (b*transform i 6*atom 6 d - c*transform i 18*atom 18 d) ≤ W i F x d := by
  rw [W_eq, mul_assoc b, mul_assoc c]
  have he := ((Average.full (show 6 < 6*i by omega) d).scale b).sub
    ((Average.full (show 18 < 6*i by omega) d).scale c)
  exact he.lower measurableSet_Ioi (fun _ h => h) (fun _ _ => h _)

def later : List ℕ := [4,5,7,9,11,12,13,15,16,17,19,20,21,23]
def factorW (L : List ℕ) (j : ℕ) := (L.map (fun i => transform i j)).prod

theorem W_repeat (F : Event) {x b : ℝ} (L : List ℕ) (hl : ∀ i ∈ L, 3 < i) (hb : 0 ≤ b)
    (h : ∀ d : ℝ, 0 ≤ d → ENNReal.ofReal (b * atom 6 d) ≤ F x d) (d : ℝ) :
    ENNReal.ofReal (b*(18/12)*factorW L 6*atom 6 d -
      b*(18/12)*factorW L 18*atom 18 d) ≤ L.foldr W (W 3 F) x d := by
  induction L generalizing d with
  | nil =>
    simp only [factorW,List.map_nil,List.prod_nil,mul_one,List.foldr_nil,← mul_sub]
    exact W_three hb h d
  | cons i l ih =>
    have ht := W_later (hl _ List.mem_cons_self) (ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))) d
    simp only [factorW,List.map_cons,List.prod_cons,List.foldr_cons] at ht ⊢
    convert ht using 2
    ring

def value (s : ℕ) := later.foldr W (W 3 (inner (innerRates s))) (shift + log s)
def tilt : ℝ := 15548897 / 11534336
def exclusion : ℝ := 11495 / 221
def initial : ℝ := mult (frontRates ++ [12,10,8])

theorem constants :
    0 < initial ∧ initial*(18/12)*factorW later 6 = tilt ∧
      initial*(18/12)*factorW later 18 = tilt * exclusion := by
  norm_num [initial,mult,frontRates,coeff,later,factorW,transform,tilt,exclusion]

theorem value_lower {s : ℕ} (hs : 10^10 ≤ s) (d : ℝ) :
    ENNReal.ofReal (tilt*0.051673*exp (-2*d)*(1-exclusion*exp (-4*d))) ≤ value s d := by
  have hb : 0 < initial := constants.1
  have hi (u : ℝ) (hu : 0 ≤ u) :
      ENNReal.ofReal (initial * 0.051673 * atom 6 u) ≤ inner (innerRates s) (shift + log s) u := by
    rw [atom, ← exp_nat_mul, show (↑(6:ℕ):ℝ)*(-u/3) = -2*u by push_cast; ring,
      mul_right_comm]
    exact inner_bound hs hu
  have he := W_repeat _ later (by simp [later]) (by positivity) hi d
  apply le_trans _ he
  apply le_of_eq
  congr 1
  rw [atom,atom, ← exp_nat_mul, ← exp_nat_mul,
    show (↑(6:ℕ):ℝ)*(-d/3) = -2*d by push_cast; ring,
    show (↑(18:ℕ):ℝ)*(-d/3) = -2*d + -4*d by push_cast; ring, exp_add]
  linear_combination -0.051673 * exp (-2*d) * constants.2.1 +
    0.051673 * exp (-2*d) * exp (-4*d) * constants.2.2

theorem credit {s : ℕ} (hs : 10^10 ≤ s) {v : ℝ} (hv : 0.968 < v) :
    ENNReal.ofReal (Signed.gain 0.051671914 v) ≤ value s (1.1751+v+0.00000000000001) := by
  by_cases hle : v ≤ 4.754
  · apply le_trans _ (value_lower hs _)
    apply ENNReal.ofReal_mono
    rw [Signed.gain, ite_eq_left hle]
    let z := 1.1751 + v
    have hσ : 0 ≤ 1-exclusion*exp (-4*z) := by
      have h8 := WittABC.H16.exp_lower 10 0.8 (by norm_num)
      have h : exclusion ≤ exp (4*z) := by
        apply le_trans _ (h8.trans (exp_le_exp.mpr (by unfold z; push_cast; linarith)))
        norm_num [exclusion]
      rw [neg_mul, exp_neg, ← div_eq_mul_inv]
      exact sub_nonneg.mpr ((div_le_one (exp_pos _)).mpr h)
    have hc : 0.99999*0.051671914-0.000062 ≤ 0.051673 * exp (-2*0.00000000000001) := by
      linarith only [Real.add_one_le_exp (-2*0.00000000000001)]
    rw [show -2*(1.1751+v+0.00000000000001) = -2*z + -2*0.00000000000001 by unfold z; ring, exp_add]
    change tilt*(0.99999*0.051671914-0.000062)*(exp (-2*z)*(1-exclusion*exp (-4*z))) ≤ _
    rw [← mul_assoc]
    refine mul_le_mul ?_ (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr ?_) (by norm_num [exclusion]))) hσ (by unfold tilt; positivity)
    · have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ tilt * exp (-2*z) by unfold tilt; positivity)
      linarith only [h]
    · unfold z; linarith
  · rw [Signed.gain, ite_eq_right hle, ENNReal.ofReal_zero]
    exact zero_le

#print axioms credit
end WittABC.Project11.Joint
