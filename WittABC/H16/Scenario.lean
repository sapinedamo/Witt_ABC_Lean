import WittABC.H16.Selected
import WittABC.H16.EncodingArray

/-! Entry tests for the actual old slots and the next slot, including the
case in which a change of label also changes the interpolation matrices. -/
noncomputable section
namespace WittABC.H16
open Real NumberField StackPrice OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC.Rational.Probes
open OAI.NumberTheory.ABC.Transport
open WittABC.Transport (primePool)
open scoped Classical
local notation "up" => algebraMap (𝓞 ℚ) ℚ
set_option maxHeartbeats 2400000

variable (t : Upstream.Ordered) {D α δ : Type} {N : ℕ}
variable {z : Labels t} {f : Place ℚ → ℝ}

def oldCost : ℝ := 4 * order t.H * heightRoot t^995
def charge : ℝ := (1/(len:ℝ))*(order t.H*t.H)/4

theorem old_le (hh : limit ≤ t.H) : oldCost t ≤ 4*(order t.H*t.H) := by
  have h1 : 1 ≤ heightRoot t := by linarith [(root_size t hh).2]
  have ht := t.H_pos
  have he : heightRoot t ^ 1000 = t.H := by
    unfold heightRoot
    rw [← Real.rpow_natCast,← Real.rpow_mul ht.le]
    norm_num
  unfold oldCost
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h1 (by decide : 995 ≤ 1000)).trans_eq he)
    (by positivity)

theorem next_charge : charge t + 3*(order t.H*t.H) ≤ 4*(order t.H*t.H) := by
  have hs : (1:ℝ) ≤ len := by exact_mod_cast (show 1 ≤ len by have := len_ge; omega)
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hs
  have ht := t.H_pos
  have hp : 0 ≤ order t.H*t.H := by positivity
  unfold charge
  linarith [mul_le_mul_of_nonneg_right hi hp]

theorem separated_bound (w : ProbeWitness t z f) (l : Scenario t.H)
    (v : Place ℚ) (i : Fin 3) (r : Rows t (order t.H)) (c : Cols t (order t.H))
    {d : ℝ} (h : ∀ j, v.abv (up (tested t z l j r c)) ≤ exp (Gauge.arch v d)) :
    v.abv (up ((tested t z l 0 - tested t z l i) r c)) ≤ exp (Gauge.arch v d) := by
  by_cases hi : i = 0
  · simp [hi]
    exact (exp_pos _).le
  rw [Matrix.sub_apply]
  rcases w.rowSupport l i hi r with hr|hr
  · rw [hr c,zero_sub,map_neg,map_neg_eq_map]
    exact h i
  · rw [hr c,sub_zero]
    exact h 0

variable (m : D → α) (o : D → δ)
    (A : Scenario t.H → Fin N → Fin count → Matrix D D ℤ)

def prefixArray (z : Labels t) (a : List (primePool t.H)) (j : ℕ) :=
  integral m o (listA t A a) (differences (tested t z) (fillLabels N none some a) j)

theorem prefix_entries (w : ProbeWitness t z f) (hh : limit ≤ t.H)
    (a : List (primePool t.H)) (j : ℕ)
    (hout : ∀ p i (v : Place ℚ) (y x : Fin count → D),
      v.abv (∏ b, (A (some p) i b (y b) (x b) : ℚ)) ≤
        exp (Gauge.arch v (order t.H*heightRoot t^995)))
    (hin : ∀ i (v : Place ℚ) (y x : Fin count → D),
      v.abv (∏ b, (A none i b (y b) (x b) : ℚ)) ≤ exp (Gauge.arch v (charge t)))
    (v : Place ℚ) (u : Format count N α D δ (Rows t (order t.H)) (Cols t (order t.H))) :
    v.abv ((up ∘ prefixArray t m o A z a j) u) ≤
      exp (Gauge.arch v (if j ≤ a.length then oldCost t else 4*(order t.H*t.H))) := by
  rw [prefixArray,integralMap]
  rcases u with ⟨⟨b,x,⟨i,l,y,c⟩,e⟩,r⟩
  simp only [StackPrice.array,Matrix.map_apply,Int.coe_castRingHom]
  split
  · by_cases hi : i.val < j
    · simp only [differences,ite_eq_left hi,listA,map_mul]
      by_cases hp : i.val < a.length
      · simp only [fillLabels,dite_eq_left hp]
        refine (mul_le_mul (hout a[i.val] i v y x)
          (separated_bound t w _ v l r c (fun q => w.other _ v q r c))
          (AbsoluteValue.nonneg _ _) (exp_pos _).le).trans ?_
        rw [← exp_add,← Gauge.arch_add]
        apply exp_le_exp.mpr
        apply Gauge.arch_mono
        have he : order t.H*heightRoot t^995 + 3*order t.H*heightRoot t^995 = oldCost t := by
          unfold oldCost
          ring
        rw [he]
        split
        · exact le_rfl
        · exact old_le t hh
      · simp only [fillLabels,dite_eq_right hp,ite_eq_right (show ¬ j ≤ a.length by omega)]
        refine (mul_le_mul (hin i v y x)
          (separated_bound t w _ v l r c (fun q => w.target v q r c))
          (AbsoluteValue.nonneg _ _) (exp_pos _).le).trans ?_
        rw [← exp_add,← Gauge.arch_add]
        exact exp_le_exp.mpr (Gauge.arch_mono v (next_charge t))
    · simp [differences,hi]
      exact (exp_pos _).le
  · simp
    exact (exp_pos _).le

end WittABC.H16
