import WittABC.Project11.SignedH16
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Normed

/-! Height §§5–6. A quintic majorant for the shifted finite power rows. -/
noncomputable section
namespace WittABC.Project11.Distribution
open Finset Real WittABC.H16 WittABC.Project11.Signed
set_option maxHeartbeats 1500000

theorem quintic_bound {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    1 - exp (-x) ≤ quintic x := by
  have h := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg hx]; exact h1)
    (by decide : 0 < 7)
  rw [abs_neg, abs_of_nonneg hx] at h
  have hl := (abs_le.mp h).1
  norm_num [sum_range_succ, Nat.factorial] at hl
  unfold quintic
  linarith only [hl, pow_le_pow_of_le_one hx h1 (show 6 ≤ 7 by decide), pow_nonneg hx 6]

private theorem series {χ q : ℝ} (hq : 0 < q) (hu : q < 1) :
    HasSum (fun i : ℕ => quintic (χ*q^(2+i)))
      (∑ n ∈ Icc 1 5, (-1:ℝ)^(n+1)*χ^n*q^(2*n)/((Nat.factorial n:ℝ)*(1-q^n))) := by
  let c (n : ℕ) := (-1:ℝ)^(n+1)*χ^n*q^(2*n)/(Nat.factorial n:ℝ)
  have hs : HasSum (fun i : ℕ => ∑ n ∈ Icc 1 5, c n * (q^n)^i)
      (∑ n ∈ Icc 1 5, c n * (1-q^n)⁻¹) := by
    apply hasSum_sum
    intro n hn
    have hn' : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
    exact (hasSum_geometric_of_lt_one (pow_nonneg hq.le _) (pow_lt_one₀ hq.le hu hn')).mul_left _
  have he (i : ℕ) : (∑ n ∈ Icc 1 5, c n * (q^n)^i) = quintic (χ*q^(2+i)) := by
    rw [show Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) by decide]
    have hei (n : ℕ) : (q^n)^i = (q^i)^n := by rw [← pow_mul, mul_comm n i, pow_mul]
    simp_rw [hei]
    norm_num [c, quintic, Nat.factorial, pow_add]
    ring
  simp_rw [he] at hs
  simpa only [c, div_mul_eq_mul_div, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm,
    mul_comm] using hs

theorem shifted_sum_bound {s N k : ℕ} {j : Fin 3}
    (hs : 10^5 ≤ s) (hb : 0 < bed s N) (hk : dir s N 0 j ≤ k) :
    (∑ n ∈ Ico 2 (s^2), quintic (argument s N k 0 j n)) ≤ loss j (centre s N k) := by
  let χ := exp (-2.754 + rowT 0 j)
  let q := exp (-rowD 0 j - centre s N k)
  have hχ : χ ≤ 1 := by
    unfold χ
    rw [exp_le_one_iff]
    unfold rowT
    split <;> norm_num
  have hq : 0 < q := exp_pos _
  have hq' : q < 1 := by
    unfold q centre
    rw [exp_lt_one_iff, sub_neg, lt_div_iff₀ hb]
    unfold dir at hk
    by_cases h : 0 = j <;> simp [rowD,h] at hk ⊢ <;> linarith
  have h2 : 2 ∈ Ico 2 (s^2) := mem_Ico.mpr ⟨le_rfl,
    lt_of_lt_of_le (by decide : 2 < (10^5:ℕ)^2) (Nat.pow_le_pow_left hs _)⟩
  rw [square_shift hb _ h2]
  unfold loss
  dsimp only
  apply sub_le_sub_right
  apply add_le_add_left
  rw [sum_Ico_eq_sum_range]
  have hj := series (χ := χ) hq hq'
  refine (hj.summable.sum_le_tsum _ (fun i _ => ?_)).trans hj.tsum_eq.le
  have hp : 0 ≤ χ*q^(2+i) := by unfold χ; positivity
  exact (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hp))).trans
    (quintic_bound hp ((mul_le_of_le_one_left (pow_nonneg hq.le _) hχ).trans (pow_le_one₀ hq.le hq'.le)))

#print axioms quintic_bound
#print axioms shifted_sum_bound
end WittABC.Project11.Distribution
