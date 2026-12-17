import WittABC.Transport.Rows
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Factorization.Basic

/-!
# An independent implication from the logarithmic radical estimate

The second projection of the conjunction proved in project 11 of the
Alpöge, Anonymous and Claude release gives the exact premise below.
The readable source at commit 91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14
defines it in P.AbcPolynomialMethod.TowerConstants.AbcInequality and
proves the conjunction in P.AbcPolynomialMethod.AbcOverRationals.RationalAbcTheorem.

The proof compares the third argument directly for all six Transport
rows. It gives their arithmetic conclusion independently of the local
packet construction. This module alone does not provide the premise.
-/
noncomputable section
namespace WittABC.Transport
open Real

set_option maxHeartbeats 900000

/-- Identical after unfolding to AbcStatement.LogarithmicRadicalBound.
The project's radical is the same product of distinct primes. -/
def LogRadical : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
    78 < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) →
    Real.log c - Real.log (radical (a*b*c)) ≤
      12 * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - 78)

theorem third_inverse {u x : ℝ} (h : tower 3 u ≤ x) :
    u ≤ logb 2 (logb 2 (logb 2 x)) := by
  have ht : (1 : ℝ) < 2 := by norm_num
  have hp : (0 : ℝ) < 2 := by norm_num
  have hn : (2 : ℝ) ≠ 1 := by norm_num
  have step (v y : ℝ) (hv : (2:ℝ)^v ≤ y) : v ≤ logb 2 y := by
    have hl := logb_le_logb_of_le ht (rpow_pos_of_pos hp v) hv
    rwa [logb_rpow hp hn] at hl
  exact step _ _ (step _ _ (step _ _ h))

theorem third_large {u : ℝ} (hu : 78 < u) : (4 : ℝ) ≤ tower 3 u := by
  have h : tower 3 0 = 4 := by norm_num [tower, Real.rpow_two]
  rw [← h]
  exact (tower_strictMono 3).monotone (by linarith)

/-- A lower bound on the third argument gives a denominator-free estimate. -/
theorem logRadical_at (bound : LogRadical) (t : Triple) {u : ℝ}
    (hu : 78 < u) (hc : tower 3 u ≤ (t.c:ℝ)) :
    (t.H - t.W) * (u-78) ≤ 12*t.H := by
  have hc4 : (4:ℝ) ≤ t.c := (third_large hu).trans hc
  have hh : 0 < t.H := log_pos (by linarith)
  have hl := third_inverse hc
  have h := bound t.a t.b t.c t.a_pos t.b_pos t.coprime t.sum
    (by exact_mod_cast hc4) (hu.trans_le hl)
  exact (le_div_iff₀ (sub_pos.mpr hu)).mp
    (h.trans (div_le_div_of_nonneg_left (by change 0 ≤ 12*t.H; positivity)
      (sub_pos.mpr hu) (sub_le_sub_right hl 78)))

/-- The coefficient is uniform in the deficit. -/
theorem third_bound (bound : LogRadical) (t : Triple) {δ : ℝ}
    (hδ : 0 < δ) (h : t.deficit δ) :
    (t.c:ℝ) ≤ tower 3 (78 + 12/δ) := by
  by_contra! hf
  let u := logb 2 (logb 2 (logb 2 t.c))
  have hu : 78 + 12/δ < u := by
    have ht : (1:ℝ) < 2 := by norm_num
    have step (v y : ℝ) (hv : (2:ℝ)^v < y) : v < logb 2 y := by
      have hl := logb_lt_logb ht (rpow_pos_of_pos (by norm_num) v) hv
      rwa [logb_rpow (by norm_num) (by norm_num)] at hl
    exact step _ _ (step _ _ (step _ _ hf))
  have hu' : 78 < 78 + 12/δ := lt_add_of_pos_right _ (by positivity)
  have hc4 := (third_large hu').trans_lt hf
  have hh : 0 < t.H := log_pos (by linarith)
  have hc : tower 3 u = (t.c:ℝ) := by
    have ht : (1:ℝ) < 2 := by norm_num
    have hx : 1 < logb 2 t.c := by
      rw [lt_logb_iff_rpow_lt ht t.c_pos, Real.rpow_one]
      linarith
    unfold u
    simp only [tower]
    rw [rpow_logb (by norm_num) (by norm_num) (logb_pos ht hx),
      rpow_logb (by norm_num) (by norm_num) (by linarith : (0:ℝ) < logb 2 t.c),
      rpow_logb (by norm_num) (by norm_num) t.c_pos]
  have h₁ := logRadical_at bound t (hu'.trans hu) hc.le
  have h₂ : δ*t.H ≤ t.H-t.W := by unfold Triple.deficit at h; linarith
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sub_pos.mpr (hu'.trans hu)).le
  have h₄ : 12 < (u-78)*δ := (div_lt_iff₀ hδ).mp (by linarith)
  linarith only [h₁,h₃,mul_lt_mul_of_pos_right h₄ hh]

theorem row_above_third {δ : ℝ} (hδ : 0 < δ) (i : Design) :
    78 + 12/δ < value δ i := by
  let s := lengthFor δ i
  obtain ⟨hs,hx⟩ := length_lower δ i
  obtain ⟨hb,hb',hr,_⟩ := ranges i
  have hs' : (10:ℝ)^5 ≤ s := by exact_mod_cast hs
  have hl : 1 ≤ log s := (le_log_iff_exp_le (by linarith)).mpr
    (by linarith [exp_one_lt_d9])
  have he : 12/δ ≤ 6 * (2 * ratio i / δ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hδ.le
  have hu : 78 + 12/δ < 100 * log s := by
    change 2 * ratio i / δ + 1.53 - beta i ≤ log s at hx
    linarith
  have hcoef : 100 ≤ coefficient s := by unfold coefficient; split <;> norm_num
  have hv : 100 ≤ coefficient s * (s:ℝ)^10 * (log s + beta i)^2 := by
    have h₁ : (1:ℝ) ≤ (s:ℝ)^10 := one_le_pow₀ (by linarith)
    have h₂ : (1:ℝ) ≤ (log s + beta i)^2 := one_le_pow₀ (by linarith)
    simpa only [mul_one] using
      mul_le_mul (mul_le_mul hcoef h₁ (by norm_num) (by linarith)) h₂
        (by norm_num) (by have : 0 < coefficient s := by linarith
                          positivity)
  exact hu.trans_le (mul_le_mul_of_nonneg_right hv (by linarith))

theorem theoremA_of_logRadical (bound : LogRadical) : TheoremA := by
  intro t δ hδ _ ht S
  obtain ⟨i,_,hi⟩ := (lowest_spec S (value δ)).1
  unfold U
  rw [hi]
  exact lt_of_le_of_lt (third_bound bound t hδ ht)
    (tower_strictMono 3 (row_above_third hδ i))

theorem pairTransfer_of_logRadical (bound : LogRadical) : PairTransfer := by
  intro t δ hδ hδ' ht
  rw [← GH_value]
  exact theoremA_of_logRadical bound t δ hδ hδ' ht _

/-- A squarefree radical cannot have its 42nd power equal to the 41st
power of the largest term. -/
theorem deficit_strict_42 (t : Triple) (h : t.rad ^ 42 ≤ t.c ^ 41) :
    t.W < (1-1/42)*t.H := by
  have hc : 1 < t.c := by have := t.a_pos; have := t.b_pos; rw [← t.sum]; omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hc.ne'
  have hm : p ∈ (t.a*t.b*t.c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hd _,
      Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos t.a_pos t.b_pos) (by omega))⟩
  have h₁ : t.rad.factorization p = 1 := by
    unfold Triple.rad radical
    rw [Nat.factorization_prod_apply (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    rw [Finset.sum_eq_single_of_mem p hm, hp.factorization_self]
    intro q hq hne
    rw [(Nat.prime_of_mem_primeFactors hq).factorization]
    simp [hne.symm]
  have hne : t.rad ^ 42 ≠ t.c ^ 41 := by
    intro he
    have hf := congrArg (fun n : ℕ => n.factorization p) he
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, h₁] at hf
    omega
  have hlt : (t.rad:ℝ)^42 < (t.c:ℝ)^41 := by exact_mod_cast h.lt_of_ne hne
  have l := log_lt_log (pow_pos t.rad_pos _) hlt
  rw [log_pow,log_pow] at l
  unfold Triple.W Triple.H
  push_cast at l
  linarith

theorem abc582_of_logRadical (bound : LogRadical) (t : Triple)
    (h : t.rad ^ 42 ≤ t.c ^ 41) : (t.c:ℝ) < tower 3 582 := by
  by_contra! hf
  linarith only [logRadical_at bound t (by norm_num : (78:ℝ)<582) hf,
    deficit_strict_42 t h]

theorem abc10_of_logRadical (bound : LogRadical) (t : Triple)
    (h : t.rad ^ 42 ≤ t.c ^ 41) : (t.c:ℝ) < tower 4 10 := by
  rw [← tower_step]
  exact lt_trans (abc582_of_logRadical bound t h) (tower_strictMono 3
    (by norm_num [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast]))

theorem abc1561_of_logRadical (bound : LogRadical) (t : Triple)
    (h : t.rad ^ 42 ≤ t.c ^ 41) : (t.c:ℝ) < tower 4 1561 :=
  lt_trans (abc10_of_logRadical bound t h) (tower_strictMono 4 (by norm_num))

#print axioms third_inverse
#print axioms third_large
#print axioms logRadical_at
#print axioms third_bound
#print axioms row_above_third
#print axioms theoremA_of_logRadical
#print axioms pairTransfer_of_logRadical
#print axioms deficit_strict_42
#print axioms abc582_of_logRadical
#print axioms abc10_of_logRadical
#print axioms abc1561_of_logRadical
end WittABC.Transport
