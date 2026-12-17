import WittABC.ExcessMultiplicities.Factorization
import WittABC.ExplicitConstants.Deletion

/-!
Height, Lemma 8.1. We use the same rational probabilities as the
certified deletion count, including zero at the two endpoints. The
slack is proved for every positive valuation before averaging.
-/
namespace WittABC.Excess
open WittABC.Height

/-- The floor t* for each internal exponent e. -/
def tStar (r e : ℕ) : ℕ := (r-1)/(r-e)

theorem interiorData {r v : ℕ} (hv : 1 ≤ v)
    (he : 2 ≤ exponent r v) (hi : exponent r v < r) :
    let t := multiplicity r v
    let e := exponent r v
    let h := residual r v
    h < t ∧ t*(r-e) ≤ r-1 ∧ 1 ≤ t ∧ t ≤ tStar r e := by
  let t := multiplicity r v
  let e := exponent r v
  change 2 ≤ e at he
  change e < r at hi
  have ht : 1 ≤ t := Nat.succ_pos _
  have heq : e = v/t := by
    by_cases h : v/t ≤ r
    · exact Nat.min_eq_right h
    · have : e = r := Nat.min_eq_left (by omega : r ≤ v/t)
      omega
  have hhi : v < e*t+t := by
    rw [heq, Nat.mul_comm]
    have := Nat.div_add_mod v t
    have := Nat.mod_lt v ht
    omega
  have hlo : (t-1)*(r+1) < v := (ceiling r hv).1
  have hshift : (t-1)*(r+1)+(r+1) = t*(r+1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ht]
  have hmul : t*(r-e) ≤ r-1 := by
    rw [Nat.mul_sub, Nat.mul_comm t e]
    rw [Nat.mul_add t, Nat.mul_one] at hshift
    omega
  refine ⟨?_, hmul, ht, (Nat.le_div_iff_mul_le (by omega : 0 < r-e)).mpr hmul⟩
  change v-e*t < t
  omega

theorem weightBounds (r e : ℕ) : 0 ≤ weight r e ∧ weight r e ≤ 1/2 := by
  unfold weight
  split
  · exact ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩
  · norm_num

theorem endpointWeights (r : ℕ) : weight r 1 = 0 ∧ weight r r = 0 := by
  simp [weight, Nat.mod_self]

/-- Clearing the positive denominator in the probability bounds the
loss by twice the Euclidean remainder in the definition of t*. -/
theorem weightLoss {r e t : ℕ} (hi : e < r) (ht : 1 ≤ t) (hb : t ≤ tStar r e) :
    weight r e * t * ((r : ℚ)+1) ≤ 2 * (((r-1)%(r-e) : ℕ) : ℚ) := by
  have hT : 0 < tStar r e := by omega
  have hq : weight r e ≤ ((2*((r-1)%(r-e)) : ℕ) : ℚ) /
      (((r+1)*tStar r e : ℕ) : ℚ) := by
    simp only [weight, hi, ↓reduceIte]
    exact min_le_right _ _
  push_cast at hq
  calc
    _ ≤ weight r e * (tStar r e) * ((r : ℚ)+1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (weightBounds r e).1)
        (by positivity)
    _ = weight r e * (((r : ℚ)+1)*tStar r e) := by ring
    _ ≤ _ := (le_div_iff₀ (by positivity)).mp hq

/-- Per-prime lower bound for the contribution after a possible
one-step reassignment. This also covers e = 1 and e = r. -/
theorem primeSlack {r v : ℕ} (hr : 2 ≤ r) (hv : 1 ≤ v) :
    let e := exponent r v
    let t := multiplicity r v
    ((r : ℚ)-1)*((v : ℚ)-1)/((r : ℚ)+1) ≤ ((e : ℚ)-1)*t - weight r e * t := by
  let e := exponent r v
  let t := multiplicity r v
  let h := residual r v
  obtain ⟨he, her, ht, _, hdec, hbase⟩ := integer hr hv
  change 1 ≤ e at he
  change e ≤ r at her
  change v = e*t+h at hdec
  change ((r : ℚ)-1)*((v : ℚ)-1)/((r : ℚ)+1) ≤ ((e : ℚ)-1)*t - weight r e * t
  rw [div_le_iff₀ (by positivity : 0 < (r : ℚ)+1)]
  by_cases hEnd : e = 1 ∨ e = r
  · have hw : weight r e = 0 := by
      rcases hEnd with heq | heq
      · rw [heq, (endpointWeights r).1]
      · rw [heq, (endpointWeights r).2]
    rw [hw, zero_mul, sub_zero, mul_comm _ ((r : ℚ)+1)]
    change (r-1)*(v-1) ≤ (r+1)*((e-1)*t) at hbase
    have hb := Nat.cast_le (α := ℚ) |>.mpr hbase
    push_cast [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub hv, Nat.cast_sub he] at hb
    exact hb
  have hi : e < r := by omega
  obtain ⟨hh, _, _, hb⟩ := interiorData hv (by omega : 2 ≤ e) hi
  change h < t at hh
  change t ≤ tStar r e at hb
  have hmod : (r-e)*tStar r e + (r-1)%(r-e) = r-1 := Nat.div_add_mod _ _
  have hmq := congrArg (fun n : ℕ => (n : ℚ)) hmod
  push_cast [Nat.cast_sub her, Nat.cast_sub (by omega : 1 ≤ r)] at hmq
  have hvq : (v : ℚ) = (e : ℚ)*t+h := by exact_mod_cast hdec
  have hhq : (h : ℚ)+1 ≤ t := by exact_mod_cast hh
  have htq : (t : ℚ) ≤ tStar r e := by exact_mod_cast hb
  have hrq : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have heq : (e : ℚ) ≤ r := by exact_mod_cast her
  have h₁ := mul_nonneg (by linarith : 0 ≤ (r : ℚ)-1)
    (by linarith : 0 ≤ (t : ℚ)-1-h)
  have h₂ := mul_nonneg (sub_nonneg.mpr htq) (sub_nonneg.mpr heq)
  rw [hvq]
  linarith only [hmq, h₁, h₂, weightLoss hi ht hb]

/-- The same estimate over the reals after weighting by log p. -/
theorem primeLogSlack {r v : ℕ} (hr : 2 ≤ r) (hv : 1 ≤ v) (p : ℕ) :
    let e := exponent r v
    let t := multiplicity r v
    ((r : ℝ)-1)/((r : ℝ)+1) * (((v : ℝ)-1)*Real.log p) ≤
      (((e : ℝ)-1)*t - (weight r e : ℝ)*t) * Real.log p := by
  have h := (Rat.cast_le (K := ℝ)).mpr (primeSlack hr hv)
  push_cast at h
  dsimp only
  rw [← mul_assoc, div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg _)

#print axioms interiorData
#print axioms weightBounds
#print axioms endpointWeights
#print axioms weightLoss
#print axioms primeSlack
#print axioms primeLogSlack
end WittABC.Excess
