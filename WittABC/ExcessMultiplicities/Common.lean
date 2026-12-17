import WittABC.ExcessMultiplicities.Scaling
import WittABC.ExcessMultiplicities.Marking

/-! From the exact rational deletion sum to a common choice of marks. -/
namespace WittABC.Excess
open WittABC.Height Finset

theorem weightZero {r : ℕ} (hr : 2 ≤ r) : weight r 0 = 0 := by
  have h : r - 1 < r := by omega
  simp [weight, show 0 < r by omega, Nat.div_eq_of_lt h]

theorem blockTotal {r n : ℕ} (hr : 2 ≤ r) (h : r ≤ 2^n + 1) :
    weightBlock r n 2 = ∑ i ∈ range (r+1), weight r i := by
  have hp : (∑ i ∈ range 2, weight r i) = 0 := by
    rw [sum_range_succ, sum_range_one, weightZero hr, (endpointWeights r).1, add_zero]
  have he : (∑ i ∈ range (r+1), weight r i) = ∑ i ∈ range (2+2^n), weight r i := by
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    have hi' : ¬ i < r := by rw [mem_range] at hi; omega
    simp [weight, hi']
  rw [he, sum_range_add, hp, zero_add, blockSum]

/-- One offset controls the sum of the losses of all three integers. -/
theorem commonMarks {r d : ℕ} (hr : 2 ≤ r)
    (hd : (d:ℚ) ≤ ∑ i ∈ range (r+1), weight r i) (loss : ℕ → ℝ) :
    ∃ m : ℕ → ℕ, (∀ i < r+1, m i ≤ 1) ∧
      (∀ i, i+1 < r+1 → m i + m (i+1) ≤ 1) ∧ m 0 = 0 ∧ m 1 = 0 ∧
      d ≤ ∑ i ∈ range (r+1), m i ∧
      (∑ i ∈ Icc 1 r, (m i : ℝ) * loss i) ≤
        ∑ i ∈ Icc 1 r, (weight r i : ℝ) * loss i := by
  obtain ⟨Q, a, hq, ha, eq⟩ := clearWeights (r+1) (weight r) (fun i _ => weightBounds r i)
  obtain ⟨m, hb, hn, hz, hc, hl⟩ := marking hq a ha loss
  have z (i : ℕ) (hi : i < r+1) (hw : weight r i = 0) : m i = 0 := by
    apply hz i hi
    have he := eq i hi
    rw [hw, zero_mul] at he
    exact_mod_cast he
  have h0 := z 0 (by omega) (weightZero hr)
  refine ⟨m, hb, hn, h0, z 1 (by omega) (endpointWeights r).1,
    (scaledCount hq hd eq).trans hc, ?_⟩
  have hQ : (0:ℝ) < Q := by exact_mod_cast hq
  have step (f : ℕ → ℝ) (hf : f 0 = 0) :
      (∑ i ∈ Icc 1 r, f i) = ∑ i ∈ range (r+1), f i := by
    apply sum_subset
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
    · intro i hi hi'
      rw [mem_range] at hi
      rw [mem_Icc] at hi'
      rw [show i = 0 by omega, hf]
  rw [step _ (by simp [h0]), step _ (by simp [weightZero hr])]
  apply le_of_mul_le_mul_left _ hQ
  refine hl.trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he := congrArg (fun q : ℚ => (q:ℝ)) (eq i (mem_range.mp hi))
  push_cast at he
  rw [he]
  ring

#print axioms weightZero
#print axioms blockTotal
#print axioms commonMarks
end WittABC.Excess
