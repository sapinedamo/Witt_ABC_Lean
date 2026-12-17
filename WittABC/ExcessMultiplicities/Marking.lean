import WittABC.ExcessMultiplicities.Slack

/-!
Height, Lemma 8.1. Exact finite averaging over the Q possible offsets
of a grid with common denominator Q. Every mark and every count is
computed in ℕ. Only the losses can be real numbers.
-/
namespace WittABC.Excess
open Finset

/-- The accumulated numerator of lengths strictly before i. -/
def markPrefix (a : ℕ → ℕ) (i : ℕ) : ℕ := ∑ k ∈ range i, a k

/-- Count boundaries passed at offset j, in integer grid units. -/
def markLevel (Q : ℕ) (a : ℕ → ℕ) (j i : ℕ) : ℕ := (markPrefix a i + j)/Q

def mark (Q : ℕ) (a : ℕ → ℕ) (j i : ℕ) : ℕ :=
  markLevel Q a j (i+1) - markLevel Q a j i

/-- The sum of shifted quotients increases by one when m increases by one. -/
theorem sumGridQuotients {Q : ℕ} (hQ : 0 < Q) (m : ℕ) :
    (∑ j ∈ range Q, (m+j)/Q) = m := by
  induction m with
  | zero =>
    simp only [Nat.zero_add]
    exact sum_eq_zero fun j hj => Nat.div_eq_of_lt (mem_range.mp hj)
  | succ m ih =>
    have h := (sum_range_succ (fun j => (m+j)/Q) Q).symm.trans
      (sum_range_succ' (fun j => (m+j)/Q) Q)
    have shift : (∑ j ∈ range Q, (m+(j+1))/Q) =
        ∑ j ∈ range Q, (m+1+j)/Q := by
      refine sum_congr rfl fun j _ => ?_
      rw [show m+(j+1) = m+1+j by omega]
    rw [ih, Nat.add_div_right m hQ, shift] at h
    have h' : m+1 + m/Q = (∑ j ∈ range Q, (m+1+j)/Q) + m/Q := by
      exact (show m+1 + m/Q = m+(m/Q+1) by omega).trans h
    exact (Nat.add_right_cancel h').symm

theorem markStep (Q : ℕ) (a : ℕ → ℕ) (j i : ℕ) :
    mark Q a j i + markLevel Q a j i = markLevel Q a j (i+1) := by
  unfold mark markLevel
  apply Nat.sub_add_cancel
  apply Nat.div_le_div_right
  unfold markPrefix
  rw [sum_range_succ]
  omega

/-- An interval of numerator a i is hit exactly a i times over all offsets. -/
theorem markFrequency {Q : ℕ} (hQ : 0 < Q) (a : ℕ → ℕ) (i : ℕ) :
    (∑ j ∈ range Q, mark Q a j i) = a i := by
  have h : (∑ j ∈ range Q, (mark Q a j i + markLevel Q a j i)) =
      ∑ j ∈ range Q, markLevel Q a j (i+1) :=
    sum_congr rfl fun j _ => markStep Q a j i
  rw [sum_add_distrib] at h
  unfold markLevel at h
  rw [sumGridQuotients hQ, sumGridQuotients hQ] at h
  unfold markPrefix at h
  rw [sum_range_succ] at h
  omega

theorem markBinary {Q : ℕ} (hQ : 0 < Q) (a : ℕ → ℕ) (j i : ℕ)
    (hi : 2 * a i ≤ Q) : mark Q a j i ≤ 1 := by
  have h : markLevel Q a j (i+1) ≤ markLevel Q a j i + 1 := by
    unfold markLevel
    rw [← Nat.add_div_right _ hQ]
    apply Nat.div_le_div_right
    unfold markPrefix
    rw [sum_range_succ]
    omega
  unfold mark
  omega

/-- Adjacent half-length intervals together cross at most one boundary. -/
theorem markNeighbors {Q : ℕ} (hQ : 0 < Q) (a : ℕ → ℕ) (j i : ℕ)
    (hi : 2 * a i ≤ Q) (hi' : 2 * a (i+1) ≤ Q) :
    mark Q a j i + mark Q a j (i+1) ≤ 1 := by
  have h : markLevel Q a j (i+1+1) ≤ markLevel Q a j i + 1 := by
    unfold markLevel
    rw [← Nat.add_div_right _ hQ]
    apply Nat.div_le_div_right
    unfold markPrefix
    rw [sum_range_succ, sum_range_succ]
    omega
  have h₁ := markStep Q a j i
  have h₂ := markStep Q a j (i+1)
  omega

theorem markZero (Q : ℕ) (a : ℕ → ℕ) (j i : ℕ) (hz : a i = 0) :
    mark Q a j i = 0 := by
  simp [mark, markLevel, markPrefix, sum_range_succ, hz]

/-- Telescope in the index direction. This includes the empty range. -/
theorem markCount {Q j : ℕ} (hj : j < Q) (a : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, a i) / Q ≤ ∑ i ∈ range n, mark Q a j i := by
  have h : (∑ i ∈ range n, mark Q a j i) = markLevel Q a j n := by
    induction n with
    | zero => simp [markLevel, markPrefix, Nat.div_eq_of_lt hj]
    | succ k ih =>
      rw [sum_range_succ, ih, Nat.add_comm, markStep]
  rw [h]
  exact Nat.div_le_div_right (Nat.le_add_right _ _)

/-- One common shift is used for every index and every summand of its loss. -/
theorem markTotalLoss {Q : ℕ} (hQ : 0 < Q) (a : ℕ → ℕ) (n : ℕ) (loss : ℕ → ℝ) :
    (∑ j ∈ range Q, ∑ i ∈ range n, (mark Q a j i : ℝ) * loss i) =
      ∑ i ∈ range n, (a i : ℝ) * loss i := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, markFrequency hQ]

/-- Exact simultaneous marking with no adjacent pair and at least
the required number of deletions, attaining loss at most the mean. -/
theorem marking {Q n : ℕ} (hQ : 0 < Q) (a : ℕ → ℕ) (ha : ∀ i < n, 2 * a i ≤ Q)
    (loss : ℕ → ℝ) :
    ∃ m : ℕ → ℕ, (∀ i < n, m i ≤ 1) ∧ (∀ i, i+1 < n → m i + m (i+1) ≤ 1) ∧
      (∀ i < n, a i = 0 → m i = 0) ∧
      (∑ i ∈ range n, a i) / Q ≤ ∑ i ∈ range n, m i ∧
      (Q : ℝ) * (∑ i ∈ range n, (m i : ℝ) * loss i) ≤
        ∑ i ∈ range n, (a i : ℝ) * loss i := by
  let L (j : ℕ) := ∑ i ∈ range n, (mark Q a j i : ℝ) * loss i
  let M := ∑ i ∈ range n, (a i : ℝ) * loss i
  have hsum : (∑ j ∈ range Q, (Q : ℝ) * L j) ≤ ∑ _ ∈ range Q, M := by
    rw [← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul]
    exact le_of_eq (congrArg (fun x : ℝ => (Q : ℝ) * x) (markTotalLoss hQ a n loss))
  have hn : (range Q).Nonempty := ⟨0, mem_range.mpr hQ⟩
  obtain ⟨j, hj, h⟩ := Finset.exists_le_of_sum_le hn hsum
  exact ⟨mark Q a j, fun i hi => markBinary hQ a j i (ha i hi),
    fun i hi => markNeighbors hQ a j i (ha i (by omega)) (ha (i+1) hi),
    fun i _ => markZero Q a j i, markCount (mem_range.mp hj) a n, h⟩

#print axioms sumGridQuotients
#print axioms markStep
#print axioms markFrequency
#print axioms markBinary
#print axioms markNeighbors
#print axioms markZero
#print axioms markCount
#print axioms markTotalLoss
#print axioms marking
end WittABC.Excess
