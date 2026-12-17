import WittABC.ExcessMultiplicities.Slack

/-! Clearing the finite rational denominators in Height §8.1.
The common denominator is existential. The actual numerical computation
uses the certified bounds in Deletion.lean. -/
namespace WittABC.Excess
open WittABC.Height Finset

theorem scaledNumerator {q : ℚ} (hq : 0 ≤ q) {Q : ℕ} (hd : q.den ∣ Q) :
    ((q.num.toNat * (Q / q.den) : ℕ) : ℚ) = q * Q := by
  have e : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  rw [Nat.cast_mul, e, Nat.cast_div hd (by exact_mod_cast q.den_pos.ne'),
    ← mul_div_assoc, mul_comm _ (Q : ℚ), mul_div_assoc, Rat.num_div_den, mul_comm]

theorem clearWeights (n : ℕ) (w : ℕ → ℚ) (hw : ∀ i < n, 0 ≤ w i ∧ w i ≤ 1/2) :
    ∃ (Q : ℕ) (a : ℕ → ℕ), 0 < Q ∧ (∀ i < n, 2 * a i ≤ Q) ∧
      ∀ i < n, (a i : ℚ) = w i * Q := by
  let Q := ∏ i ∈ range n, (w i).den
  let a := fun i => (w i).num.toNat * (Q / (w i).den)
  have hq : 0 < Q := prod_pos (fun i _ => (w i).den_pos)
  have eq : ∀ i < n, (a i : ℚ) = w i * Q := fun i hi =>
    scaledNumerator (hw i hi).1 (dvd_prod_of_mem (fun j => (w j).den) (mem_range.mpr hi))
  refine ⟨Q, a, hq, ?_, eq⟩
  intro i hi
  have h : (2:ℚ) * a i ≤ Q := by
    rw [eq i hi]
    linarith [mul_le_mul_of_nonneg_right (hw i hi).2 (Nat.cast_nonneg (α := ℚ) Q)]
  exact_mod_cast h

theorem blockSum (r n k : ℕ) :
    weightBlock r n k = ∑ i ∈ range (2^n), weight r (k+i) := by
  induction n generalizing k with
  | zero => simp [weightBlock]
  | succ n ih =>
    rw [weightBlock, ih, ih, pow_succ, mul_two, sum_range_add]
    simp only [Nat.add_assoc]

theorem scaledCount {n Q d : ℕ} {w : ℕ → ℚ} {a : ℕ → ℕ} (hq : 0 < Q)
    (h : (d:ℚ) ≤ ∑ i ∈ range n, w i) (eq : ∀ i < n, (a i:ℚ) = w i * Q) :
    d ≤ (∑ i ∈ range n, a i) / Q := by
  apply (Nat.le_div_iff_mul_le hq).mpr
  have hh := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℚ) Q)
  rw [sum_mul, sum_congr rfl (fun i hi => (eq i (mem_range.mp hi)).symm)] at hh
  exact_mod_cast hh

#print axioms scaledNumerator
#print axioms clearWeights
#print axioms blockSum
#print axioms scaledCount
end WittABC.Excess
