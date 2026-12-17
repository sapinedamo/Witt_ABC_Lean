import WittABC.Project11.DistributionFinite
import WittABC.Project11.RankH16

/-! The finite exponential bounds at the exact Profile box used by the H16 counts. -/
noncomputable section
namespace WittABC.Project11.Distribution
open Finset Real WittABC.H16 WittABC.Height
set_option maxHeartbeats 1500000

def step (p : ℕ) (b : ℝ) (i : ℕ) := (p:ℝ)^(i+1)/b

private def tail (m k : ℕ) : Profile (m+1) k ≃ (Fin m → Fin ((m+1)^2*k+1)) where
  toFun u i := ⟨(u i.succ).val, by
    simpa only [ite_eq_right (Fin.succ_ne_zero i)] using (u i.succ).isLt⟩
  invFun u := Fin.cases (motive := fun i : Fin (m+1) => Fin (if i = 0 then 1 else (m+1)^2*k+1))
    ⟨0, by simp⟩ (fun i => ⟨(u i).val, by
      rw [ite_eq_right (Fin.succ_ne_zero i)]
      exact (u i).isLt⟩)
  left_inv u := by
    funext i
    cases i using Fin.cases with
    | zero =>
      apply Fin.ext
      change 0 = (u 0).val
      have h := (u 0).isLt
      simp at h
      omega
    | succ i => rfl
  right_inv u := by funext i; rfl

private theorem rate_eq (p : ℕ) (b : ℝ) (i : ℕ) :
    rate (step p b) i = exp (-1/b)^((i+1)*p^(i+1)) := by
  unfold rate step
  rw [← exp_nat_mul, ← exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem partition_eq (p m : ℕ) (b : ℝ) :
    (partition p (m+1) b)⁻¹ = ∏ i : Fin m, (1-rate (step p b) i.val) := by
  unfold partition
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, ite_true, one_mul, ← prod_inv_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [Fin.val_succ, Nat.succ_ne_zero, ite_false, inv_inv, rate, step, ← exp_nat_mul]
  push_cast
  congr 2
  ring

private theorem profile_eq (p m k : ℕ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    distribution p (m+1) k b x =
      cdf m ((m+1)^2*k+1) (step p b) (x/b) := by
  unfold distribution cdf
  rw [div_eq_mul_inv, partition_eq, sum_mul, ← Equiv.sum_comp (tail m k)]
  refine sum_congr rfl fun u _ => ?_
  have h0 : (u 0).val = 0 := UniH16.base_zero u
  have he : (∑ i, (((tail m k u) i).val:ℝ)*step p b i.val) = heightWeight p u/b := by
    unfold heightWeight
    rw [Fin.sum_univ_succ, h0, Nat.cast_zero, zero_mul, zero_add, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [step, div_eq_mul_inv, ← mul_assoc]
    rfl
  simp only [he, div_le_div_iff_of_pos_right hb, ite_mul, zero_mul]
  congr 1
  unfold profileEnergy
  rw [Fin.sum_univ_succ, h0, zero_mul, zero_add, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [rate_eq, ← pow_mul, mul_comm ((u i.succ).val)]
  rfl

theorem profile_bounds {p s k : ℕ} [Fact p.Prime] [NeZero s] {b x : ℝ}
    (hb : 0 < b) (hx : x ≤ (s:ℝ)^2*k) :
    F (s-1) (x/b) ≤ distribution p s k b x ∧
    distribution p s k b x ≤ F (s-1) (x/b + ∑ i ∈ range (s-1), step p b i) := by
  cases s with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [profile_eq _ _ _ hb]
    have hp := (Fact.out (p := p.Prime)).pos
    apply sandwich
    · intro i; unfold step; positivity
    · intro i
      unfold step
      rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hb]
      apply lt_of_lt_of_le _ (le_mul_of_one_le_right (by positivity)
        (show (1:ℝ) ≤ (p:ℝ)^(i+1) by exact_mod_cast Nat.one_le_pow (i+1) _ hp))
      push_cast at *
      linarith

#print axioms profile_bounds
end WittABC.Project11.Distribution
