import WittABC.H16.FormsFiniteProfile

/-! Normalized finite distribution bound for the cost of all H16 power rows. -/
noncomputable section
namespace WittABC.H16
open Finset Real
open scoped Classical
set_option maxHeartbeats 1200000
variable {p s N k : ℕ} [Fact p.Prime] [NeZero s] {b : ℝ}

theorem slot_mass (hb : 0 < b) (i : Fin s) (k : ℕ) :
    (∑ t : Fin (if i = 0 then 1 else s^2*k+1),
      (exp (-1/b)^(i.val*p^i.val))^t.val) ≤ partitionFactor p b i := by
  by_cases hi : i = 0
  · subst i
    simp only [Fin.val_zero, pow_zero, one_pow, Finset.sum_const, nsmul_eq_mul,
      mul_one, partitionFactor, ite_true]
    rw [Finset.card_univ, Fintype.card_fin]
    simp
  have h₀ : i.val ≠ 0 := fun e => hi (Fin.ext e)
  have hp := (Fact.out (p := p.Prime)).pos
  have hi' := Nat.pos_of_ne_zero h₀
  have he : exp (-1/b)^(i.val*p^i.val) = exp (-((i.val:ℝ)*(p:ℝ)^i.val)/b) := by
    rw [← exp_nat_mul]
    push_cast
    congr 1
    ring
  have hf : 0 < 1 - exp (-((i.val:ℝ)*(p:ℝ)^i.val)/b) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hb))
  unfold partitionFactor
  rw [ite_eq_right h₀, ← one_div, ← he]
  rw [← he] at hf
  rw [Fin.sum_univ_eq_sum_range (fun t => (exp (-1/b)^(i.val*p^i.val))^t),
    le_div_iff₀ hf, geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

theorem total_mass (p s k : ℕ) [Fact p.Prime] [NeZero s] (hb : 0 < b) :
    (∑ u : Profile s k, exp (-1/b)^(profileEnergy p u)) ≤ partition p s b := by
  have h := prod_le_prod₀ (s := univ)
    (fun i _ => by positivity) (fun i _ => slot_mass (p := p) hb (i : Fin s) k)
  rw [Fintype.prod_sum] at h
  apply le_trans _ h
  apply le_of_eq
  apply sum_congr rfl
  intro u _
  unfold profileEnergy
  rw [← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  rw [← pow_mul, mul_comm]

def distribution (p s k : ℕ) [NeZero s] (b x : ℝ) : ℝ :=
  (∑ u : Profile s k, if heightWeight p u ≤ x then
    exp (-1/b)^(profileEnergy p u) else 0) / partition p s b

theorem complement_cost (p s k : ℕ) [Fact p.Prime] [NeZero s] (hb : 0 < b) (x : ℝ) :
    (∑ u : Profile s k, if x < heightWeight p u then
      exp (-1/b)^(profileEnergy p u) else 0) / partition p s b ≤
        1 - distribution p s k b x := by
  unfold distribution
  rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ (partition_pos hb), one_mul, ← sum_add_distrib]
  apply le_trans _ (total_mass p s k hb)
  apply sum_le_sum
  intro u _
  by_cases h : x < heightWeight p u
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h]

theorem normalized_cost {j : Fin 3} (hs : 10^5 ≤ s)
    (hk : dir s N 0 j ≤ k) (hk' : k ≤ N) (hb : 0 < bed s N)
    (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    (rawBlock p s N K none k - rawBlock p s N K (some j) k) / partition p s (bed s N) ≤
      ∑ n : ↥(Ico 2 (s^2)), (1 - distribution p s k (bed s N)
        (((n.val*k:ℕ):ℝ) - test s N 0 j n.val)) := by
  apply le_trans (div_le_div_of_nonneg_right (row_tail hs hk hk' hb p K) (partition_pos hb).le)
  unfold tailSum
  rw [div_eq_mul_inv,sum_mul]
  refine sum_le_sum fun n _ => ?_
  rw [← div_eq_mul_inv]
  exact complement_cost p s k hb _

omit [NeZero s] in
theorem test_nonnegative (hs : 10^5 ≤ s) {n : ℕ} (hn : 2 ≤ n) (i j : Fin 3) :
    0 ≤ test s N i j n := by
  have hl : 2.754 ≤ scale s := by
    unfold scale
    exact le_add_of_nonneg_left (log_nonneg (by exact_mod_cast (show 1 ≤ s by omega)))
  have hp : 0 < scale s := by linarith
  have hb : 0 ≤ bed s N := by unfold bed; positivity
  have he : 2*scale s*bed s N = N := mul_div_cancel₀ _ (by positivity)
  have h₁ : 2.754*bed s N ≤ N/2 := by linarith only [mul_le_mul_of_nonneg_right hl hb, he]
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ (n:ℝ)-1)
  have h₄ := mul_le_mul_of_nonneg_right h₂ hb
  unfold test
  by_cases h : i = j <;> by_cases h' : n = 2 <;>
    simp only [h,h',ite_true,ite_false] at * <;> linarith only [h₃,h₄,hb]

/-- The finite distribution omits no natural exponent vector in the
required sublevel set. The same argument applies at the ambient cutoff k. -/
theorem profile_covers (p : ℕ) [Fact p.Prime] {x : ℝ} (hx : x ≤ (s:ℝ)^2*k)
    (u : Fin s → ℕ) (hz : u 0 = 0) (hu : ∑ i, (u i:ℝ)*(p:ℝ)^i.val ≤ x) :
    ∃ v : Profile s k, ∀ i, (v i).val = u i := by
  have h (i : Fin s) : u i ≤ s^2*k := by
    have hw : (1:ℝ) ≤ (p:ℝ)^i.val := by
      exact_mod_cast Nat.one_le_pow _ _ (Fact.out (p := p.Prime)).pos
    have hh : (u i:ℝ) ≤ (s:ℝ)^2*k := calc
      _ ≤ (u i:ℝ)*(p:ℝ)^i.val := le_mul_of_one_le_right (by positivity) hw
      _ ≤ ∑ j, (u j:ℝ)*(p:ℝ)^j.val :=
          single_le_sum (f := fun j : Fin s => (u j:ℝ)*(p:ℝ)^j.val)
            (fun j _ => by positivity) (mem_univ i)
      _ ≤ _ := hu.trans hx
    exact_mod_cast hh
  exact ⟨fun i => ⟨u i, by
    split
    · rename_i hi; rw [hi,hz]; exact Nat.zero_lt_one
    · exact Nat.lt_succ_of_le (h i)⟩, fun _ => rfl⟩

omit [NeZero s] in
theorem output_cap (hs : 10^5 ≤ s) (n : ↥(Ico 2 (s^2))) (j : Fin 3) :
    ((n.val*k:ℕ):ℝ) - test s N 0 j n.val ≤ (s:ℝ)^2*k := by
  apply le_trans (sub_le_self _ (test_nonnegative hs (mem_Ico.mp n.property).1 0 j))
  exact_mod_cast Nat.mul_le_mul_right k (mem_Ico.mp n.property).2.le

#print axioms test_nonnegative
#print axioms profile_covers
#print axioms output_cap

#print axioms slot_mass
#print axioms total_mass
#print axioms complement_cost
#print axioms normalized_cost
end WittABC.H16
