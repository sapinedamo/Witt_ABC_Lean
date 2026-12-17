import WittABC.Project11.AdaptedPivots
import WittABC.H16.FormsBlocks

noncomputable section
namespace WittABC.Project11.Adapted
open Finset Module WittABC.H16
open scoped Classical

private theorem joint_inner {v : ℕ → ℝ} {n : ℕ}
    (hz : v 0 = 0) (hs : ∀ i, n+1 ≤ i → v i = v (n+1)) (i l : ℕ) (d : ℝ) :
    (∑ j ∈ range (n+1), if i+j < l then d*(v (j+1)-v j) else 0) = d * v (l-i) := by
  have h (j) : (if i+j < l then d*(v (j+1)-v j) else 0) =
      d * (v (min (j+1) (l-i)) - v (min j (l-i))) := by
    split
    · rw [min_eq_left (by omega),min_eq_left (by omega)]
    · rw [min_eq_right (by omega),min_eq_right (by omega),sub_self,mul_zero]
  simp_rw [h]
  rw [← mul_sum,sum_range_sub (fun j => v (min j (l-i))),zero_min,hz,sub_zero]
  rcases le_total (l-i) (n+1) with h|h
  · rw [min_eq_right h]
  · rw [min_eq_left h,hs _ h]

theorem joint_pivots {M : Type} (e : M → ℕ) (S : Finset M) {u v : ℕ → ℝ} {m n : ℕ}
    (hu : ∀ i, u i = ((S.filter (fun a => e a < i)).card : ℝ))
    (he : ∀ a ∈ S, e a ≤ m)
    (hz : v 0 = 0) (hs : ∀ i, n+1 ≤ i → v i = v (n+1)) (l : ℕ) :
    joint m n u v l = ∑ a ∈ S, v (l - e a) := by
  have hu' (i) : u i = ∑ a ∈ S, if e a < i then (1:ℝ) else 0 := by
    rw [hu,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hh (i) : (u (i+1)-u i)*v (l-i) =
      ∑ a ∈ S, if e a = i then v (l-e a) else 0 := by
    rw [hu',hu',← sum_sub_distrib,sum_mul]
    apply sum_congr rfl
    intro a _
    by_cases h : e a = i
    · simp [h]
    · have heq : e a < i+1 ↔ e a < i := by omega
      simp [heq,h]
  unfold joint
  simp_rw [joint_inner hz hs,hh]
  rw [sum_comm]
  apply sum_congr rfl
  intro a h
  rw [sum_ite_eq]
  simp [Nat.lt_succ_of_le (he a h)]

#print axioms joint_pivots
end WittABC.Project11.Adapted
