import WittABC.TensorTransfer.T2Design

/-!
# Quantitative costs of the retained words
Transport, §§11–12. The list is charged once and only on words with
individual discrepancies. The total common loss is a sum over the
actual common slots after refining each slot to a step.
-/
noncomputable section
namespace WittABC.TensorTransfer
open Finset Real
set_option maxHeartbeats 1800000

namespace Design
variable (r : Design) {n : ℕ}

def d (b : ℝ) (n : ℕ) := ⌊r.theta*n/b⌋₊
def e (b : ℝ) (n : ℕ) := ⌊(1-r.theta)*n/b⌋₊

theorem cutoff {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ((r.d b n + r.e b n : ℕ) : ℝ) ≤ (1/b) * n := by
  obtain ⟨_, ht, ht', _⟩ := r.positive
  have h1 := Nat.floor_le (show 0 ≤ r.theta*n/b by positivity)
  have hm : 0 < 1-r.theta := by linarith
  have h2 := Nat.floor_le (show 0 ≤ (1-r.theta)*n/b by positivity)
  unfold d e
  rw [Nat.cast_add]
  apply le_trans (add_le_add h1 h2)
  apply le_of_eq
  ring

def commonLoss (w : Word n) (l : Fin n → ℝ) :=
  ∑ i, if w i = 1 then l i else 0

theorem common_sum (w : Word n) (l : Fin n → ℝ) {a : ℝ}
    (hl : ∀ i, w i = 1 → a ≤ l i) :
    (occurrences w 1 : ℝ) * a ≤ commonLoss w l := by
  unfold occurrences commonLoss
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : w i = 1
  · simpa [hi] using hl i hi
  · simp [hi]

def totalLoss (b B : ℝ) (w : Word n) (l : Fin n → ℝ) :=
  commonLoss w l + (occurrences w 2 : ℝ) * (r.chi*b) * B

def listCharge (N : ℕ) (w : Word n) :=
  if occurrences w 2 = 0 then 0 else log N

theorem time_bound {s : ℝ} (hs : r.smin ≤ s) :
    0 < 0.318 / s^2 ∧ 0.318 / s^2 ≤ 1/10^10 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := r.positive
  have hmin := h.trans hs
  have hs0 : 0 < s := by linarith
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by positivity)).2 ?_⟩
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^5) hmin 2
  linarith

theorem common_rate {s b : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hc : b/s^2 ≤ r.cap) :
    (r.saving+r.volume+1) * (0.318/s^2)^2 < r.theta / b / (2*1.57*s^2) := by
  obtain ⟨_, _, _, _, hv, he, _⟩ := r.positive
  have h := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc (by positivity)) r.common_margin
  field_simp at h ⊢
  linarith only [h]

theorem individual_rate {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/10^10) :
    (r.saving+r.volume+1)*t^2 < (1-r.theta)*r.chi/2 - (1+t)*(r.mu+0.02) := by
  obtain ⟨hm, _, _, _, hv, he, _⟩ := r.positive
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le ht' 2)
      (show 0 ≤ r.saving + r.volume + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_right (add_le_add_right ht' 1)
      (show 0 ≤ r.mu + 0.02 by positivity)
  linarith only [r.individual_margin, h1, h2]

theorem wordSaving {s b B : ℝ} (hs : r.smin ≤ s)
    (hb : 0 < b) (hc : b/s^2 ≤ r.cap) (hB : 0 < B)
    (hy : 100 ≤ n*B)
    (w : Word n) (hw : w ∈ survivors n (r.d b n) (r.e b n))
    (l : Fin n → ℝ) (hl : ∀ i, w i = 1 → B/(1.57*s^2) ≤ l i) :
    let t := 0.318 / s^2
    let N := ⌈exp ((r.mu+0.01)*(n*B))⌉₊
    (r.saving+r.volume+1) * (t^2 * (n*B)) <
        r.totalLoss b B w l / 2 - (1+t)*listCharge N w := by
  obtain ⟨hm, hθ, hθ', hx, _, _, _, _, _, _, _, hsmin⟩ := r.positive
  have hs0 : 0 < s := by linarith
  have hy0 : 0 < n*B := by linarith
  have hθ0 : 0 < 1-r.theta := by linarith
  have hsum := common_sum w l hl
  dsimp only [totalLoss, listCharge]
  rcases support_cases w hw with ⟨hz, h⟩ | h
  · rw [ite_eq_left hz, hz, Nat.cast_zero]
    have h1 := (Nat.floor_lt (show 0 ≤ r.theta*n/b by positivity)).1 h
    have h2 := mul_lt_mul_of_pos_right h1 (show 0 < B/(1.57*s^2) by positivity)
    have h3 := mul_lt_mul_of_pos_right (r.common_rate hs0 hb hc) hy0
    have heq : r.theta / b / (2*1.57*s^2) * (n*B) =
        (r.theta*n/b) * (B/(1.57*s^2)) / 2 := by ring
    linarith only [hsum, h2, h3, heq]
  · rw [ite_eq_right (show occurrences w 2 ≠ 0 by omega)]
    obtain ⟨ht, ht'⟩ := r.time_bound hs
    have h1 := (Nat.floor_lt (show 0 ≤ (1-r.theta)*n/b by positivity)).1 h
    have h2 := mul_lt_mul_of_pos_right h1 (show 0 < r.chi*b*B by positivity)
    have h3 := mul_lt_mul_of_pos_right (r.individual_rate ht ht') hy0
    have h4 := mul_le_mul_of_nonneg_left (r.rate hy).2.2
      (show 0 ≤ 1 + 0.318 / s^2 by positivity)
    have h5 := le_trans (by positivity : 0 ≤ (occurrences w 1 : ℝ)*(B/(1.57*s^2))) hsum
    have heq : (1-r.theta)*n/b * (r.chi*b*B) =
        (1-r.theta)*r.chi*(n*B) := by field_simp
    linarith only [h2, h3, h4, h5, heq]

#print axioms cutoff
#print axioms common_sum
#print axioms time_bound
#print axioms common_rate
#print axioms individual_rate
#print axioms wordSaving
end Design
end WittABC.TensorTransfer
