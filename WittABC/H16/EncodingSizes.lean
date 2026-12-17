import WittABC.H16.EncodingCost

/-! # Node counts, repair budgets and padding losses in Transport §9 -/
noncomputable section
namespace WittABC.H16.Encoding
open Real
set_option maxHeartbeats 1400000

def nodes (σ : ℝ) := ⌈2/σ^2⌉₊
def mult (σ q : ℝ) := ⌊σ*q⌋₊

theorem slot_sizes {σ q : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (h : 2 ≤ σ*q) {m : ℕ} (hm : m ≤ nodes σ) :
    (nodes σ : ℝ) ≤ 3/σ^2 ∧
    σ*q/2 ≤ mult σ q ∧ (mult σ q:ℝ) ≤ σ*q ∧
    (m:ℝ)*mult σ q ≤ 3*q/σ ∧ q ≤ (nodes σ:ℝ)*mult σ q*σ := by
  have hs : σ^2 ≤ 1 := by nlinarith
  have ha : 2/σ^2 ≤ (nodes σ:ℝ) := Nat.le_ceil _
  have hb : (nodes σ : ℝ) ≤ 3/σ^2 := by
    have h' : (nodes σ : ℝ) < 2/σ^2+1 := Nat.ceil_lt_add_one (by positivity)
    refine h'.le.trans ?_
    field_simp
    linarith
  have hc : σ*q/2 ≤ mult σ q := by
    have h' : σ*q < (mult σ q:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hd : (mult σ q:ℝ) ≤ σ*q := Nat.floor_le (by linarith)
  refine ⟨hb,hc,hd,?_,?_⟩
  · refine (mul_le_mul ((Nat.cast_le.mpr hm).trans hb) hd (by positivity) (by positivity)).trans_eq ?_
    field_simp
  · have he := mul_le_mul ha hc (by linarith) (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he hσ.le)
    field_simp
    exact le_rfl

theorem repair_loss {s X η : ℝ} (hs : 1 ≤ s) (hx : s ≤ X) (hX : 10 ≤ X)
    (hη : 1/s^4 ≤ η) :
    10*s^3*(1/X^80)/η ≤ 1/X^70 := by
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hη).trans ?_
  have h₁ : 10*s^7 ≤ X^10 := by
    calc
      _ ≤ X*X^7 := by gcongr
      _ = X^8 := by ring
      _ ≤ X^10 := pow_le_pow_right₀ (by linarith) (by decide)
  calc
    _ = (10*s^7)/X^80 := by field_simp
    _ ≤ X^10/X^80 := div_le_div_of_nonneg_right h₁ (by positivity)
    _ = _ := by field_simp

theorem path_budget {X q N : ℝ} (hX : 10 ≤ X) (hq : 0 ≤ q) (hn : N ≤ X) :
    (5*N+2)*(1/X^70) ≤ 1/X^50 ∧ N*(q*X^150) ≤ q*X^200 ∧ 2*(1/X^50) ≤ 1/X^40 := by
  have h₁ : 1 ≤ X := by linarith
  have h₂ : 5*N+2 ≤ X^20 := by
    refine le_trans ?_ (pow_le_pow_right₀ h₁ (show 2 ≤ 20 by decide))
    nlinarith
  have h₃ : 2 ≤ X^10 := by
    have h := pow_le_pow_right₀ h₁ (show 1 ≤ 10 by decide)
    rw [pow_one] at h
    linarith
  refine ⟨?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (by field_simp)
  · calc
      _ ≤ X*(q*X^150) := by gcongr
      _ = q*X^151 := by ring
      _ ≤ q*X^200 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide)) hq
  · exact (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans_eq (by field_simp)

theorem replacement_cost {X q M l : ℝ} (hX : 100 ≤ X) (hq : 0 ≤ q) (hM : 0 ≤ M)
    (hM' : M ≤ 3*q*X^510) (hl : l ≤ 2*X^2) :
    2*(q*X^200)+10*M*l ≤ q*X^600 := by
  have h₁ : 1 ≤ X := by linarith
  calc
    _ ≤ 2*(q*X^512)+10*(3*q*X^510)*(2*X^2) := by
      refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h₁ (by decide)) hq) (by norm_num)) ?_
      exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM' (by norm_num)) (by positivity))
    _ = 62*(q*X^512) := by ring
    _ ≤ X*(q*X^512) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = q*X^513 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide)) hq

#print axioms slot_sizes
#print axioms repair_loss
#print axioms path_budget
#print axioms replacement_cost
end WittABC.H16.Encoding
