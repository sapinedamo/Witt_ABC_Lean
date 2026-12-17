import WittABC.Campana.SlotWeights334
import Mathlib.Algebra.Polynomial.Div

/-! Campana, Lemma 3.3 and §3.4. The two directional orders simultaneously
improve the naive support estimate. We use a single bound with variable
weights and apply it to unit weights and to the logarithmic weights. -/
noncomputable section
namespace WittABC.Campana.OneRow
open MvPolynomial Real
open ArithmeticProofFramework.ResidueGeometry

variable {m x : Fin 3 → ℕ} {p : ℕ} [Fact p.Prime]
variable {d₀ d₁ d₂ D e : ℕ} {A : Polynomial (PrimeFieldClosure p)}
set_option maxHeartbeats 800000

private theorem affine_bound {u v r : ℝ} (hu : u ≤ r) (hv : v ≤ r)
    {i j : ℕ} (hij : i+j=e) (hi : d₀ ≤ i) (hj : d₁ ≤ j) :
    i*u + j*v ≤ e*r - d₀*(r-u) - d₁*(r-v) := by
  rw [← hij, Nat.cast_add]
  have h0 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi) (sub_nonneg.mpr hu)
  have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hj) (sub_nonneg.mpr hv)
  linarith

private theorem per_form {ω : Slot m → ℝ} {u v r : ℝ}
    (hu : u ≤ r) (hv : v ≤ r) (h₀ : Wt p ω (u/p) (base m p 0))
    (h₁ : Wt p ω (v/p) (base m p 1)) (hs₀ : Wt p ω u (slotOne m p 0))
    (hs₁ : Wt p ω v (slotOne m p 1)) (hd₀ : d₀ ≤ p) (hd₁ : d₁ ≤ p) (hep : 2*p ≤ e)
    (hA : A.natDegree ≤ e-d₁) (hx : Polynomial.X^d₀ ∣ A)
    (B : Polynomial (PrimeFieldClosure p)) :
    Wt p ω ((e*r - d₀*(r-u) - d₁*(r-v))/p) (lifted m p e A B) := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hL : Wt p ω (u+v) (alternating m p) := by
    have hl := (h₁.pow p).mul hs₀
    have hr := (h₀.pow p).mul hs₁
    rw [mul_div_cancel₀ _ hp.ne', add_comm] at hl
    rw [mul_div_cancel₀ _ hp.ne'] at hr
    exact hl.sub hr
  unfold lifted
  apply Wt.add
  · refine h₀.homog_bound h₁ e A fun i j hij hc => ?_
    have hi : d₀ ≤ i := le_of_not_gt fun h => hc (Polynomial.X_pow_dvd_iff.mp hx i h)
    have hj : d₁ ≤ j := by
      have he := (Polynomial.le_natDegree_of_ne_zero hc).trans hA
      omega
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (affine_bound hu hv hij hi hj) hp.le
  · have hup := h₀.mono (div_le_div_of_nonneg_right hu hp.le)
    have hvp := h₁.mono (div_le_div_of_nonneg_right hv hp.le)
    refine ((hup.homog hvp (e-2*p) B).mul hL).mono ?_
    rw [Nat.cast_sub hep, Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ hp,
      add_mul, mul_assoc, div_mul_cancel₀ _ hp.ne']
    have hu' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hd₀) (sub_nonneg.mpr hu)
    have hv' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hd₁) (sub_nonneg.mpr hv)
    linarith

theorem lifted_weight_bound {ω : Slot m → ℝ} {u v r : ℝ} (hr : 0 ≤ r)
    (hu : u ≤ r) (hv : v ≤ r) (h₀ : Wt p ω (u/p) (base m p 0))
    (h₁ : Wt p ω (v/p) (base m p 1)) (hs₀ : Wt p ω u (slotOne m p 0))
    (hs₁ : Wt p ω v (slotOne m p 1)) (hD : Orders m p d₀ d₁ d₂ D)
    (he : e = D ∨ e = D+1) (hA : A.natDegree ≤ e-d₁) (hx : Polynomial.X^d₀ ∣ A)
    (B : Polynomial (PrimeFieldClosure p)) :
    Wt p ω (49.065*r - G m 0 * (r-u) - G m 1 * (r-v)) (lifted m p e A B ^ 24) := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  obtain ⟨hd₀,hd₁,_,hep,_,hg₀,hg₁,_,hh⟩ := hD
  have h := per_form hu hv h₀ h₁ hs₀ hs₁ hd₀ hd₁ (by omega : 2*p ≤ e) hA hx B
  refine (h.pow 24).mono ?_
  rw [Nat.cast_ofNat, ← mul_div_assoc, div_le_iff₀ hp]
  have hw : 24000*(e:ℝ) ≤ 49065*(p:ℝ) := by exact_mod_cast (show 24000*e ≤ 49065*p by omega)
  have h0 : (G m 0:ℝ)*p ≤ 24*d₀ := by exact_mod_cast hg₀
  have h1 : (G m 1:ℝ)*p ≤ 24*d₁ := by exact_mod_cast hg₁
  linarith only [mul_le_mul_of_nonneg_right hw hr,
    mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hv)]

theorem lifted_weights (hm : Signature m) (hf : ∀ i, Full (m i) (x i))
    (hs : x 0 + x 1 = x 2) (hD : Orders m p d₀ d₁ d₂ D)
    (he : e = D ∨ e = D+1) (hA : A.natDegree ≤ e-d₁) (hx : Polynomial.X^d₀ ∣ A)
    (B : Polynomial (PrimeFieldClosure p)) :
    Wt p 1 930 (lifted m p e A B ^ 24) ∧
    Wt p (input m x).weight ((input m x).cap 0) (lifted m p e A B ^ 24) := by
  constructor
  · have h := lifted_weight_bound (by norm_num : (0:ℝ) ≤ 22) le_rfl (by norm_num : (12:ℝ) ≤ 22)
      (baseWt hm p 0) (baseWt1 hm p) (slotWt hm p 0) (slotWt1 hm p) hD he hA hx B
    apply h.mono
    have hg : G m 1 = 16 := by rcases hm with rfl|rfl <;> rfl
    norm_num [hg]
  · have ha := (hf 0).1
    have hb := (hf 1).1
    have hh : 0 < log (x 2) := log_pos (by exact_mod_cast (show 1 < x 2 by omega))
    have hJ : 0 < 72*log (x 2) := by positivity
    have hr : 0 ≤ log (x 2)/(72*log (x 2)) := by positivity
    have hle (i : Fin 3) : log (x i)/(72*log (x 2)) ≤ log (x 2)/(72*log (x 2)) :=
      div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast (hf i).1)
        (by exact_mod_cast (show x i ≤ x 2 by fin_cases i <;> simp <;> omega))) hJ.le
    have h0 := log_group hm hf p 0
    have h1 := log_group hm hf p 1
    have h := lifted_weight_bound hr (hle 0) (hle 1) h0.1 h1.1 h0.2 h1.2 hD he hA hx B
    apply h.mono
    simp only [input, ← sub_div, ← mul_div_assoc, le_refl]

#print axioms lifted_weight_bound
#print axioms lifted_weights
end WittABC.Campana.OneRow
