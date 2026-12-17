import WittABC.AuxiliaryForms.SimultaneousOrders

/-!
Transport A.3, Step 5. Numeric conversion from the iterative order bound
to the precise real loss in eq:span-output.
-/
namespace WittABC.Generic

/-- Cancel the positive Frobenius scale before passing to real numbers. -/
theorem cancelScale {p ν m A c t a : ℕ} (hp : 1 < p) (hm : p^ν ≤ m*A)
    (h : (p-1)*(m*c) ≤ p^ν*((p-1)*t) + (p^ν-1)*a) :
    (p-1)*c ≤ A * ((p-1)*t + a) := by
  have h₁ := h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right a (Nat.sub_le (p^ν) 1)) _)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.zero_lt_of_lt hp) ν)
  calc
    _ ≤ (m*A)*((p-1)*c) := Nat.mul_le_mul_right _ hm
    _ = A*((p-1)*(m*c)) := by ring
    _ ≤ A*(p^ν*((p-1)*t) + p^ν*a) := Nat.mul_le_mul_left _ h₁
    _ = _ := by ring

theorem numericLoss {p s A : ℕ} {ε : ℝ} (hp : 1 < p) (ha : 0 < A)
    (hA : 4*(s : ℝ) < ε*A) (hε : 1/((p : ℝ)-1) < ε/4) :
    ((p : ℝ)-1)*s + A*p ≤ ((p : ℝ)-1)*A*(1+ε) := by
  have h₁ : 0 < (p : ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp)
  have h₂ := mul_lt_mul_of_pos_left hA h₁
  have h₃ := mul_lt_mul_of_pos_left ((div_lt_iff₀ h₁).mp hε)
    (by exact_mod_cast ha : 0 < (A : ℝ))
  linarith only [h₂, h₃, Nat.cast_nonneg (α := ℝ) A]

/-- The ceiling converts the real inequality to an integral divisibility
test, including the case when the requested order is nonpositive. -/
theorem lossBound {p s A ν m t e u : ℕ} {ε : ℝ}
    (hp : 1 < p) (hs : 1 ≤ s) (ha : 0 < A)
    (hA : 4*(s : ℝ) < ε*A) (hε : 1/((p : ℝ)-1) < ε/4) (hm : p^ν ≤ m*A)
    (ht : (p-1)*(m*(A*u-s*e*p^(s-1))) ≤
        p^ν*((p-1)*t) + (p^ν-1)*(e*(p^s-1))) :
    ⌈(u : ℝ) - (1+ε)*e*(p:ℝ)^(s-1)⌉₊ ≤ t := by
  have h := cancelScale hp hm ht
  have hstep : (p-1)*(A*u) ≤ A*((p-1)*t + e*(p*p^(s-1))) + (p-1)*(s*e*p^(s-1)) := by
    have h₁ : A*u ≤ A*u-s*e*p^(s-1) + s*e*p^(s-1) := by omega
    have h₂ : p^s-1 ≤ p*p^(s-1) := by
      rw [← pow_succ', Nat.sub_add_cancel hs]
      exact Nat.sub_le _ _
    have h₃ := h.trans <| Nat.mul_le_mul_left A <| Nat.add_le_add_left
      (Nat.mul_le_mul_left e h₂) _
    exact (Nat.mul_le_mul_left (p-1) h₁).trans (by
      rw [Nat.mul_add]
      exact Nat.add_le_add_right h₃ _)
  have hr := Nat.cast_le (α := ℝ) |>.mpr hstep
  push_cast [Nat.cast_sub hp.le] at hr
  have hl := mul_le_mul_of_nonneg_right (numericLoss hp ha hA hε)
    (by positivity : 0 ≤ (e : ℝ)*(p:ℝ)^(s-1))
  have hp' : 0 < (p : ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp)
  apply Nat.ceil_le.mpr
  apply le_of_mul_le_mul_left _ (show 0 < ((p : ℝ)-1)*A by positivity)
  linarith only [hr, hl]

/-- Both strict slack conditions used to choose the amplification scale. -/
theorem amplificationSlack {p s A D₀ D : ℕ} {ε : ℝ}
    (hp : 1 < p) (hs : 1 ≤ s) (ha : 0 < A)
    (hA : 4*(s : ℝ) < ε*A) (hD : (D₀ : ℝ) + ε*(p:ℝ)^(s-1) ≤ D) (E₀ : ℝ) :
    A*D₀+p^(s-1) < A*D ∧
    A*E₀ + ((s-1 : ℕ) : ℝ)*(p:ℝ)^(s-1) < A*(E₀+ε*(p:ℝ)^(s-1)) := by
  have hπ : 0 < (p:ℝ)^(s-1) := pow_pos (by exact_mod_cast Nat.zero_lt_of_lt hp) _
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have h₁ := mul_lt_mul_of_pos_right (by linarith : 1 < ε*A) hπ
  have h₂ := mul_le_mul_of_nonneg_left hD (by exact_mod_cast ha.le : 0 ≤ (A : ℝ))
  have h₃ := mul_lt_mul_of_pos_right (by linarith : (s : ℝ)-1 < ε*A) hπ
  constructor
  · exact_mod_cast (by linarith only [h₁, h₂] :
      (A : ℝ)*D₀+(p:ℝ)^(s-1) < A*D)
  · rw [Nat.cast_sub hs, Nat.cast_one]
    linarith only [h₃]

#print axioms cancelScale
#print axioms numericLoss
#print axioms lossBound
#print axioms amplificationSlack
end WittABC.Generic
