import WittABC.H16.FormsAmbient

/-! H16. The geometric product cost of discarding the two base conditions
under the reweighted bracket from A.1. -/
noncomputable section
namespace WittABC.H16
open MvPolynomial Module Finset Real
open scoped Classical
set_option maxHeartbeats 1200000

theorem tilted (u : ℝ) : exp (-0.985*u) ≤ 0.015 + 0.985 * exp (-u) := by
  have h (x y : ℝ) : exp x * (y-x+1) ≤ exp y := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, show x+(y-x) = y by ring] at hh
    exact hh
  have h₁ := h (-0.985*u) 0
  rw [Real.exp_zero] at h₁
  linarith only [h₁, h (-0.985*u) (-u)]

theorem geom_bound {u : ℝ} (hu : 0 < u) (N : ℕ) :
    (∑ j : Fin N, exp (-0.985*u)^j.val) ≤
      (0.985:ℝ)⁻¹ * (1-exp (-u))⁻¹ := by
  have h₁ : 0 < 1-exp (-u) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h₂ : 0 < 1-exp (-0.985*u) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h₃ : 0.985*(1-exp (-u)) ≤ 1-exp (-0.985*u) := by linarith only [tilted u]
  rw [← mul_inv, Fin.sum_univ_eq_sum_range (fun j => exp (-0.985*u)^j)]
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) h₃ |>.trans_eq (one_div _))
  rw [le_div_iff₀ h₂,geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

variable {p s N : ℕ} [Fact p.Prime] [NeZero s]

def partitionFactor (p : ℕ) (b : ℝ) (j : Fin s) :=
  if j.val = 0 then 1 else (1 - exp (-((j.val:ℝ)*(p:ℝ)^j.val)/b))⁻¹

theorem pairGeom {b : ℝ} (hb : 0 < b) (j : Fin s) :
    (∏ a : Fin 2, ∑ k : Fin (bound N (a,j)),
      (exp (-0.985/b)^(cost p (a,j)))^k.val) ≤
    (if j = 0 then (N:ℝ)+1 else 1) * ((0.985:ℝ)⁻¹ * partitionFactor p b j)^2 := by
  by_cases hj : j = 0
  · subst j
    have hz (a : Fin 2) : (∑ k : Fin (bound N (a,(0:Fin s))),
        (exp (-0.985/b)^(cost p (a,(0:Fin s))))^k.val) = (bound N (a,(0:Fin s)):ℝ) := by
      simp only [cost, Fin.val_zero, pow_zero, one_pow, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      rw [Finset.card_univ, Fintype.card_fin]
    rw [Fin.prod_univ_two, hz, hz]
    norm_num [bound,partitionFactor]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  rw [ite_eq_right hj,one_mul,Fin.prod_univ_two,sq]
  have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
  have hp := (Fact.out (p := p.Prime)).pos
  have h1 := Nat.pos_of_ne_zero h0
  have h (a : Fin 2) : (∑ k : Fin (bound N (a,j)),
      (exp (-0.985/b)^(cost p (a,j)))^k.val) ≤ (0.985:ℝ)⁻¹ * partitionFactor p b j := by
    have h2 : 0 < (j.val:ℝ)*(p:ℝ)^j.val/b := by positivity
    have he : exp (-0.985/b)^(cost p (a,j)) = exp (-0.985*((j.val:ℝ)*(p:ℝ)^j.val/b)) := by
      rw [← exp_nat_mul, cost]
      push_cast
      congr 1
      ring
    unfold partitionFactor
    simp_rw [he]
    rw [ite_eq_right h0, neg_div]
    exact geom_bound h2 _
  apply mul_le_mul (h 0) (h 1) (by positivity)
  exact le_trans (by positivity) (h 0)

theorem reweighted (K : Type) [Field K] {b : ℝ} (hb : 0 < b) (m : ℕ) :
    bracket (exp (-0.985/b)) m (fun l => finrank K (filtration p s N K l)) ≤
      ((N:ℝ)+1) * (((0.985:ℝ)⁻¹)^s * partition p s b)^2 := by
  let _ : Fintype (Terms p s N) := termsFinite p s N
  have h1 : exp (-0.985/b) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hb.le)
  apply le_trans (ambient_le K (Real.exp_pos _).le h1 m)
  apply le_trans (box_sum (Real.exp_pos _).le)
  rw [Fintype.prod_prod_type_right]
  apply le_trans (prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => pairGeom hb j))
  rw [prod_mul_distrib, prod_pow, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hh : (∏ j : Fin s, if j = 0 then (N:ℝ)+1 else 1) = (N:ℝ)+1 := by simp
  rw [hh]
  exact le_rfl

theorem exp_lower (n : ℕ) (x : ℝ) (hx : 0 < x) :
    (1+x)^n ≤ exp (n*x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp x) _

theorem tilt_ratio : (0.985:ℝ)⁻¹ ≤ exp 0.015115 := by
  have h := exp_lower 128 (0.015115/128) (by norm_num)
  norm_num at h
  norm_num
  exact h.trans' (by norm_num)

omit [NeZero s] in
theorem offset (s : ℕ) :
    exp (-0.03057 * s) * ((0.985:ℝ)⁻¹ ^ s)^2 ≤ exp (-0.00034*s) := by
  have h := pow_le_pow_left₀ (by norm_num) tilt_ratio s
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) h 2) (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  apply le_of_eq
  congr 1
  push_cast
  ring

omit [NeZero s] in
theorem leakage (hs : 10^5 ≤ s) :
    (2*scale s + 1)*exp (-0.00034*s) ≤ 0.0000000001 := by
  have hs' : (100000 : ℝ) ≤ s := by exact_mod_cast hs
  have h₁ : Real.log 100000 ≤ 13 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have h := exp_lower 130 0.1 (by norm_num)
    norm_num at h
    exact le_trans (by norm_num) h
  have h₂ : 10^12 ≤ exp 34 := by
    have h := exp_lower 170 0.2 (by norm_num)
    norm_num at h
    exact le_trans (by norm_num) h
  have hs0 : 0 < (s:ℝ) := by linarith
  have h₃ := Real.log_le_sub_one_of_pos (show 0 < (s:ℝ)/100000 by positivity)
  rw [Real.log_div hs0.ne' (by norm_num)] at h₃
  have h₄ := Real.add_one_le_exp (0.00034*s - 34)
  have h₅ := mul_le_mul_of_nonneg_right h₂ (exp_pos (0.00034*s - 34)).le
  rw [← Real.exp_add, show (34:ℝ)+(0.00034*s-34) = 0.00034*s by ring] at h₅
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  unfold scale
  linarith

theorem tail_estimate (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (hs : 10^5 ≤ s) (hN : s^6 ≤ N) :
    tailH16 p s N K ≤ 0.0000000001 * normalizer p s N := by
  have hL := (scale_bounds hs).1
  have hB := bed_large hs hN
  have hb : 0 < bed s N := by linarith
  have he : -0.015*energyCap s N/bed s N = -0.03057*s := by
    rw [div_eq_iff hb.ne']
    unfold bed energyCap
    ring
  have hn : (N:ℝ)+1 ≤ (2 * scale s + 1) * bed s N := by
    have heq : (N:ℝ) = 2 * scale s * bed s N := (mul_div_cancel₀ _ (by positivity)).symm
    linarith
  unfold tailH16 highCharge normalizer
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left (reweighted K hb _) (Real.exp_pos _).le)
  calc
    _ = ((N:ℝ)+1) * (exp (-0.03057*s) * ((0.985:ℝ)⁻¹ ^ s)^2) *
        partition p s (bed s N)^2 := by ring
    _ ≤ ((2*scale s+1) * bed s N) * exp (-0.00034*s) * partition p s (bed s N)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul hn (offset s) (by positivity) (by positivity)
    _ = (2*scale s+1)*exp (-0.00034*s) * (bed s N * partition p s (bed s N)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (leakage hs) (by positivity)

#print axioms tilted
#print axioms geom_bound
#print axioms pairGeom
#print axioms reweighted
#print axioms exp_lower
#print axioms tilt_ratio
#print axioms offset
#print axioms leakage
#print axioms tail_estimate
end WittABC.H16
