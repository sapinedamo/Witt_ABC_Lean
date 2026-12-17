import WittABC.Project11.MeshIntegralPieces

/-!
# Signed H16 comparison from the individual quadratures

Height §6. Bound the finite distribution correction uniformly, use
the complementary distribution alone beyond 5.5, and charge the short
interval at its actual length. The resulting lower bound is uniform
for every s ≥ 10¹⁰ with scale at least 5.5.
-/
noncomputable section
namespace WittABC.Project11.MeshIntegral
open WittABC.H16 Signed Finset Real intervalIntegral
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

private theorem A_unit (v : ℝ) : 0 ≤ A v ∧ A v ≤ 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)⟩

theorem upper_error (s : ℕ) (v : ℝ) : upper s v ≤ A v + 1/s := by
  have hcorr (y : ℝ) : 0 ≤ correction y ∧ correction y ≤ 1 := by
    unfold correction
    constructor
    · exact mul_nonneg (by norm_num) (le_max_right _ _)
    rw [max_def]
    split <;> nlinarith only [sq_nonneg (y-2), sq_nonneg (y-1)]
  obtain ⟨h₁,h₂⟩ := hcorr (exp (-2.754-v))
  rw [upper, mul_add, mul_one, ← mul_div_assoc]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left h₁ (A_unit v).2).trans h₂) (Nat.cast_nonneg _))

private theorem integral_tail {s : ℕ} (hs : 100 ≤ s) (hl : 5.5 ≤ scale s) :
    Itail s ≤ (∫ v in (1.09179:ℝ)..5.5, A v*C v) +
      (∫ v in (5.5:ℝ)..scale s, C v) + (scale s - 1.09179)*((3:ℝ)/s) := by
  have hu := span_upper hs span_A
  have hC : Span C 1 1 := span_A.reflect
  have hi := (span_A.mul hC).integrable
  have hcut : (1.09179:ℝ) ≤ scale s := le_trans (by norm_num) hl
  have hpt (v : ℝ) : upper s v*upper s (-v) ≤ A v*C v+(3:ℝ)/s := by
    have hpos : 0 ≤ upper s (-v) := by
      unfold upper correction
      exact mul_nonneg (A_unit _).1 (add_nonneg zero_le_one (div_nonneg
        (mul_nonneg (by norm_num) (le_max_right _ _)) (Nat.cast_nonneg _)))
    have h2 : upper s (-v) ≤ 2 := (le_abs_self _).trans (hu.1 _)
    have h1 : 0 ≤ (1:ℝ)/s := by positivity
    have hs1 := mul_le_mul_of_nonneg_right (upper_error s v) hpos
    have hs2 := mul_le_mul_of_nonneg_left (upper_error s (-v)) (A_unit v).1
    have hs3 := mul_le_mul_of_nonneg_right h2 h1
    have hs4 := mul_le_mul_of_nonneg_right (A_unit v).2 h1
    unfold C
    simp only [div_eq_mul_inv] at hs1 hs2 hs3 hs4 ⊢
    linarith only [hs1,hs2,hs3,hs4]
  refine le_trans (b := ∫ v in (1.09179:ℝ)..scale s, A v*C v + (3:ℝ)/s) ?_ ?_
  · exact integral_mono_on hcut ((hu.mul hu.reflect).integrable _ _)
      ((hi _ _).add intervalIntegrable_const) (fun v _ => hpt v)
  rw [integral_add (hi _ _) intervalIntegrable_const, integral_const, smul_eq_mul,
    ← integral_add_adjacent_intervals (hi _ 5.5) (hi 5.5 _)]
  exact add_le_add (add_le_add le_rfl (integral_mono_on hl (hi _ _) (hC.integrable _ _)
    (fun v _ => mul_le_of_le_one_left (A_unit (-v)).1 (A_unit v).2))) le_rfl

private theorem finite_error {s : ℕ} (hs : 10^10 ≤ s) :
    (scale s - 1.09179)*((3:ℝ)/s) ≤ (0.00000006:ℝ) := by
  have hs' : (10:ℝ)^10 ≤ s := by exact_mod_cast hs
  have hp : (0:ℝ) < s := by linarith
  have h := log_le_sub_one_of_pos (show 0 < (s:ℝ)/10^10 by positivity)
  rw [log_div hp.ne' (by norm_num), log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [← mul_div_assoc,div_le_iff₀ hp,scale]
  linarith only [hs',h,log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]

/-- Combining the two rank contributions yields a positive signed definite integral
with the finite correction and both central losses already included. -/
theorem close_combined {s : ℕ} (hs : 10^10 ≤ s) (hL : 5.5 ≤ scale s)
    (hx : 1.294899 ≤ ∫ v in (-1.0358:ℝ)..0.968, (A v-loss 0 v)*H v)
    (hy : -0.041276 ≤ (∫ v in (0.968:ℝ)..1.09179, (A v-gain 0.051671914 v)*H v) +
      (∫ v in (1.09179:ℝ)..4.754, gain 0.051671914 v*C v))
    (hz : (∫ v in (1.09179:ℝ)..5.5, A v*C v) ≤ 1.253620)
    (ht : (∫ v in (5.5:ℝ)..scale s, C v) ≤ 0.0000001) :
    0.000002 ≤ ∫ v in -scale s..scale s, floorAt 0.051671914 s v := by
  have hs' : 100 ≤ s := le_trans (by decide : 100 ≤ 10^10) hs
  have hs₀ : (10:ℝ)^10 ≤ s := by exact_mod_cast hs
  have hmid : (0.027:ℝ)/s ≤ 0.000000001 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < s)]
    linarith only [hs₀]
  rw [floor_integral (by norm_num) (by norm_num) hs' (le_trans (by norm_num) hL)]
  linarith only [hx,hy,hz,ht,hmid,integral_tail hs' hL,finite_error hs]

/-- The central integral already includes its part of the square gain.
The tail threshold covers only the part to the right of 1.09179. -/
theorem close {s : ℕ} (hs : 10^10 ≤ s) (hL : 5.5 ≤ scale s)
    (hx : 1.294899 ≤ ∫ v in (-1.0358:ℝ)..0.968, (A v-loss 0 v)*H v)
    (hy : -0.041542 ≤ ∫ v in (0.968:ℝ)..1.09179, (A v-gain 0.051671914 v)*H v)
    (hz : (∫ v in (1.09179:ℝ)..5.5, A v*C v) ≤ 1.253620)
    (hc : 0.000266 ≤ ∫ v in (1.09179:ℝ)..4.754, gain 0.051671914 v*C v)
    (ht : (∫ v in (5.5:ℝ)..scale s, C v) ≤ 0.0000001) :
    0.000002 ≤ ∫ v in -scale s..scale s, floorAt 0.051671914 s v := by
  exact close_combined hs hL hx (by linarith only [hy,hc]) hz ht

#print axioms close_combined
#print axioms upper_error
#print axioms close
open WittABC.Generic

/-- Reinsert the mesh in the signed level count and discharge the
numerical part of the H16 construction at degree D. -/
theorem estimated_from_integral {p s D : ℕ} [Fact p.Prime] [NeZero s]
    {K : Type} [Field K] [CharP K p]
    (Γ : Fin 3 → MatW p s K) (hs : 10^10 ≤ s) (hD : 3*s^6 ≤ D)
    (ha : ∀ i, adapted Γ (D/3) i)
    (hm : Marginal p s (D/3) K 0.051671914)
    (hi : 0.000002 ≤ ∫ v in -scale s..scale s, floorAt 0.051671914 s v) :
    estimated Γ D := by
  have hs' : 10^5 ≤ s := le_trans (by decide : 10^5 ≤ 10^10) hs
  obtain ⟨hL,hu⟩ := scale_bounds hs'
  have hN : s^6 ≤ D/3 := by omega
  have hB : 100000000 ≤ bed s (D/3) := by
    have hg : (s:ℝ)^6 ≤ ((D/3:ℕ):ℝ) := by exact_mod_cast hN
    have ht : (10^5:ℝ)^5 ≤ (s:ℝ)^5 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hs') _
    apply (le_div_iff₀ (by positivity : 0 < 2*scale s)).mpr
    linarith only [hg,hu,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) s),
      Nat.cast_nonneg (α := ℝ) s]
  have hb : 0 < bed s (D/3) := lt_of_lt_of_le (by norm_num) hB
  have hmesh := floor_sum_lower (R := 0.051671914) (by norm_num) (by norm_num)
    (le_trans (by decide : 100 ≤ 10^10) hs) hb
  have herr : 100/bed s (D/3) ≤ 0.000001 := by
    rw [div_le_iff₀ hb]
    linarith only [hB]
  intro i
  rw [signed_eq_lattice Γ i (ha i)]
  apply (le_div_iff₀ (normalizer_pos hb)).mp
  exact le_trans (by linarith only [hi,herr]) (hmesh.trans (sum_bound hs' hb hm))

#print axioms estimated_from_integral

theorem integral_fine {s : ℕ} (hs : 10^10 ≤ s) (hL : 5.5 ≤ scale s)
    (h : 0.00000641 ≤ (∫ v in (-1.0358:ℝ)..0.968, (A v-loss 0 v)*H v) +
      (∫ v in (0.968:ℝ)..1.09179, (A v-gain 0.051671914 v)*H v) -
      (∫ v in (1.09179:ℝ)..5.5, A v*C v) +
      (∫ v in (1.09179:ℝ)..4.754, gain 0.051671914 v*C v))
    (ht : (∫ v in (5.5:ℝ)..scale s, C v) ≤ 0.0000001) :
    0.0000062 ≤ ∫ v in -scale s..scale s, floorAt 0.051671914 s v := by
  have hs' : 100 ≤ s := le_trans (by decide : 100 ≤ 10^10) hs
  have hs₀ : (10:ℝ)^10 ≤ s := by exact_mod_cast hs
  have hmid : (0.027:ℝ)/s ≤ 0.000000001 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < s)]
    linarith only [hs₀]
  rw [floor_integral (by norm_num) (by norm_num) hs' (le_trans (by norm_num) hL)]
  linarith only [h,ht,hmid,integral_tail hs' hL,finite_error hs]

end WittABC.Project11.MeshIntegral
