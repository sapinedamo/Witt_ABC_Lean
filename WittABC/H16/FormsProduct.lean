import WittABC.AuxiliaryForms.SimultaneousLocal

/-! Transport A.6 and B.1. The H16 data, cyclic product and degree remainder. -/
noncomputable section
namespace WittABC.H16
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial
open WittABC.Generic Real

set_option maxHeartbeats 1200000

def scale (s : ℕ) : ℝ := log s + 2.754
def bed (s N : ℕ) : ℝ := N / (2 * scale s)
def energyCap (s N : ℕ) : ℝ := 1.019*s*N/scale s

def dir (s N : ℕ) (i j : Fin 3) : ℝ :=
  (N:ℝ)/2 - (if i = j then 1.0358 else 1.09179) * bed s N

/-- The extra correction for the square is negative in the distinguished chart. -/
def test (s N : ℕ) (i j : Fin 3) (n : ℕ) : ℝ :=
  let r : ℝ := 1.2681443 - 0.0000001
  let d : ℝ := if i = j then 1.2312 else (3*r - 1.2312)/2
  let t : ℝ := if i = j then 1.2753 else (3*r - 1.2753)/2
  let e : ℝ := if i = j then -0.012 else 0.006
  ((n:ℝ)-1)*N/2 - (n*d-t + if n = 2 then e else 0) * bed s N

theorem scale_bounds {s : ℕ} (hs : 10^5 ≤ s) :
    0 < scale s ∧ scale s ≤ 1.019*s := by
  have hs' : (100000 : ℝ) ≤ s := by exact_mod_cast hs
  unfold scale
  constructor
  · linarith [Real.log_nonneg (by linarith : 1 ≤ (s:ℝ))]
  · linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < (s:ℝ))]

theorem bed_large {s N : ℕ} (hs : 10^5 ≤ s) (hN : s^6 ≤ N) : 10000000 ≤ bed s N := by
  obtain ⟨hL,hu⟩ := scale_bounds hs
  have hs' : (100000:ℝ) ≤ s := by exact_mod_cast hs
  have hN' : (s:ℝ)^6 ≤ N := by exact_mod_cast hN
  have h5 : (100000:ℝ)^5 ≤ (s:ℝ)^5 := by gcongr
  apply (le_div_iff₀ (by positivity : 0 < 2 * scale s)).mpr
  linarith only [hN', hu, mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) s),
    Nat.cast_nonneg (α := ℝ) s]

theorem dir_sum (s N : ℕ) (j : Fin 3) :
    dir s N 0 j + dir s N 1 j + dir s N 2 j =
      3*N/2 - (1.0358+2*1.09179)*bed s N := by
  fin_cases j <;> norm_num [dir] <;> ring

theorem test_sum (s N : ℕ) (j : Fin 3) (n : ℕ) :
    test s N 0 j n + test s N 1 j n + test s N 2 j n =
      ((n:ℝ)-1)*(3*N/2 - 3*(1.2681443-0.0000001)*bed s N) := by
  fin_cases j <;> by_cases h : n = 2 <;> norm_num [test,h] <;> ring

theorem cyclic_surplus {s D : ℕ} (hs : 10^5 ≤ s) (hD : 3*s^6 ≤ D)
    {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 3*x - 0.0000003) :
    (D:ℝ)/2 - x*bed s D ≤ 3*(D/3:ℕ)/2 - y*bed s (D/3) := by
  let N := D/3
  have hN : s^6 ≤ N := by unfold N; omega
  have hb := bed_large hs hN
  have hN' : 3*(N:ℝ) ≤ D := by exact_mod_cast (show 3*N ≤ D by unfold N; omega)
  have hD' : (D:ℝ) ≤ 3*N+2 := by exact_mod_cast (show D ≤ 3*N+2 by unfold N; omega)
  have hbd : 3 * bed s N ≤ bed s D := by
    unfold bed
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hN' (mul_nonneg (by norm_num) (scale_bounds hs).1.le)
  change (D:ℝ)/2 - x*bed s D ≤ 3*(N:ℝ)/2 - y*bed s N
  linarith only [hD', hb, mul_le_mul_of_nonneg_left hbd hx,
    mul_le_mul_of_nonneg_right hy (by linarith : 0 ≤ bed s N)]

variable {p s D : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

def intermediate (Γ : Fin 3 → MatW p s K) (N : ℕ) (i : Fin 3) (F : WP (Fin 2) s K) :=
  F ≠ 0 ∧ Homog (wt p) N F ∧ Deg (energy p) (energyCap s N) F ∧
    ∀ j, Low (xWt p) (dir s N i j) (pull (Γ j) F) ∧
      ∀ n : ℕ, 2 ≤ n → Low xBase (test s N i j n) (powX p n (pull (Γ j) F))

def initial (Γ : Fin 3 → MatW p s K) (D : ℕ) (F : WP (Fin 2) s K) :=
  F ≠ 0 ∧ Homog (wt p) D F ∧ Deg (energy p) (energyCap s D) F ∧
    (∀ j, Low (xWt p) ((D:ℝ)/2 - 1.074*bed s D) (pull (Γ j) F)) ∧
    ∀ j (n : ℕ), 2 ≤ n →
      Low xBase (((n:ℝ)-1)*D/2 - (n*1.2681443-1.2681443)*bed s D)
        (powX p n (pull (Γ j) F))

theorem cyclicProduct (Γ : Fin 3 → MatW p s K) (hs : 10^5 ≤ s) (hD : 3*s^6 ≤ D)
    (h : ∀ i, ∃ f, intermediate Γ (D/3) i f) : ∃ F, initial Γ D F := by
  let N := D/3
  let r := D - 3*N
  have hsum : N + N + N + r = D := by unfold r N; omega
  choose f hf using h
  let Xr : WP (Fin 2) s K := X (0,0) ^ r
  have hd (i) := (hf i).2.1
  have he (i) := (hf i).2.2.1
  have hu (i j) := (hf i).2.2.2 j
  have hX : Homog (wt p) 1 (X (0,0) : WP (Fin 2) s K) := Homog.X (by simp [wt])
  have eX : Deg (energy p) 0 (X (0,0) : WP (Fin 2) s K) := Deg.X (by simp [energy])
  refine ⟨f 0 * f 1 * f 2 * Xr, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hf 0).1 (hf 1).1) (hf 2).1)
      (pow_ne_zero _ (X_ne_zero _))
  · have h₁ := (((hd 0).mul (hd 1)).mul (hd 2)).mul (hX.pow r)
    rw [mul_one, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, hsum] at h₁
    exact h₁
  · apply ((((he 0).mul (he 1)).mul (he 2)).mul (eX.pow r)).mono
    simp only [mul_zero, add_zero, energyCap]
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (scale_bounds hs).1.le
    have hn : 3*(N:ℝ) ≤ D := by exact_mod_cast (show 3*N ≤ D by omega)
    have hm := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) s)
    unfold N at hm
    linarith only [hm]
  · intro j
    simp only [map_mul]
    apply ((((hu 0 j).1.mul (hu 1 j).1).mul (hu 2 j).1).mul_right
      (fun k => by unfold xWt wt; split <;> positivity)).mono
    rw [dir_sum]
    exact cyclic_surplus hs hD (by norm_num) (by norm_num)
  · intro j n hn
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    simp only [map_mul]
    have hp (i) := (hu i j).2 n hn
    apply ((((hp 0).mul (hp 1)).mul (hp 2)).mul_right
      (fun k => by unfold xBase; split <;> norm_num)).mono
    rw [test_sum]
    have hq := cyclic_surplus hs hD (x := 1.2681443) (y := 3*(1.2681443-0.0000001))
      (by norm_num) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ (n:ℝ)-1)]

#print axioms scale_bounds
#print axioms bed_large
#print axioms dir_sum
#print axioms test_sum
#print axioms cyclic_surplus
#print axioms cyclicProduct
end WittABC.H16
