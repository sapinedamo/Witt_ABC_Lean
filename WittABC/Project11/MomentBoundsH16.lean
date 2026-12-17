import WittABC.Project11.MomentH16

/-! Height §6. Evaluate the six moments of the lower polynomial.
The products retain the exact number of slots, with s ≥ 10^10. -/
noncomputable section
namespace WittABC.Project11.Moment
open Finset Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def normalized (i n : ℕ) (b : ℝ) := b * tail i n * (exp (-(shift + log n)/3))^i

theorem cube (i n : ℕ) (b : ℝ) (hn : 0 < n) :
    normalized i n b ^ 3 = b^3 * tail i n ^ 3 / (exp shift * n)^i := by
  have hx : exp (-(shift+log n)/3)^3 = (exp shift * n)⁻¹ := by
    rw [← Real.exp_nat_mul, show (↑(3:ℕ):ℝ)* (-(shift+log n)/3) = -(shift+log n) by
      push_cast; ring, exp_neg, exp_add, exp_log (by positivity)]
  rw [normalized, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm i 3, pow_mul, hx,
    inv_pow, div_eq_mul_inv]

theorem lower {i n : ℕ} {a b t : ℝ} (hn : 10^10 ≤ n)
    (ha : a ≤ 3) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : ((n:ℝ)-a)^i ≤ tail i n ^ 3 * (47-a)^i)
    (check : t^3 * 4.8496184^i * (47-a)^i ≤ b^3 * 0.999999999^i) :
    t ≤ normalized i n b := by
  have hn' : (10:ℝ)^10 ≤ n := by exact_mod_cast hn
  have hl : 0 < n := by omega
  have hp : 0 < 47-a := by linarith
  apply (Odd.strictMono_pow (show Odd 3 by decide) |>.le_iff_le).mp
  rw [cube i n b hl, le_div_iff₀ (by positivity), mul_pow]
  apply le_of_mul_le_mul_right _ (pow_pos hp i)
  calc
    _ = t^3 * exp shift ^ i * (47-a)^i * n^i := by ring
    _ ≤ b^3 * 0.999999999^i * n^i := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le shift_bound.2 i)
          (by positivity)) (by positivity)) check
    _ = b^3 * (0.999999999*n)^i := by rw [mul_pow, mul_assoc]
    _ ≤ b^3 * (((n:ℝ)-a)^i) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) i) (by positivity)
    _ ≤ _ := by rw [mul_assoc (b^3)]; exact mul_le_mul_of_nonneg_left h (by positivity)

theorem upper {i n : ℕ} {a b t : ℝ} (hn : 10^10 ≤ n)
    (ha : 0 ≤ a) (ha' : a ≤ 3) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : tail i n ^ 3 * (47-a)^i ≤ ((n:ℝ)-a)^i)
    (check : b^3 ≤ t^3 * 4.8496182^i * (47-a)^i) :
    normalized i n b ≤ t := by
  have hn' : (10:ℝ)^10 ≤ n := by exact_mod_cast hn
  have hl : 0 < n := by omega
  have hp : 0 < 47-a := by linarith
  apply (Odd.strictMono_pow (show Odd 3 by decide) |>.le_iff_le).mp
  rw [cube i n b hl, div_le_iff₀ (by positivity), mul_pow]
  apply le_of_mul_le_mul_right _ (pow_pos hp i)
  calc
    _ ≤ b^3 * (((n:ℝ)-a)^i) := by
      rw [mul_assoc (b^3)]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ b^3 * (n:ℝ)^i :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) i) (by positivity)
    _ ≤ t^3 * exp shift ^ i * (47-a)^i * n^i := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact check.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) shift_bound.1 i)
          (by positivity)) (by positivity))
    _ = _ := by ring

/-- Three times the 26 rates remaining after integrating the pairs 1,3,4,5. -/
def frontRates : List ℕ := [16,20,24,26,28,32,34,36,40,42,44,48,75,81,84,87,93,99,
  105,108,111,117,123,129,132,135]

def front (i : ℕ) : ℝ := (frontRates.map (fun r => (r:ℝ) / (r-i:ℝ))).prod

def value (i s : ℕ) := normalized i s (front i)

theorem moment3 {s : ℕ} (hs : 10^10 ≤ s) :
    0.02509542 ≤ value 3 s := by
  have hf : front 3 = 540672/96577 := by norm_num [front, frontRates]
  rw [value,hf]
  exact lower hs (by norm_num) (by norm_num) (by norm_num) (order3 s (by omega)) (by norm_num)

theorem moment4 {s : ℕ} (hs : 10^10 ≤ s) :
    value 4 s ≤ 0.00769981 := by
  have hf : front 4 = 502393461984920802933/48462802283731419200 := by norm_num [front, frontRates]
  rw [value,hf]
  exact upper hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (order4 s (by omega)) (by norm_num)

theorem moment6 {s : ℕ} (hs : 10^10 ≤ s) :
    0.00078843 ≤ value 6 s := by
  have hf : front 6 = 25952256/676039 := by norm_num [front, frontRates]
  rw [value,hf]
  exact lower hs (by norm_num) (by norm_num) (by norm_num) (order6 s (by omega)) (by norm_num)

theorem moment8 {s : ℕ} (hs : 10^10 ≤ s) :
    value 8 s ≤ 0.00009255 := by
  have hf : front 8 = 63993873569625974898/397003458671547853 := by norm_num [front, frontRates]
  rw [value,hf]
  exact upper hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (order8 s (by omega)) (by norm_num)

theorem moment10 {s : ℕ} (hs : 10^10 ≤ s) :
    0.00001280 ≤ value 10 s := by
  have hf : front 10 = 6722851150339350073344/8391972370649006965 := by norm_num [front, frontRates]
  rw [value,hf]
  exact lower hs (by norm_num) (by norm_num) (by norm_num) (order10 s (by omega)) (by norm_num)

theorem moment12 {s : ℕ} (hs : 10^10 ≤ s) :
    value 12 s ≤ 0.00000238 := by
  have hf : front 12 = 940797/184 := by norm_num [front, frontRates]
  rw [value,hf]
  exact upper hs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (order12 s (by omega)) (by norm_num)

def estimate (s : ℕ) := 128/21 * value 3 s - 15 * value 4 s + 20 * value 6 s -
  18 * value 8 s + 60/7 * value 10 s - 5/3 * value 12 s

theorem estimate_lower {s : ℕ} (hs : 10^10 ≤ s) : 0.051673 ≤ estimate s := by
  unfold estimate
  linarith only [moment3 hs, moment4 hs, moment6 hs, moment8 hs, moment10 hs, moment12 hs]

#print axioms estimate_lower
end WittABC.Project11.Moment
