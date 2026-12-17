import WittABC.Campana.Hyperbolic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators

/-!
S. Pineda Montoya, *A one-row Witt transfer and height bounds for weak
Campana sums of type (3, 3, 4)*, 16 December 2026, §§3.3–3.4, (3.3).
For exponent e = m + i the coordinate indexed by i may share prime
factors with another coordinate of the same entry. Coprimality is
needed between the three column values only.
-/

namespace WittABC.Campana
open Real Finset

private def copies (m v : ℕ) (i : Fin m) : ℕ :=
  if hm : 0 < m then
    (if i = ⟨0, hm⟩ then v / m - 1 else 0) +
    (if i = ⟨v % m, Nat.mod_lt _ hm⟩ then 1 else 0)
  else 0

private theorem copies_sum {m v : ℕ} (hm : 0 < m) (hv : m ≤ v) :
    (∑ i : Fin m, copies m v i * (m + i.val)) = v := by
  have hq : 1 ≤ v / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa)
  simp only [copies, dite_eq_left hm, add_mul, ite_mul, zero_mul, one_mul,
    sum_add_distrib, sum_ite_eq', mem_univ, ite_true, Nat.add_zero]
  rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_one]
  have := Nat.div_add_mod v m
  have := Nat.mul_le_mul_left m hq
  omega

/-- The positive integer in the exponent-(m+i) coordinate. -/
def coord (m x : ℕ) (i : Fin m) : ℕ :=
  ∏ p ∈ x.primeFactors, p ^ copies m (x.factorization p) i

/-- The additional product in the final column of (3.3). -/
def bundle (m x : ℕ) : ℕ := ∏ i : Fin m, coord m x i

/-- Evaluation of the third column at the integral point, with G = G₂. -/
def lastValue (m G x : ℕ) : ℕ := x ^ (G - 1) * bundle m x

theorem coord_pos (m x : ℕ) (i : Fin m) : 0 < coord m x i :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem bundle_pos (m x : ℕ) : 0 < bundle m x :=
  prod_pos fun i _ => coord_pos m x i

variable {m x y : ℕ}

theorem coord_product (h : Full m x) (hm : 0 < m) :
    (∏ i : Fin m, coord m x i ^ (m + i.val)) = x := by
  simp only [coord, ← Finset.prod_pow, ← pow_mul]
  rw [prod_comm]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization h.1.ne').symm
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨hp,hd,hx⟩ := Nat.mem_primeFactors.mp hp
  rw [prod_pow_eq_pow_sum, copies_sum hm ((hp.pow_dvd_iff_le_factorization hx).mp
    (h.2 p hp hd))]

theorem bundle_dvd (h : Full m x) (hm : 0 < m) : bundle m x ∣ x := by
  conv_rhs => rw [← coord_product h hm]
  exact prod_dvd_prod_of_dvd _ _ fun i _ => dvd_pow_self _ (by omega)

theorem coord_le (h : Full m x) (hm : 0 < m) (i : Fin m) : coord m x i ≤ x := by
  apply Nat.le_of_dvd h.1
  exact dvd_trans (dvd_prod_of_mem (coord m x) (mem_univ i)) (bundle_dvd h hm)

theorem log_coord_product (h : Full m x) (hm : 0 < m) :
    (∑ i : Fin m, ((m + i.val : ℕ) : ℝ) * log (coord m x i)) = log x := by
  conv_rhs => rw [← coord_product h hm]
  simp only [Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (coord_pos m x i).ne'))]
  simp only [Real.log_pow]

theorem bundle_bounds (h : Full m x) (hm : 0 < m) :
    log x / (2 * (m:ℝ) - 1) ≤ log (bundle m x) ∧
    log (bundle m x) ≤ log x / m := by
  have hpos : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [div_le_iff₀ (by linarith : (0:ℝ) < 2 * m - 1), le_div_iff₀ (by linarith : (0:ℝ) < m),
    bundle, Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (coord_pos m x i).ne'),
    ← log_coord_product h hm, mul_comm _ (2 * (m:ℝ) - 1), mul_sum, sum_mul]
  constructor
  · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _)
    have hi : (i.val:ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    push_cast
    linarith
  · refine sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right m i.val)
      (log_natCast_nonneg _)

theorem lastValue_pos (h : Full m x) (G : ℕ) : 0 < lastValue m G x :=
  Nat.mul_pos (pow_pos h.1 _) (bundle_pos m x)

theorem lastValue_coprime (h : Full m x) (hm : 0 < m) (hy : y.Coprime x) (G : ℕ) :
    y.Coprime (lastValue m G x) :=
  (hy.pow_right _).mul_right (Nat.Coprime.of_dvd_right (bundle_dvd h hm) hy)

#print axioms coord_pos
#print axioms bundle_pos
#print axioms coord_product
#print axioms bundle_dvd
#print axioms coord_le
#print axioms log_coord_product
#print axioms bundle_bounds
#print axioms lastValue_pos
#print axioms lastValue_coprime

end WittABC.Campana
