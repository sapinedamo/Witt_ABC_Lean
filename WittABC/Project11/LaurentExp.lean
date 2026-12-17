import WittABC.Project11.LaurentTaylor

/-! Directed integer exponential bounds at every fixed-point argument.
Repeated squaring uses only natural numbers. -/
noncomputable section
namespace WittABC.Project11.Laurent
open Finset Real MeasureTheory
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def Q : ℕ := 10^7
def D : ℕ := 10^56
def depth : ℕ := 86
def M : ℕ := 2^depth
def val (x : ℤ) : ℝ := x / (Q:ℝ)
theorem dp : (0:ℝ) < D := by norm_num [D]
theorem qp : (0:ℝ) < Q := by norm_num [Q]
theorem mp : (0:ℝ) < M := by norm_num [M,depth]

def down : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => down k (n*n/D)

def up : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => up k (n*n/D+1)

theorem round_down {a b : ℕ} (hb : (0:ℝ) < b) :
    ((a/b:ℕ):ℝ) ≤ a/(b:ℝ) := by
  rw [le_div_iff₀ hb]
  exact_mod_cast Nat.div_mul_le_self a b

theorem round_up {a b : ℕ} (hb : (0:ℝ) < b) :
    (a:ℝ)/b ≤ ((a/b+1:ℕ):ℝ) := by
  rw [div_le_iff₀ hb]
  have h := Nat.mod_lt a (by exact_mod_cast hb : 0 < b)
  have e := Nat.mod_add_div a b
  have hh : a ≤ (a/b+1)*b := by rw [add_mul,mul_comm (a/b),one_mul]; omega
  exact_mod_cast hh

theorem down_le (k n : ℕ) : (down k n : ℝ) / D ≤ ((n:ℝ)/D)^(2^k) := by
  induction k generalizing n with
  | zero => simp [down]
  | succ k ih =>
    rw [down, pow_succ, pow_mul']
    apply (ih _).trans
    apply pow_le_pow_left₀ (by positivity)
    have h := round_down (a := n*n) dp
    push_cast at h
    convert div_le_div_of_nonneg_right h dp.le using 1
    ring

theorem le_up (k n : ℕ) : ((n:ℝ)/D)^(2^k) ≤ (up k n : ℝ) / D := by
  induction k generalizing n with
  | zero => simp [up]
  | succ k ih =>
    rw [up, pow_succ, pow_mul']
    apply le_trans _ (ih _)
    apply pow_le_pow_left₀ (by positivity)
    have h := round_up (a := n*n) dp
    rw [Nat.cast_mul] at h
    convert div_le_div_of_nonneg_right h dp.le using 1
    ring

def den (x : ℤ) := ((Q:ℤ)*M - x).toNat
def lowExp (x : ℤ) := down depth (D * den (-x) / (Q*M))
def highExp (x : ℤ) :=
  if den x = 0 then D * 3^x.natAbs else up depth (D*(Q*M)/den x+1)

theorem lowExp_le (x : ℤ) : (lowExp x:ℝ) ≤ D * exp (val x) := by
  have hd := dp
  have hq := qp
  have hm := mp
  rw [mul_comm, ← div_le_iff₀ hd]
  apply (down_le _ _).trans
  rw [show exp (val x) = exp (val x/M)^M by rw [← exp_nat_mul, mul_div_cancel₀ _ hm.ne']]
  apply pow_le_pow_left₀ (by positivity)
  apply le_trans (div_le_div_of_nonneg_right
    (round_down (a := D * den (-x)) (b := Q*M) (by rw [Nat.cast_mul]; exact mul_pos hq hm)) hd.le)
  by_cases h : 0 ≤ (Q:ℤ)*M - -x
  · have hh : ((den (-x)):ℝ) = (Q:ℝ)*M - -(x:ℝ) := by
      unfold den
      exact_mod_cast Int.toNat_of_nonneg h
    rw [Nat.cast_mul,Nat.cast_mul,hh]
    apply le_trans _ (add_one_le_exp _)
    unfold val
    exact le_of_eq (by field_simp; ring)
  · rw [show den (-x) = 0 from Int.toNat_eq_zero.mpr (le_of_not_ge h)]
    simp
    exact (exp_pos _).le

theorem le_highExp (x : ℤ) : (D:ℝ) * exp (val x) ≤ highExp x := by
  have hd := dp
  have hq := qp
  have hm := mp
  unfold highExp
  split
  · rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ hd.le
    have h : val x ≤ (x.natAbs:ℝ) := by
      have e : (x:ℝ) ≤ x.natAbs := by
        have hh := Int.cast_le (R := ℝ) |>.mpr (Int.le_natAbs (a := x))
        simpa only [Int.cast_natCast] using hh
      unfold val
      rw [div_le_iff₀ hq]
      exact e.trans (le_mul_of_one_le_right (by positivity) (by norm_num [Q]))
    apply (exp_le_exp.mpr h).trans
    rw [← mul_one (x.natAbs:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
  · rename_i h
    have hb : (0:ℝ) < den x := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [mul_comm, ← le_div_iff₀ hd]
    apply le_trans _ (le_up _ _)
    rw [show exp (val x) = exp (val x/M)^M by rw [← exp_nat_mul, mul_div_cancel₀ _ hm.ne']]
    apply pow_le_pow_left₀ (exp_pos _).le
    apply le_trans _ (div_le_div_of_nonneg_right (round_up (a := D*(Q*M)) hb) hd.le)
    have hh : (den x:ℝ) = (Q:ℝ)*M - (x:ℝ) := by
      have hh : 0 ≤ (Q:ℤ)*M-x := by unfold den at h; omega
      unfold den
      exact_mod_cast Int.toNat_of_nonneg hh
    have hl : (den x:ℝ)/(Q*M:ℝ) ≤ exp (-(val x/M)) := by
      rw [hh]
      apply le_trans _ (add_one_le_exp _)
      unfold val
      exact le_of_eq (by field_simp; ring)
    rw [exp_neg] at hl
    rw [Nat.cast_mul,Nat.cast_mul]
    field_simp at hl ⊢
    linarith

#print axioms lowExp_le
#print axioms le_highExp
end WittABC.Project11.Laurent
