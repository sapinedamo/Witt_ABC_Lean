import WittABC.Project11.ShapeH16

/-! Height §6. A finite Laurent expansion of the two H16 row losses.
The corrected square is retained exactly. Each remaining geometric tail
begins strictly after harmonic 110, regardless of its quintic index. -/
noncomputable section
namespace WittABC.Project11.Laurent
open WittABC.H16 WittABC.Project11.Signed WittABC.Project11.ShapeH16 Real Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def lossSum (j : Fin 3) (v : ℝ) : ℝ :=
  ∑ n ∈ Icc (1:ℕ) 5, ∑ m ∈ Icc (2:ℕ) (110/n),
    (-1:ℝ)^(n+1) / (n.factorial:ℝ) *
      exp ((n:ℝ)*(-2.754 + rowT 0 j - (if m = 2 then rowEta 0 j else 0)) +
        ((n*m:ℕ):ℝ)*(-rowD 0 j - v))

private def coeff (n : ℕ) := (-1:ℝ)^(n+1) / (n.factorial:ℝ)

private def column (a b q : ℝ) (n : ℕ) : ℝ :=
  b^n*(q^n)^2 + a^n*(q^n)^3/(1-q^n)

private theorem decompose {j : Fin 3} {v : ℝ} (hq : ratio j v < 1) :
    loss j v = ∑ n ∈ Icc 1 5, coeff n * column (chi j) (psi j) (ratio j v) n := by
  rw [loss_eq hq, show Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) by decide]
  norm_num [series,tail,quintic,coeff,column,Nat.factorial]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem geom {r : ℝ} (hr : r < 1) (A B : ℝ) (M : ℕ) (hM : 2 ≤ M) :
    (∑ i ∈ Icc 2 M, (if i = 2 then B else A) * r^i) =
      B*r^2 + A*r^3/(1-r) - A*r^(M+1)/(1-r) := by
  have hs : Icc 2 M = insert 2 (Ico 3 (M+1)) := by
    ext i
    simp only [mem_insert,mem_Icc,mem_Ico]
    omega
  rw [hs, sum_insert (by simp), ite_eq_left rfl]
  have he : (∑ i ∈ Ico 3 (M+1), (if i = 2 then B else A)*r^i) =
      A * ∑ i ∈ Ico 3 (M+1), r^i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hl := (mem_Ico.mp hi).1
    simp [show i ≠ 2 by omega]
  rw [he, geom_sum_Ico' hr.ne (by omega : 3 ≤ M+1)]
  ring

private theorem exp_term (j : Fin 3) (v : ℝ) (n m : ℕ) :
    exp ((n:ℝ)*(-2.754+rowT 0 j-(if m = 2 then rowEta 0 j else 0))+
      ((n*m:ℕ):ℝ)*(-rowD 0 j-v)) =
      (if m = 2 then (psi j)^n else (chi j)^n)*(ratio j v ^ n)^m := by
  rw [exp_add, exp_nat_mul, exp_nat_mul, pow_mul]
  by_cases hm : m = 2 <;> simp [hm,psi,chi,ratio]

private def remainder (a q : ℝ) (n : ℕ) : ℝ :=
  coeff n * (a^n*(q^n)^(110/n+1)/(1-q^n))

private theorem loss_error_eq {j : Fin 3} {v : ℝ} (hq : ratio j v < 1) :
    loss j v - lossSum j v = ∑ n ∈ Icc 1 5, remainder (chi j) (ratio j v) n := by
  rw [decompose hq,lossSum,← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  have hM : 2 ≤ 110/n := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact (Nat.le_div_iff_mul_le hl).mpr (by omega)
  have hr := pow_lt_one₀ (show 0 ≤ ratio j v from (exp_pos _).le)
    hq (Nat.ne_of_gt (mem_Icc.mp hn).1)
  simp_rw [exp_term]
  rw [← mul_sum, geom hr _ _ _ hM]
  unfold remainder coeff column
  ring

private theorem params (j : Fin 3) : chi j ≤ 0.24 ∧ psi j ≤ 0.24 := by
  have ht : exp (-1.46) ≤ 0.24 := by
    have h := Real.sum_le_exp_of_nonneg (x := 1.46) (by norm_num) 6
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    norm_num [sum_range_succ, Nat.factorial] at h
    linarith
  unfold chi psi
  constructor <;> apply le_trans _ ht <;> rw [exp_le_exp] <;>
    fin_cases j <;> norm_num [rowT,rowEta]

private theorem abs_coeff (n : ℕ) : |coeff n| = 1/(n.factorial:ℝ) := by
  simp [coeff,abs_div,abs_pow]

private theorem rem_bound {a q : ℝ} (ha : 0 < a) (ha' : a ≤ 0.24)
    (hq : 0 < q) (hq' : q ≤ 0.824) {n : ℕ} (hn : 1 ≤ n) :
    |remainder a q n| ≤ 0.000000002 := by
  have hc : |coeff n| ≤ 1 := by
    rw [abs_coeff]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos n) (by positivity)
  have hp : q^n ≤ 0.824 :=
    (pow_le_of_le_one hq.le (by linarith) (Nat.ne_of_gt hn)).trans hq'
  have hh : 111 ≤ n*(110/n+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have h := Nat.mod_add_div 110 n
    have h' := Nat.mod_lt 110 hn
    omega
  have hh' : (q^n)^(110/n+1) ≤ (0.824:ℝ)^111 := by
    rw [← pow_mul]
    exact (pow_le_pow_of_le_one hq.le (by linarith) hh).trans (pow_le_pow_left₀ hq.le hq' _)
  have hpos : 0 < 1-q^n := by linarith
  unfold remainder
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a^n*(q^n)^(110/n+1)/(1-q^n))]
  apply le_trans (mul_le_of_le_one_left (by positivity) hc)
  rw [div_le_iff₀ hpos]
  have hh'' : a^n ≤ 0.24 :=
    (pow_le_of_le_one ha.le (by linarith) (Nat.ne_of_gt hn)).trans ha'
  apply le_trans (mul_le_mul hh'' hh' (by positivity) (by norm_num))
  linarith only [hp]

theorem loss_error {j : Fin 3} {v : ℝ} (hq : ratio j v ≤ 0.824) :
    |loss j v - lossSum j v| ≤ 0.00000001 := by
  rw [loss_error_eq (hq.trans_lt (by norm_num))]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum (fun n hn =>
    rem_bound (exp_pos _) (params j).1 (exp_pos _) hq (mem_Icc.mp hn).1))
  norm_num [sum_const, Nat.card_Icc]


private theorem tail_nonneg {z q : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hq : 0 < q) (hq' : q < 1) : 0 ≤ tail z q := by
  have h (i : ℕ) (hi : 0 < i) : 0 < 1-q^i :=
    sub_pos.mpr (pow_lt_one₀ hq.le hq' (Nat.ne_of_gt hi))
  have h2 : z^2/(2*(1-q^2)) ≤ z/(1-q) := by
    have hv : 0 < 1-q := sub_pos.mpr hq'
    apply div_le_div₀ hz.le (pow_le_of_le_one hz.le hz' (by decide)) hv
    linarith only [pow_le_of_le_one hq.le hq'.le (by decide : 2 ≠ 0), hv]
  have h4 : z^4/(24*(1-q^4)) ≤ z^3/(6*(1-q^3)) := by
    apply div_le_div₀ (by positivity) (pow_le_pow_of_le_one hz.le hz' (by decide))
      (mul_pos (by norm_num) (h 3 (by decide)))
    linarith only [pow_le_pow_of_le_one hq.le hq'.le (by decide : 3 ≤ 4), h 3 (by decide)]
  have h5 : 0 ≤ z^5/(120*(1-q^5)) := div_nonneg (by positivity)
    (mul_nonneg (by norm_num) (h 5 (by decide)).le)
  unfold tail
  linarith

theorem loss_bounds {j : Fin 3} {v : ℝ} (hq : ratio j v ≤ 0.824) :
    0 ≤ loss j v ∧ loss j v ≤ 1 := by
  have hq₀ : 0 < ratio j v := exp_pos _
  have hq₁ := hq.trans_lt (by norm_num : (0.824:ℝ) < 1)
  obtain ⟨ha,hb⟩ := params j
  rw [loss_eq hq₁]
  constructor
  · have ht : chi j * ratio j v^3 ≤ 1 :=
      (mul_le_of_le_one_right (exp_pos _).le (pow_le_one₀ hq₀.le hq₁.le)).trans
        (ha.trans (by norm_num))
    have hy : psi j * ratio j v^2 ≤ 0.25 :=
      (mul_le_of_le_one_right (exp_pos _).le (pow_le_one₀ hq₀.le hq₁.le)).trans
        (hb.trans (by norm_num))
    apply add_nonneg (tail_nonneg (mul_pos (exp_pos _) (pow_pos hq₀ _)) ht hq₀ hq₁)
    exact (sub_nonneg.mpr (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (exp_pos _).le (pow_nonneg hq₀.le 2))))).trans
      (Distribution.quintic_bound (by positivity) (hy.trans (by norm_num)))
  · apply le_trans (series_mono (exp_pos _) (exp_pos _) hq₀ ha hb hq
      (by norm_num) (by norm_num) (by norm_num))
    norm_num [series,tail,quintic]

private theorem ratio₀ {v : ℝ} (h : -1.0358 ≤ v) : ratio 0 v ≤ 0.824 := by
  apply le_trans _ exp_end.2
  rw [ratio, exp_le_exp]
  norm_num [rowD]
  linarith

private theorem ratio₁ {v : ℝ} (h : -1.09179 ≤ v) : ratio 1 v ≤ 0.824 := by
  apply le_trans _ exp_end.2
  rw [ratio, exp_le_exp]
  norm_num [rowD]
  linarith

theorem loss0_error {v : ℝ} (h : -1.0358 ≤ v) :
    |loss 0 v - lossSum 0 v| ≤ 0.00000001 := loss_error (ratio₀ h)

theorem loss1_error {v : ℝ} (h : -1.09179 ≤ v) :
    |loss 1 v - lossSum 1 v| ≤ 0.00000001 := loss_error (ratio₁ h)

theorem loss0_abs {v : ℝ} (h : -1.0358 ≤ v) : |loss 0 v| ≤ 1 := by
  obtain ⟨hl,hu⟩ := loss_bounds (ratio₀ h)
  exact (abs_of_nonneg hl).trans_le hu

theorem loss1_abs {v : ℝ} (h : -1.09179 ≤ v) : |loss 1 v| ≤ 1 := by
  obtain ⟨hl,hu⟩ := loss_bounds (ratio₁ h)
  exact (abs_of_nonneg hl).trans_le hu

theorem H_abs {v : ℝ} (h : v ≤ 1.09179) : |H v| ≤ 1 := by
  have hlo := (loss_bounds (ratio₁ (by linarith : -1.09179 ≤ -v))).1
  exact abs_le.mpr ⟨middle_lower h,
    (sub_le_self _ (mul_nonneg (by norm_num) hlo)).trans
      (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le))⟩

theorem H_error {v c : ℝ} (h : v ≤ 1.09179) (hc : |C v - c| ≤ 0.00000001) :
    |H v - (c - 2*lossSum 1 (-v))| ≤ 0.00000003 := by
  have hl := loss1_error (by linarith : -1.09179 ≤ -v)
  unfold H
  rw [abs_le] at hc hl ⊢
  constructor <;> linarith

#print axioms loss_bounds
#print axioms loss0_error
#print axioms loss1_error
#print axioms loss0_abs
#print axioms loss1_abs
#print axioms H_abs
#print axioms H_error

#print axioms loss_error
end WittABC.Project11.Laurent
