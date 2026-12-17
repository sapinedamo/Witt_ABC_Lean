import WittABC.Project11.LaurentPair
import WittABC.Project11.JointIntegralH16

/-! Height §6. Integrate reflected products of finite Laurent expansions
by endpoint evaluation. All divisions in the certificate round downward,
including those whose numerators are negative. -/
noncomputable section
namespace WittABC.Project11.Laurent
open Real MeasureTheory
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

private theorem eval_zero (t : Term) (x : ℝ) :
    t.eval x = t.eval 0 * exp (-(t.k:ℝ)*x) := by
  unfold Term.eval Term.mag
  rw [show val t.z - (t.k:ℝ)*x = val t.z + (-(t.k:ℝ)*x) by ring,
    exp_add, mul_zero, sub_zero]
  split <;> ring

private theorem product_eval (t u : Term) (x : ℝ) :
    t.eval x * u.eval (-x) = (t.eval 0 * u.eval 0) * exp (((u.k:ℝ)-t.k)*x) := by
  rw [eval_zero t x, eval_zero u (-x),
    show ((u.k:ℝ)-t.k)*x = -(t.k:ℝ)*x + -(u.k:ℝ)*(-x) by ring, exp_add]
  ring

private theorem product_int (a b : ℝ) (t u : Term) (hk : t.k ≠ u.k) :
    (∫ v in a..b, t.eval v * u.eval (-v)) * ((u.k:ℝ)-t.k) =
      t.eval b * u.eval (-b) - t.eval a * u.eval (-a) := by
  have h : (u.k:ℝ)-t.k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hk)
  simp_rw [product_eval]
  rw [intervalIntegral.integral_const_mul, Joint.exp_int _ _ h, mul_assoc,
    div_mul_cancel₀ _ h, mul_sub]

private theorem constant_int (a b : ℝ) (t u : Term) (hk : t.k = u.k) :
    (∫ v in a..b, t.eval v * u.eval (-v)) = (b-a) * (t.eval a * u.eval (-a)) := by
  simp_rw [product_eval, hk, sub_self, zero_mul, exp_zero, mul_one]
  rw [intervalIntegral.integral_const, smul_eq_mul]

private theorem cast_ediv_le {m n : ℤ} (hn : 0 < n) {x : ℝ}
    (h : (m:ℝ) ≤ x * n) : ((m/n:ℤ):ℝ) ≤ x := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply le_trans _ ((div_le_iff₀ hn').mpr h)
  rw [le_div_iff₀ hn']
  exact_mod_cast Int.ediv_mul_le m hn.ne'

theorem bound_le {a b : ℤ} (hab : a ≤ b) (t u : Term) :
    (bound a b t u : ℝ) ≤ (D:ℝ)^2 * (∫ v in val a..val b, t.eval v * u.eval (-v)) := by
  unfold bound
  split
  · rename_i hk
    apply cast_ediv_le (by norm_num [Q])
    rw [constant_int _ _ _ _ hk]
    push_cast
    have h : (val b - val a) * (Q:ℝ) = (b:ℝ)-a := by
      rw [val, val, ← sub_div, div_mul_cancel₀ _ qp.ne']
    apply (mul_le_mul_of_nonneg_left (both t u a).1
      (show 0 ≤ (b:ℝ)-a from sub_nonneg.mpr (by exact_mod_cast hab))).trans
    rw [← h]
    exact le_of_eq (by ring)
  · rename_i hk
    have e := product_int (val a) (val b) t u hk
    split
    · apply cast_ediv_le (by omega)
      push_cast
      rw [mul_assoc, e, mul_sub]
      exact sub_le_sub (both t u b).1 (both t u a).2
    · apply cast_ediv_le (by omega)
      push_cast
      rw [show (t.k:ℝ)-u.k = -((u.k:ℝ)-t.k) by ring, mul_assoc, mul_neg, e,
        neg_sub, mul_sub]
      exact sub_le_sub (both t u a).1 (both t u b).2

private theorem total_cons (t : Term) (L : List Term) (v : ℝ) :
    total (t :: L) v = t.eval v + total L v := by simp [total]

private theorem cont_eval (t : Term) : Continuous t.eval := by
  rw [show t.eval = fun x => t.eval 0 * exp (-(t.k:ℝ)*x) from funext (eval_zero t)]
  fun_prop

private theorem cont_total (L : List Term) : Continuous (total L) := by
  induction L with
  | nil =>
    rw [show total [] = fun _ => 0 from funext (by simp [total])]
    exact continuous_const
  | cons t L ih =>
    rw [show total (t :: L) = fun v => t.eval v + total L v from funext (total_cons t L)]
    exact (cont_eval t).add ih

private theorem sum_le_row {a b : ℤ} (hab : a ≤ b) (t : Term) (K : List Term) :
    ((K.map (bound a b t)).sum : ℝ) ≤
      (D:ℝ)^2 * (∫ v in val a..val b, t.eval v * total K (-v)) := by
  induction K with
  | nil => simp [total]
  | cons u K ih =>
    simp_rw [List.map_cons, List.sum_cons, Int.cast_add, total_cons, mul_add]
    rw [intervalIntegral.integral_add
      (by exact Continuous.intervalIntegrable ((cont_eval t).mul ((cont_eval u).comp continuous_neg)) _ _)
      (by exact Continuous.intervalIntegrable ((cont_eval t).mul ((cont_total K).comp continuous_neg)) _ _), mul_add]
    exact add_le_add (bound_le hab t u) ih

theorem sums_le {a b : ℤ} (hab : a ≤ b) (L K : List Term) :
    (sums a b L K : ℝ) ≤
      (D:ℝ)^2 * (∫ v in val a..val b, total L v * total K (-v)) := by
  induction L with
  | nil => simp [sums, total]
  | cons t L ih =>
    simp_rw [sums, List.map_cons, List.sum_cons, Int.cast_add, total_cons, add_mul]
    rw [intervalIntegral.integral_add
      (by exact Continuous.intervalIntegrable ((cont_eval t).mul ((cont_total K).comp continuous_neg)) _ _)
      (by exact Continuous.intervalIntegrable ((cont_total L).mul ((cont_total K).comp continuous_neg)) _ _), mul_add]
    exact add_le_add (sum_le_row hab t K) ih

#print axioms bound_le
#print axioms sums_le
end WittABC.Project11.Laurent
