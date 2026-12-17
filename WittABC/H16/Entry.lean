import WittABC.H16.Quotas

/-! Transport §6. Archimedean bounds on the new integral probes. The
coefficient argument adapts OpenAI Rational.ProbesBounds. The powers
and the degree allowance include both of the new reserves. -/
noncomputable section
namespace WittABC.H16
open Real OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.ABC.Rational.Probes
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Classical OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxHeartbeats 2000000

variable (t : Upstream.Ordered) (T : ℕ)

theorem factor_le (i : Fin 3) : factorDeg t T i ≤ (digitForm t).k i * T := by
  unfold factorDeg Form.k
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_right_comm (powIdx x)]
  exact Nat.mul_le_mul_right _ (reserved_le T x)

theorem allowance_ge (i : Fin 3) : ((digitForm t).k i:ℝ) ≤ allowance t i := by
  have hk : ((digitForm t).k i:ℝ) ≤ (digitForm t).K := Nat.cast_le.mpr ((digitForm t).k_le i)
  have hd : (if i = 0 then slope else 0) ≤ 1 := by split <;> linarith [probe_slopes.2.1]
  unfold allowance
  exact le_add_of_le_of_nonneg (by
    linarith only [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hk)])
    (mul_nonneg (by positivity) probe_slopes.2.2.1)

theorem row_budget (hT : 0 < T) (i : Fin 3) :
    (factorDeg t T i:ℝ) + rowDeg t T i ≤ (allowance t i+2)*T := by
  have hd : (factorDeg t T i:ℝ) ≤ allowance t i * T :=
    (Nat.cast_le.mpr (factor_le t T i)).trans (by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (allowance_ge t i) (by positivity))
  unfold rowDeg
  rw [Nat.cast_add]
  linarith only [Nat.ceil_lt_add_one (sub_nonneg.mpr hd),(Nat.one_le_cast (α:=ℝ)).mpr hT]

theorem factor_norm (i : Fin 3) : ‖factorPoly t T i‖ ≤ exp (factorDeg t T i) := by
  unfold factorDeg
  rw [Nat.cast_sum,exp_sum]
  refine (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (by intros; positivity) ?_)
  intro x _
  rw [Nat.cast_mul,exp_nat_mul]
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (normDigit t i x) _)

theorem translateBound {σ : Type} {w d : ℝ} {z : σ → ℤ} (hw : 0 ≤ w)
    (hz : ∀ i, |(z i : ℝ)| ≤ exp w + 1)
    (P : MvPolynomial σ ℤ) (hn : ‖P‖ ≤ exp d) (hd : P.totalDegree ≤ d) :
    ‖translate z P‖ ≤ exp ((w + 3) * d) := by
  -- Translation costs exp(w + 2) per degree in coefficient 1-norm.
  have hX (i : σ) : ‖C (z i) + X i‖ ≤ exp (w + 2) := by
    refine (norm_add_le ..).trans ?_
    rw [norm_C, Int.norm_eq_abs, norm_X, exp_add]
    linarith only [hz i, one_le_exp hw,
      mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos w).le]
  refine (norm_bind₁_le_pow (one_le_exp (by positivity)) hX P).trans ?_
  rw [← exp_nat_mul, show (w + 3) * d = d + d * (w + 2) by ring, exp_add]
  gcongr

theorem entryBound (hT : 0 < T) {v : ℝ} {z : Coord (widths t) → ℤ}
    (hv : 0 ≤ v) (hz : ∀ i, |(z i : ℝ)| ≤ exp v + 1)
    (i : Fin 3) (r : Rows t T) (c : Cols t T) :
    |(probe t T z i r c:ℝ)| ≤ exp (((v+3)*(allowance t i+2))*T) := by
  rcases r with ⟨j,m⟩
  rw [← Int.norm_eq_abs,probe,Matrix.of_apply]
  split
  case isFalse => rw [norm_zero]; exact (exp_pos _).le
  case isTrue h =>
    change j = i at h
    subst j
    rw [mul_assoc (v+3)]
    have hb := row_budget t T hT i
    refine (norm_coeff_le ..).trans (translateBound hv hz _ ?_ ?_)
    · refine (norm_mul_le ..).trans ?_
      rw [norm_monomial,norm_one,mul_one]
      exact (factor_norm t T i).trans (exp_le_exp.mpr
        ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hb))
    · have hd : (factorPoly t T i).totalDegree ≤ factorDeg t T i :=
        (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun x _ =>
          (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ ((digitForm t).deg i x)))
      apply le_trans _ hb
      rw [← Nat.cast_add,Nat.cast_le]
      exact (totalDegree_mul ..).trans (add_le_add hd ((totalDegree_monomial_le ..).trans m.le))

theorem costs_small :
    (10:ℝ)^20 ≤ digits ∧ (len:ℝ)^4 ≤ 0.000000000001*digits ∧
    (↑(digitForm t).K : ℝ) ≤ digits + (len:ℝ)^4 := by
  have hd : (10:ℝ)^12 * (len:ℝ)^4 ≤ digits := by exact_mod_cast digits_large.2
  exact ⟨by exact_mod_cast digits_large.1,by linarith,by exact_mod_cast formK t⟩

theorem overheadCost :
    (((digitForm t).K:ℝ) + digits + 1)*radius + 2 ≤ 0.00001870*digits := by
  obtain ⟨hi,hj,hk⟩ := costs_small t
  linarith only [hi,hj,hk,mul_le_mul_of_nonneg_left probe_slopes.2.2.2
    (show 0 ≤ ((digitForm t).K:ℝ) + digits + 1 by positivity)]

theorem allowance_max (i : Fin 3) : allowance t i + 2 ≤ 2 * digits := by
  obtain ⟨hi,hj,hk⟩ := costs_small t
  have h : 0 ≤ (if i = 0 then slope else 0) := by split <;> linarith [probe_slopes.1]
  have h' : ((digitForm t).k i:ℝ) ≤ (digitForm t).K := by exact_mod_cast (digitForm t).k_le i
  unfold allowance
  linarith only [hi,hj,hk,overheadCost t,mul_nonneg h (sub_nonneg.mpr h')]

theorem scale_slack (hh : limit ≤ t.H) : 10^12 * (digits:ℝ) ≤ t.H := by
  have hd := (costs_small t).1
  have hd' : (10:ℝ)^12 ≤ (digits:ℝ)^2 := by nlinarith
  linarith only [(height_for_digits hh).2.1,mul_le_mul_of_nonneg_right hd' digitPos.le]

theorem first_cost (hh : limit ≤ t.H) :
    (unitCost t + 3)*(allowance t 0 + 2) ≤
      1.0000188*t.H - 0.494131899*(t.H-log t.a) := by
  obtain ⟨hi,hj,hk⟩ := costs_small t
  have hk0 : ((digitForm t).k 0:ℝ) ≤ (digitForm t).K := by exact_mod_cast (digitForm t).k_le 0
  have hred := mul_le_mul_of_nonneg_right
    (show 0.494131899 ≤ slope by linarith [probe_slopes.1]) (sub_nonneg.mpr hk0)
  have hmain : allowance t 0 + 2 ≤
      (1-0.494131899)*digits + 0.494131899*((digitForm t).k 0:ℝ) + 0.00001871*digits := by
    unfold allowance
    rw [ite_eq_left rfl]
    linarith only [hi,hj,hk,hred,overheadCost t]
  have hdeg : ((digitForm t).k 0:ℝ)*unitCost t ≤ log t.a+(len:ℝ)^4*unitCost t := blockDegree t 0
  linarith only [mul_le_mul_of_nonneg_right hmain (unitPos t).le, hdeg,
    mul_le_mul_of_nonneg_right hj (unitPos t).le, allowance_max t 0, recoverHeight t,
    scale_slack t hh, t.H_pos]

end WittABC.H16
