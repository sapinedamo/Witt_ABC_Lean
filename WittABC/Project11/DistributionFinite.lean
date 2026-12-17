import WittABC.H16.FormsFiniteDistribution
import Mathlib.Algebra.BigOperators.Fin

/-!
Height §§5–6 and cor:alt-mesh. A discrete proof of the rounded exponential
distribution bounds. Successive differences of the maximum distribution
telescope along one geometric slot. This avoids introducing a probability
space or taking a limit in the bounded profile sums.
-/
noncomputable section
namespace WittABC.Project11.Distribution
open Finset Real WittABC.H16
set_option maxHeartbeats 1500000

/-- The unrounded CDF including the degenerate case of no positive slots. -/
def F (n : ℕ) (x : ℝ) := if 0 ≤ x then (1-exp (-x))^n else 0

theorem F_nonneg (n : ℕ) (x : ℝ) : 0 ≤ F n x := by
  unfold F
  split
  · rename_i hx
    exact pow_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx))) _
  · exact le_rfl

theorem F_mono (n : ℕ) : Monotone (F n) := by
  intro x y h
  by_cases hx : 0 ≤ x
  · rw [F, ite_eq_left hx, F, ite_eq_left (hx.trans h)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx)))
      (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg h)) _) _
  rw [F, ite_eq_right hx]
  exact F_nonneg _ _

private theorem squeeze {A q D : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hD : 0 ≤ D) (hle : D ≤ A) (he : A - q*D = 1-q) (n : ℕ) :
    (1-q^(n+1))*D^n ≤ A^(n+1)-(q*D)^(n+1) ∧
    A^(n+1)-(q*D)^(n+1) ≤ (1-q^(n+1))*A^n := by
  induction n with
  | zero => simp [he]
  | succ n ih =>
    have hp : D^(n+1) ≤ A^(n+1) := pow_le_pow_left₀ hD hle _
    have hqD : 0 ≤ q*D := mul_nonneg hq hD
    have hq' : 0 ≤ 1-q^(n+1) := sub_nonneg.mpr (pow_le_one₀ hq hq1)
    have ht : 0 ≤ (1-q^(n+1))*A^n := mul_nonneg hq' (pow_nonneg (hD.trans hle) _)
    rw [show A^(n+1+1)-(q*D)^(n+1+1) =
        (1-q)*A^(n+1)+q*D*(A^(n+1)-(q*D)^(n+1)) by rw [← he]; ring]
    constructor
    · exact le_trans (le_of_eq (by ring))
        (add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hq1))
          (mul_le_mul_of_nonneg_left ih.1 hqD))
    · exact le_trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left ih.2 hqD).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hq) ht)))
        (le_of_eq (by ring))

theorem increment (n : ℕ) (x : ℝ) {d : ℝ} (hd : 0 < d) :
    let r := exp (-d)^(n+1)
    (1-r)*F n (x-d) ≤ F (n+1) x - r*F (n+1) (x-d) ∧
    F (n+1) x - r*F (n+1) (x-d) ≤ (1-r)*F n x := by
  let q := exp (-d)
  have hq : 0 ≤ q := (exp_pos _).le
  have hq1 : q ≤ 1 := exp_le_one_iff.mpr (by linarith)
  by_cases hx : 0 ≤ x
  · by_cases h : 0 ≤ x-d
    · have he : q * exp (-(x-d)) = exp (-x) := by
        unfold q
        rw [← exp_add]
        ring_nf
      have hs := squeeze hq hq1
        (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr h)))
        (show 1-exp (-(x-d)) ≤ 1-exp (-x) by
          apply sub_le_sub_left; rw [exp_le_exp]; linarith) (by linarith only [he]) n
      rw [mul_pow] at hs
      simpa only [F, ite_eq_left hx, ite_eq_left h, q] using hs
    · have hq' : 1-exp (-x) ≤ 1-q^(n+1) :=
        sub_le_sub_left ((pow_le_of_le_one hq hq1 (by omega : n+1 ≠ 0)).trans
          (show q ≤ exp (-x) from exp_le_exp.mpr (by linarith))) _
      have hA : 0 ≤ 1-exp (-x) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
      simp only [F, ite_eq_left hx, ite_eq_right h, mul_zero, sub_zero]
      rw [pow_succ' (1-exp (-x))]
      exact ⟨mul_nonneg hA (pow_nonneg hA _), mul_le_mul_of_nonneg_right hq' (pow_nonneg hA _)⟩
  · simp [F, hx, show ¬0 ≤ x-d by linarith]

/-- Telescoping comparison on a finite range, with its last endpoint kept. -/
theorem telescope (n L : ℕ) (x : ℝ) {d : ℝ} (hd : 0 < d) :
    let r := exp (-d)^(n+1)
    let T := F (n+1) x - r^L * F (n+1) (x-L*d)
    (∑ i ∈ range L, r^i * (1-r) * F n (x-i*d-d)) ≤ T ∧
    T ≤ ∑ i ∈ range L, r^i * (1-r) * F n (x-i*d) := by
  let r := exp (-d)^(n+1)
  let f (i : ℕ) := r^i * F (n+1) (x-i*d)
  have he (i : ℕ) : f i - f (i+1) =
      r^i * (F (n+1) (x-i*d) - r * F (n+1) (x-i*d-d)) := by
    unfold f
    rw [pow_succ, Nat.cast_add, Nat.cast_one,
      show x-((i:ℝ)+1)*d = x-i*d-d by ring]
    ring
  have hid : F (n+1) x - r^L * F (n+1) (x-L*d) =
      ∑ i ∈ range L, (f i - f (i+1)) := by
    rw [sum_range_sub']
    simp [f]
  dsimp only
  rw [hid]
  constructor
  · refine sum_le_sum fun i _ => ?_
    rw [he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (increment n _ hd).1 (pow_nonneg (pow_nonneg (exp_pos _).le _) _)
  · refine sum_le_sum fun i _ => ?_
    rw [he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (increment n _ hd).2 (pow_nonneg (pow_nonneg (exp_pos _).le _) _)


def rate (d : ℕ → ℝ) (i : ℕ) := exp (-(d i))^(i+1)
def cdf (n L : ℕ) (d : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ u : Fin n → Fin L,
    if (∑ i, ((u i).val:ℝ)*d i.val) ≤ x then
      ∏ i, rate d i.val^(u i).val * (1-rate d i.val) else 0

theorem cdf_succ (n L : ℕ) (d : ℕ → ℝ) (x : ℝ) :
    cdf (n+1) L d x = ∑ i ∈ range L, rate d n^i * (1-rate d n) * cdf n L d (x-i*d n) := by
  unfold cdf
  rw [← Equiv.sum_comp (Fin.snocEquiv (n := n) (fun _ => Fin L)), Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last, ← le_sub_iff_add_le, mul_ite, zero_mul, mul_comm]

theorem sandwich (n L : ℕ) (d : ℕ → ℝ) (hd : ∀ i, 0 < d i)
    (x : ℝ) (hx : ∀ i, x < L*d i) :
    F n x ≤ cdf n L d x ∧ cdf n L d x ≤ F n (x + ∑ i ∈ range n, d i) := by
  induction n generalizing x with
  | zero => simp [cdf, F]
  | succ n ih =>
    have hr : 0 ≤ rate d n := by unfold rate; positivity
    have hr1 : rate d n ≤ 1 := pow_le_one₀ (exp_pos _).le
      (exp_le_one_iff.mpr (neg_nonpos.mpr (hd n).le))
    have hn (i : ℕ) := ih (x-i*d n)
      (fun j => lt_of_le_of_lt (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (hd n).le)) (hx j))
    rw [cdf_succ]
    constructor
    · have ht := (telescope n L x (hd n)).2
      rw [show F (n+1) (x-L*d n) = 0 by rw [F, ite_eq_right (not_le.mpr (sub_neg.mpr (hx n)))],
        mul_zero, sub_zero] at ht
      exact le_trans ht (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hn i).1
        (mul_nonneg (pow_nonneg hr _) (sub_nonneg.mpr hr1)))
    · let y := x + ∑ i ∈ range (n+1), d i
      have ht := (telescope n L y (hd n)).1
      apply le_trans _ (le_trans ht (sub_le_self _ (mul_nonneg (pow_nonneg hr _) (F_nonneg _ _))))
      refine sum_le_sum fun i _ => ?_
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hr _) (sub_nonneg.mpr hr1))
      rw [show y - i*d n - d n = x-i*d n + ∑ j ∈ range n, d j by
        unfold y; rw [sum_range_succ]; ring]
      exact (hn i).2

#print axioms cdf_succ
#print axioms sandwich

#print axioms F_nonneg
#print axioms F_mono
#print axioms increment
#print axioms telescope
end WittABC.Project11.Distribution
