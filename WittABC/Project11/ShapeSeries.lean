import WittABC.Project11.DistributionSeries

/-!
S. Pineda Montoya, Height §§5–6. Separate the corrected square term
before comparing two values of the loss. The remaining sum starts at n=3.
-/
noncomputable section
namespace WittABC.Project11.ShapeH16
open WittABC.H16 WittABC.Project11.Signed Real Finset
set_option maxHeartbeats 1400000

def tail (z q : ℝ) :=
  z/(1-q) - z^2/(2*(1-q^2)) + z^3/(6*(1-q^3)) -
    z^4/(24*(1-q^4)) + z^5/(120*(1-q^5))

def series (a b q : ℝ) := tail (a*q^3) q + quintic (b*q^2)

def chi (j : Fin 3) := exp (-2.754 + rowT 0 j)
def psi (j : Fin 3) := exp (-2.754 + rowT 0 j - rowEta 0 j)
def ratio (j : Fin 3) (v : ℝ) := exp (-rowD 0 j - v)

private theorem sum_tail {q : ℝ} (hq : 0 < q) (hu : q < 1) (z : ℝ) :
    HasSum (fun i : ℕ => quintic (z*q^i)) (tail z q) := by
  have hj (j : ℕ) (hj : j ≠ 0) (k : ℝ) :
      HasSum (fun i : ℕ => (z*q^i)^j/k) (z^j/(k*(1-q^j))) := by
    have h := (hasSum_geometric_of_lt_one (pow_nonneg hq.le j) (pow_lt_one₀ hq.le hu hj)).mul_left
      (z^j/k)
    have he (i : ℕ) : z^j/k*(q^j)^i = (z*q^i)^j/k := by
      rw [← pow_mul, mul_comm j i, pow_mul, mul_pow]; ring
    simp_rw [he] at h
    simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm] using h
  have h1 : HasSum (fun i : ℕ => z*q^i) (z/(1-q)) := by
    simpa only [pow_one, div_one, one_mul] using hj 1 (by decide) 1
  exact (((h1.sub (hj 2 (by decide) 2)).add (hj 3 (by decide) 6)).sub
    (hj 4 (by decide) 24)).add (hj 5 (by decide) 120)

private theorem shifted_tail {q : ℝ} (hq : 0 < q) (hu : q < 1) (z : ℝ) :
    tail (z*q) q = tail z q - quintic z := by
  have h := sum_tail hq hu z
  have ht := sum_tail hq hu (z*q)
  have ht' : HasSum (fun i : ℕ => quintic (z*q^(i+1))) (tail (z*q) q) := by
    simpa only [pow_succ', ← mul_assoc] using ht
  have he := h.tsum_eq
  rw [h.summable.tsum_eq_zero_add, ht'.tsum_eq, pow_zero, mul_one] at he
  linarith

theorem loss_eq {j : Fin 3} {v : ℝ} (hq : ratio j v < 1) :
    loss j v = series (chi j) (psi j) (ratio j v) := by
  let q := ratio j v
  let a := chi j
  have hs : tail (a*q^3) q = tail (a*q^2) q - quintic (a*q^2) := by
    rw [show a*q^3 = a*q^2*q by ring]
    exact shifted_tail (exp_pos _) hq _
  have he : psi j*q^2 = exp (-rowEta 0 j)*(a*q^2) := by
    unfold psi a chi
    rw [sub_eq_add_neg, exp_add]
    ring
  change (∑ n ∈ Icc 1 5, (-1:ℝ)^(n+1)*a^n*q^(2*n) /
    ((Nat.factorial n:ℝ)*(1-q^n))) + quintic (exp (-rowEta 0 j)*(a*q^2)) -
    quintic (a*q^2) = tail (a*q^3) q + quintic (psi j*q^2)
  rw [hs, he, show Icc 1 5 = ({1,2,3,4,5} : Finset ℕ) by decide]
  norm_num [tail, Nat.factorial]
  ring

theorem quintic_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 0.25) :
    quintic x ≤ quintic y := by
  have hy' := hx.trans hxy
  have h2 : y^2-x^2 ≤ (y-x)/2 := by
    linarith only [mul_le_mul_of_nonneg_right (show x+y ≤ 1/2 by linarith) (sub_nonneg.mpr hxy)]
  have h4 : y^4-x^4 ≤ y^2-x^2 := by
    have h : x^2+y^2 ≤ 1 := by
      nlinarith [pow_le_pow_left₀ hx hxy 2, pow_le_pow_left₀ hy' hy 2]
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 2))]
  unfold quintic
  linarith only [h2,h4,hxy,pow_le_pow_left₀ hx hxy 3,pow_le_pow_left₀ hx hxy 5]

theorem series_mono {a b q A B Q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (ha' : a ≤ A) (hb' : b ≤ B) (hq' : q ≤ Q)
    (hA : A ≤ 0.25) (hB : B ≤ 0.25) (hQ : Q < 1) :
    series a b q ≤ series A B Q := by
  have hQ' := hq.trans_le hq'
  have hA' := ha.trans_le ha'
  have hB' := hb.trans_le hb'
  have h1 : A*Q^3 ≤ 0.25 :=
    (mul_le_of_le_one_right hA'.le (pow_le_one₀ hQ'.le hQ.le)).trans hA
  apply add_le_add
  · have hl := sum_tail hq (hq'.trans_lt hQ) (a*q^3)
    have hu := sum_tail hQ' hQ (A*Q^3)
    rw [← hl.tsum_eq, ← hu.tsum_eq]
    refine hl.summable.tsum_le_tsum (fun i => ?_) hu.summable
    exact quintic_mono (by positivity) (by gcongr)
      ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ hQ'.le hQ.le)).trans h1)
  · exact quintic_mono (by positivity) (by gcongr)
      ((mul_le_of_le_one_right hB'.le (pow_le_one₀ hQ'.le hQ.le)).trans hB)

#print axioms loss_eq
#print axioms quintic_mono
#print axioms series_mono
end WittABC.Project11.ShapeH16
