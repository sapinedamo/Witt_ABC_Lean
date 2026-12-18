import WittABC.Project11.HeightClosed
import WittABC.Project11.Counted

/-!
Height §9.2. Count the actual columns for the enlarged Project 11 carrier
and estimate the factorial in binary elimination by summing logarithmic
increments. Both savings use the original H16 forms and deletion count.
-/

noncomputable section

namespace WittABC.Project11.H16
open Arithmetic Arithmetic.RationalAbc Arithmetic.WittCoordinateVanishing
open Height Real

private theorem factorialLog (n : ℕ) :
    log (n.factorial : ℝ) ≤ (n + 1 : ℝ) * log (n + 1) - n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hs : 0 < (n : ℝ) + 1 + 1 := by positivity
    have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have h := log_le_sub_one_of_pos (div_pos hn hs)
    rw [log_div hn.ne' hs.ne'] at h
    have hstep := mul_le_mul_of_nonneg_right h hs.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hs.ne'] at hstep
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul hn.ne' hf.ne']
    linarith only [ih, hstep]

/-- From n+1 ≤ 2^b, save 36/25 bits per factor up to a single endpoint. -/
private theorem factorialFits {n b j : ℕ} (h : n+1 ≤ 2^b)
    (hj : 25 * ((n+1) * b) ≤ 25*j + 36*n) : Fits n.factorial j := by
  have hs : 0 < (n:ℝ)+1 := by positivity
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hu := log_le_log hs (by exact_mod_cast h : (n:ℝ)+1 ≤ 2^b)
  rw [log_pow] at hu
  have hw : 25 * (((n:ℝ)+1)*b) ≤ 25*j + 36*n := by exact_mod_cast hj
  have hh : 36 * log 2 ≤ 25 := by linarith [log_two_lt_d9]
  have hp : 0 < log 2 := by linarith [log_two_gt_d9]
  suffices (n.factorial:ℝ) ≤ (2:ℝ)^j by
    unfold Fits
    exact_mod_cast this
  rw [← log_le_log_iff hf (by positivity), log_pow]
  linarith only [factorialLog n, mul_le_mul_of_nonneg_left hu hs.le,
    mul_le_mul_of_nonneg_right hw hp.le, mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n)]

def refinedBits (r m N j : ℕ) :=
  let ell := fun u : ℕ => u.log2 + 1
  let bκ := ell (2*(m+1)+2) + ell N + j + 2*m * ell (N+1)
  2 + max (max (3*ell (r+2) + ell (N+1)) (bκ+2)) 1

private theorem refinedCost {r a m N j : ℕ} (hf : Fits (2*m).factorial j) :
    let b := refinedBits r m N j
    let k := minSize r N (factorialInProof_5 2 m N)
    Fits (countedBudget a 2 (m+1) k + 2) (countedExponent a 2 (m+1) b (11+8*b)) := by
  dsimp only
  have hκ := (((Fits.bits (2*(m+1)+2)).mul (Fits.bits N)).mul hf).mul
    ((Fits.bits (N+1)).pow (2*m))
  have h := ((((Fits.bits (r+2)).pow 3).mul (Fits.bits (N+1))).add
    ((show Fits 4 2 from le_rfl).mul hκ)).add (show Fits 2 1 from le_rfl)
  have hk : Fits (minSize r N (factorialInProof_5 2 m N)) (refinedBits r m N j) := by
    refine h.widen ?_
    dsimp only [refinedBits]
    omega
  apply countedCost hk
  have hx := hk.pow 8
  unfold Fits at hx ⊢
  rw [Nat.pow_add]
  have h1 : 1 ≤ 2^(8*refinedBits r m N j) := Nat.one_le_two_pow
  omega

def factorialBits : ℕ := (2*m+1)*153 - 36*(2*m)/25
def enlarged (r D : ℕ) : ℕ := 3*(r-D)+5 + 1 + 4*2*(3*(r-D)+2)
def refinedJ : ℕ :=
  let b := refinedBits rowH16.r m rowH16.N factorialBits
  countedExponent (enlarged rowH16.r rowH16.deleted) 2 (m+1) b (11+8*b)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000

theorem refinedFactorial : Fits (2*m).factorial factorialBits :=
  factorialFits (n := 2*m) (b := 153) (j := factorialBits)
    (by decide +kernel) (by decide +kernel)

theorem refinedBudget : Fits (countedBudget (enlarged rowH16.r rowH16.deleted) 2 (m+1)
    (minSize rowH16.r rowH16.N (factorialInProof_5 2 m rowH16.N)) + 2) refinedJ := by
  unfold refinedJ
  exact refinedCost (r := rowH16.r) (a := enlarged rowH16.r rowH16.deleted) (m := m) (N := rowH16.N)
    (j := factorialBits) refinedFactorial

theorem refinedRounding :
    2^525338 < (refinedJ + 1)^1000 ∧ (refinedJ + 1)^1000 < 2^525339 := by
  simp only [refinedJ, countedExponent, AbcPolynomialMethod.sqrtLog, ← Nat.log2_eq_log_two]
  decide +kernel

end WittABC.Project11.H16

namespace WittABC.Excess.H16Bound
open Arithmetic Arithmetic.RationalAbc Arithmetic.WittCoordinateVanishing
open Project11 Height Project11.H16 Upstream

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1000000

/-- Carry any checked H16 size and rounding through the ordered-row argument. -/
theorem cutoffOfCost {k κ b J v : ℕ} (hk : 4 ≤ k)
    (hcost : Fits (b+2) J) (hv : (J+1)^1000 < 2^v)
    (excl : ExclusionH16 k κ ((b+2 : ℕ) : ℝ))
    (t : Triple) (hd : t.rad ^ 42 ≤ t.c ^ 41) :
    (t.c : ℝ) < tower 3 ((v : ℝ)/1000) := by
  refine (cutoff_iff (1/42) _).mp ?_ t (t.integer42.mpr hd)
  intro z hz
  have scalar : 42*(rowH16.r+1)*(rowH16.N+12*rowH16.s^2+1) ≤
      (2*42+1)*(rowH16.r-1)*rowH16.d := by decide +kernel
  have sel := selectedH16 (forget z)
  rw [count_eq] at sel
  have hb : (2:ℝ) ≤ ((b+2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ b+2 by omega)
  have h : (forget z).H < ((b+2 : ℕ) : ℝ) := by
    refine lt_of_not_ge fun he => excl (forget z) z.ab he ?_
    exact constructReducedRows (forget z) z.ab (hb.trans he)
      (by decide +kernel : 2 ≤ rowH16.r) (by decide +kernel : 2 ≤ 42) hk κ scalar hz sel
  unfold Fits at hcost
  exact fromIntegerCheck (forget z).c_pos (h.trans_le (by exact_mod_cast hcost)) hv

private theorem countedExclusion {r D m d N κ k : ℕ} (source : Counted)
    (hmem : PrimePlaceCarrierCondition_3) (cert : SpacePtsConditionCondition r m d N κ)
    (hm : 1 ≤ m) (hd : 2*d ≤ N) (hsize : minSize r N κ ≤ k)
    (ha : 3*(r-D)+5 ≤ k) (hn : m+1 ≤ k) (hr : r^2+1 ≤ k)
    (hrn : r*N ≤ k) (hkκ : 3*κ+2 ≤ k) (t : Triple)
    (hb : ((countedBudget (enlarged r D) 2 (m+1) k + 2 : ℕ) : ℝ) ≤ t.H) :
    ¬ ReducedRows t r D d (m+1) k N κ := by
  rintro ⟨z,h0,h1⟩
  have hpos := Nat.cast_nonneg (α := ℝ) (countedBudget (enlarged r D) 2 (m+1) k)
  push_cast at hb
  have hh : 0 < t.H := by linarith
  have hJ : (countedBudget (enlarged r D) 2 (m+1) k : ℝ) ≤ 4*t.H := by linarith
  have ok := z.valid hh hd hr hrn hkκ h0 h1
  obtain ⟨p,hp,havoid,hp',vanish⟩ := (z.system d (m+1) N κ).primeCounted source z.card_var.le
    (by rw [Fintype.card_fin]; omega) (by rw [z.card_col]; omega) (by omega) ha
    (Nat.succ_pos m) hn (by omega) (by rw [z.card_col]; exact hJ) ok
  exact z.nonzero havoid (vanish _ (z.restricted_membership hmem cert hm hd hsize hp'))

private theorem refinedFromCertificate (source : Counted) (hmem : PrimePlaceCarrierCondition_3)
    {κ : ℕ} (cert : SpacePtsConditionCondition rowH16.r m rowH16.d rowH16.N κ)
    (h : Fits (countedBudget (enlarged rowH16.r rowH16.deleted) 2 (m+1)
       (minSize rowH16.r rowH16.N κ) + 2) refinedJ)
    (t : Triple) (hd : t.rad ^ 42 ≤ t.c ^ 41) : (t.c : ℝ) < tower 3 525.339 := by
  have ⟨hk,ha,hn,hr,hrn,hkκ⟩ := size_lower κ
  rw [show (525.339 : ℝ) = (525339 : ℕ) / (1000 : ℝ) by norm_num]
  refine cutoffOfCost (κ := κ) hk h refinedRounding.2 ?_ t hd
  intro z _ hz
  exact countedExclusion source hmem cert (by decide +kernel) (by decide +kernel)
    le_rfl ha hn hr hrn hkκ z hz

theorem heightCounted (source : Counted) (hmem : PrimePlaceCarrierCondition_3)
    (elim : MvPolynomialCertIsHomogeneousData) (graded : Graded) (lift : Lift)
    (dep : DepDerivative) (pos : NonnegativeDegree) (jet : JetDerivative)
    (order : Arithmetic.ChartVanishingPolynomial.PrimeCharPCondition_78)
    (t : Triple) (hd : t.rad ^ 42 ≤ t.c ^ 41) : (t.c : ℝ) < tower 3 525.339 :=
  refinedFromCertificate source hmem
    (certificate elim graded lift (by decide +kernel : 1 ≤ rowH16.N)
      (localForms dep pos jet order sharpFormsH16))
    refinedBudget t hd

#print axioms heightCounted

end WittABC.Excess.H16Bound
