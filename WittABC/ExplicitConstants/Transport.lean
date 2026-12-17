import Std

/-!
Finite rational bounds for the fourth binary tower argument at deficit 1/42.
Source: S. Pineda Montoya, Transport, Theorem labelled thm:rev-trans and
the subsection on rounding, archive transport/new_transport.py.
The inequalities here check the finite rational endpoints. The comparison
of real logarithms with the series and the tensor transfer are separate.
-/
namespace WittABC.Transport

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- First n terms of 2 atanh z, evaluated exactly. -/
def oddSum (z : Rat) : Nat → Rat
  | 0 => 0
  | i+1 => oddSum z i + 2*z^(2*i+1)/(2*i+1 : Nat)

/-- Geometric tail majorant for 0 ≤ z < 1. -/
def remainder (z : Rat) (n : Nat) : Rat :=
  2*z^(2*n+1)/((2*n+1 : Nat)*(1-z^2))

/-- The next term after n summands. -/
def term (z : Rat) (n : Nat) : Rat := 2*z^(2*n+1)/(2*n+1 : Nat)

theorem termNonneg (z : Rat) (hz : 0 ≤ z) (n : Nat) : 0 ≤ term z n := by
  have h : 0 < ((2*n+1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  rw [term, Rat.div_def]
  exact Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.pow_nonneg hz))
    (Rat.le_of_lt (Rat.inv_pos.mpr h))

theorem termStep (z : Rat) (hz : 0 ≤ z) (n : Nat) :
    term z (n+1) ≤ term z n * z^2 := by
  have h : 0 < ((2*n+1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have h' : 0 < ((2*(n+1)+1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have hle : ((2*n+1 : Nat) : Rat) ≤ ((2*(n+1)+1 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (by omega)
  apply Rat.le_of_mul_le_mul_right _ h'
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left hle
    (Rat.mul_nonneg (termNonneg z hz n) (Rat.pow_nonneg hz)))
  have he : 2*(n+1)+1 = 2*n+1+1+1 := by omega
  rw [term, Rat.div_mul_cancel (Rat.ne_of_gt h'), Rat.mul_comm (term z n),
    Rat.mul_assoc, term, Rat.div_mul_cancel (Rat.ne_of_gt h), he,
    Rat.pow_succ z (2*n+1+1), Rat.pow_succ z (2*n+1)]
  grind

theorem remainderID (z : Rat) (h : 0 < 1-z^2) (n : Nat) :
    remainder z n * (1-z^2) = term z n := by
  have hn : 0 < ((2*n+1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have hm := Rat.mul_pos hn h
  have he : remainder z n * (1-z^2) * ((2*n+1 : Nat) : Rat) = 2*z^(2*n+1) := by
    rw [Rat.mul_assoc, Rat.mul_comm (1-z^2), remainder, Rat.div_mul_cancel (Rat.ne_of_gt hm)]
  apply Rat.le_antisymm
  · apply Rat.le_of_mul_le_mul_right _ hn
    rw [he, term, Rat.div_mul_cancel (Rat.ne_of_gt hn)]
    exact Rat.le_refl
  · apply Rat.le_of_mul_le_mul_right _ hn
    rw [he, term, Rat.div_mul_cancel (Rat.ne_of_gt hn)]
    exact Rat.le_refl

/-- The lower endpoints increase and the upper endpoints decrease. -/
theorem oddEnclosure (z : Rat) (hz : 0 ≤ z) (h : 0 < 1-z^2)
    (n k : Nat) :
    oddSum z n ≤ oddSum z (n+k) ∧
    oddSum z (n+k) + remainder z (n+k) ≤ oddSum z n + remainder z n := by
  induction k with
  | zero => exact ⟨Rat.le_refl, Rat.le_refl⟩
  | succ k ih =>
    have hstep : term z (n+k) + remainder z (n+k+1) ≤ remainder z (n+k) := by
      apply Rat.le_of_mul_le_mul_right _ h
      rw [Rat.add_mul, remainderID z h, remainderID z h]
      have := termStep z hz (n+k)
      grind
    have hterm := termNonneg z hz (n+k)
    rw [← Nat.add_assoc, oddSum]
    change oddSum z n ≤ oddSum z (n+k) + term z (n+k) ∧
      oddSum z (n+k) + term z (n+k) + remainder z (n+k+1) ≤ oddSum z n + remainder z n
    grind

#print axioms termNonneg
#print axioms termStep
#print axioms remainderID
#print axioms oddEnclosure

theorem tailBound (z : Rat) (hz : 0 ≤ z) (h : 0 < 1-z^2) (n k : Nat) :
    oddSum z n ≤ oddSum z (n+k) ∧ oddSum z (n+k) ≤ oddSum z n + remainder z n := by
  have hn : 0 < ((2*(n+k)+1 : Nat) : Rat) := Rat.natCast_pos.mpr (by omega)
  have hr : 0 ≤ remainder z (n+k) := by
    rw [remainder, Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.pow_nonneg hz))
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hn h)))
  have hs := oddEnclosure z hz h n k
  grind

theorem oddNegative (z : Rat) (n : Nat) : oddSum (-z) n = -oddSum z n := by
  have h (i : Nat) : (-z)^(2*i+1) = -(z^(2*i+1)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have he : 2*(i+1)+1 = 2*i+1+1+1 := by omega
      rw [he, Rat.pow_succ, Rat.pow_succ, Rat.pow_succ z, Rat.pow_succ z, ih]
      grind
  induction n with
  | zero => simp [oddSum]
  | succ n ih =>
    rw [oddSum, oddSum, h, ih, Rat.div_def, Rat.div_def]
    grind

theorem signedLower (z : Rat) (h : 0 < 1-z^2) (n k : Nat) :
    oddSum z n - remainder (if z < 0 then -z else z) n ≤ oddSum z (n+k) := by
  split
  · rename_i hz
    have hs := (tailBound (-z) (by grind) (by grind) n k).2
    rw [oddNegative, oddNegative] at hs
    grind
  · rename_i hz
    have hs := tailBound z (Rat.not_lt.mp hz) h n k
    grind

#print axioms tailBound
#print axioms oddNegative
#print axioms signedLower

/-- Use 18 terms and no decimal rounding between operations. -/
def reduced (x : Rat) (upper : Bool) : Rat :=
  let z := (x-1)/(x+1)
  oddSum z 18 + if upper then remainder z 18 else 0

def lnEndpoint (x : Rat) (k : Nat) (upper : Bool) : Rat :=
  k * reduced 2 upper + reduced (x/2^k) upper

/-- The lower endpoint for log s, before accounting for the ceiling. -/
def start (beta rho : Rat) := 84*rho + 1.53 - beta

/-- We weaken the paper's 10⁻⁴⁰ ceiling allowance to 10⁻¹⁶ here. -/
def endpoint (K : Nat) (beta rho : Rat) (upper : Bool) : Rat :=
  let u := start beta rho + if upper then 1/(10^16 : Rat) else 0
  (lnEndpoint K K.log2 upper + 10*u + 2*lnEndpoint (u+beta) 6 upper + lnEndpoint u 6 upper) /
    reduced 2 (!upper)

/-- Bounds for the minimum of the two third-argument logarithms. -/
def pair (K : Nat) (r₁ r₂ : Rat) (upper : Bool) :=
  min (endpoint K 2.70 r₁ upper) (endpoint K 2.754 r₂ upper)

theorem strong42 :
    1560.70883077 < pair 2617250 1.2678240 1.2681443 false ∧
    pair 2617250 1.2678240 1.2681443 true < 1560.70883078 ∧
    (1560.70883078 : Rat) < 1561 := by decide +kernel

/-- Positive denominator, dyadic normalization and regime II checks. -/
theorem reduction :
    0.69314 < reduced 2 false ∧ reduced 2 true < 0.69315 ∧
    40 * lnEndpoint 10 3 true < 93 ∧
    105 < start 2.754 1.2678240 ∧ start 2.70 1.26821 < 106 ∧
    (64 : Rat) < 105 ∧ (106 : Rat) + 1/10^16 + 2.754 < 128 ∧
    (1 : Rat) + 1/(10^40 : Rat) < 1 + 1/(10^16 : Rat) ∧
    (1.45 : Rat)*1250*38^2 = 2617250 ∧ (1.45 : Rat)*5800*38^2 = 12144040 := by
  decide +kernel

theorem revised42 :
    1560.78867320 < pair 2617250 1.26789 1.26821 false ∧
    pair 2617250 1.26789 1.26821 true < 1560.78867321 ∧
    1560.71575774 < pair 2617250 1.26783 1.26815 false ∧
    pair 2617250 1.26783 1.26815 true < 1560.71575775 := by decide +kernel

theorem earlier42 :
    1572.97849775 < pair 12227792000 1.26789 1.26821 false ∧
    pair 12227792000 1.26789 1.26821 true < 1572.97849776 ∧
    1572.90558229 < pair 12227792000 1.26783 1.26815 false ∧
    pair 12227792000 1.26783 1.26815 true < 1572.90558230 ∧
    1572.89865532 < pair 12227792000 1.2678240 1.2681443 false ∧
    pair 12227792000 1.2678240 1.2681443 true < 1572.89865533 := by decide +kernel

/-- The factor of 4672 refers to a ratio of prefactors under identical
order inputs. The last two ratios compare rounded fourth arguments. -/
theorem scalarFloor :
    let infimum : Rat := 256*1.0275*1.57^3*1.16
    infimum = 1180.8065194752 ∧ infimum < 1250 ∧ 1250 < 1.06*infimum ∧
    0.94*1250 < infimum ∧ (0.94 : Rat)^10 > 1/2 ∧
    (1560.70 : Rat) - 0.1 > 1560 ∧
    (12227792000 : Nat) = 4672 * 2617250 ∧
    (16745 : Rat)/1561 > 10.72 ∧ (4985 : Rat)/1561 > 3.19 := by decide +kernel

#print axioms reduction
#print axioms strong42
#print axioms revised42
#print axioms earlier42
#print axioms scalarFloor

/-- Signed version of the 20-term lower endpoint for Height, thm:finite. -/
def heightLower (x : Rat) : Rat :=
  let y := (x-1)/(x+1)
  oddSum y 20 - remainder (if y < 0 then -y else y) 20

def heightFloor (u : Nat) (beta : Rat) :=
  ((152 * heightLower 2 + heightLower (u/2^24 : Rat) + beta) * 10^10).floor

theorem heightScales :
    heightFloor 17604151 2.70 = 1081064843961 ∧
    heightFloor 16777212 2.754 = 1081123712066 ∧
    heightFloor 16777210 2.754 = 1081123710874 ∧
    heightFloor 16777169 2.754 = 1081123686436 ∧
    (153 : Rat)*0.694 + 2.754 < 110 := by decide +kernel

#print axioms heightScales

end WittABC.Transport
