import WittABC.ExplicitConstants.Height
import WittABC.ExplicitConstants.Transport
import WittABC.ExplicitConstants.Deletion

/-!
Cross-checks from S. Pineda Montoya's Height, thm:finite and prop:small,
and the corresponding appendix computations shared with Transport.
-/

namespace WittABC.Height
open WittABC.Transport

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1000000

/-- Combined H16 scalar certificate. The floor in the deletion count is
taken on the exact sum of the rational weights, including zero padding.
The T₃ height bound additionally requires analytic and arithmetic transfer. -/
theorem h16Certificate :
    heightFloor rowH16.u 2.754 = rowH16.w ∧ mesh rowH16 ∧
    1 + (weightBlock rowH16.r 16 2).floor = (rowH16.deleted : Int) ∧
    2^525494 < (rowH16.J rowH16.deleted + 1)^1000 ∧
    (rowH16.J rowH16.deleted + 1)^1000 < 2^525495 := by
  exact ⟨heightScales.2.2.2.1, mesh42.2.2.2, deletionH16, finiteH16.2.2⟩

/-- Inputs are the outward-rounded columns in billionths. The first
group uses a margin of 10 units, the other groups 4500 units. -/
theorem roundedMargins :
    (579356221 : Int) - 3*194520602 + 3961749 + 244828 - 10 = 982 ∧
    (573273007 : Int) - 3*192374336 + 3629250 + 237369 - 10 = 16608 ∧
    (365291965 : Int) - 3*123450321 + 4976844 + 85522 - 10 = 3358 ∧
    (364220524 : Int) - 3*123082445 + 4944174 + 85823 - 10 = 3176 ∧
    (1257818810 : Int) - 42365547 - 1215749754 + 304308 - 4500 = 3317 ∧
    (1294828690 : Int) - 41501780 - 1253611094 + 291998 - 4500 = 3314 ∧
    (1257846522 : Int) - 42397809 - 1215749754 + 307021 - 4500 = 1480 ∧
    (1294902485 : Int) - 41580270 - 1253611094 + 294440 - 4500 = 1061 ∧
    (1257843915 : Int) - 42400795 - 1215749754 + 313109 - 4500 = 1975 ∧
    (1294900091 : Int) - 41574926 - 1253619191 + 300147 - 4500 = 1621 := by
  decide +kernel

/-- Finite witnesses from height/logs/examples.log.
D is an input here, not a result about the deletion sum. -/
def sample (j r s D v : Nat) : Prop :=
  let N : Nat := if j < 10 then 3*s^6 else 120000*j^2*s^2
  let h := s.log2
  let L : Rat := heightLower 2*h + heightLower (s/2^h : Rat) + 2.754
  let d := ((N : Rat)*(L-1.2681443)/(2*L)).floor.toNat
  let J := cost s r N D
  2 ≤ j ∧ 2 ≤ r ∧ D < r ∧ 100000 ≤ s ∧ N % 3 = 0 ∧
  (j < 10 ∨ (r = 32*j^2 ∧ 10^10 ≤ s ∧ 24*s*(bits s+3)*10^6 < N)) ∧
  1.2681443 < L ∧ 1 ≤ d ∧ 2*d < N ∧ 2*L*(d+1 : Nat) ≤ N*(L-1.074) ∧
  j*(r+1)*(N+12*s^2+1) ≤ (2*j+1)*(r-1)*d ∧
  3*bits (r+2) + bits (N+1) < 2*(s-1) ∧ bits J = v ∧ J+1 ≤ 2^v

local instance (j r s D v : Nat) : Decidable (sample j r s D v) := by
  unfold sample
  infer_instance

theorem smallSamples :
    sample 2 18 100000 4 106 ∧ sample 3 34 100000 8 107 ∧
    sample 4 82 100000 18 108 ∧ sample 5 950 100000 216 112 ∧
    sample 6 1152 1307429 262 123 ∧ sample 7 1568 16433919 357 135 ∧
    sample 8 2048 206833311 466 147 ∧ sample 9 2592 2605353171 590 158 := by
  decide +kernel

theorem largerSamples :
    sample 10 3200 32837295173 728 169 ∧
    sample 12 4608 5222449668070 1048 191 ∧
    sample 20 12800 3364338262728852654388 2910 281 ∧
    sample 31 30752 4383336381730065856633231941190031 6992 404 ∧
    sample 50 80000 3708212985993282759984545863165295190992610893062028824 18190 615 ∧
    sample 100 320000
      43964784009598453108577917358311440365304332261069766663735751192616944747117836144520716172606524401301060525
      72758 1167 := by
  decide +kernel

#print axioms h16Certificate
#print axioms roundedMargins
#print axioms smallSamples
#print axioms largerSamples
end WittABC.Height
