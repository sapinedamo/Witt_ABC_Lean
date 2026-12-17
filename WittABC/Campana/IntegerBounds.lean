import Std

/-! Campana, Section 3.4. Exact integer comparison and margin table.
All powers below are natural powers. No exponent or logarithm is rounded in floating point. -/

namespace WittABC.Campana

def bits (n : Nat) : Nat := n.log2 + 1

def heightExponent (a k : Nat) : Nat :=
  let C := 30 * a
  let bX := bits (2000 * k^8 + 2)
  let bU := 16*bX
  let bV := (36*C + 30)*bX
  let z := 2 * 3 + 3
  let q := 530 * (168 + 94 + 2000)
  let bA := 2 + 4*C*(bits 2+1)*z^2 + 2*C*(7+3*bits 2+2*bits z+4*bits (2*C)+4*bU)
  let bM := bV + 1 + 2*bA
  let bL := q * (200*(7+3*bM)+800)
  let bF := bL + 1 + bV
  2*(14+8*bits k+bF+1)+1

/-- Equation (3.1), with epsilon measured in thousandths, and log-size checks. -/
def checks (a k t eps fourG m v J : Nat) : Bool :=
  9 ≤ bits (12*(30*a)) && bits (12*(30*a)) < 16 && 5000*t < 2*k*eps && (eps*k + 1000*fourG)*(2*m-1) < 1000*k &&
    heightExponent a k == J && 2^(v-1) < (J+1)^1000 && (J+1)^1000 < 2^v

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem check334 : checks 10 930 24 65 72 4 53449 12290389509293593 = true := by
  decide +kernel

theorem check245 : checks 11 2500 40 41 128 5 53754 15183075644813865 = true := by
  decide +kernel

theorem check237 : checks 12 9300 84 23 288 7 54065 18832036236543917 = true := by
  decide +kernel

theorem upper (a k t eps fourG m v J : Nat)
    (h : checks a k t eps fourG m v J = true) : (heightExponent a k + 1)^1000 < 2^v := by
  simp only [checks, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [h.1.1.2]
  exact h.2

#print axioms check334
#print axioms check245
#print axioms check237
#print axioms upper
end WittABC.Campana
