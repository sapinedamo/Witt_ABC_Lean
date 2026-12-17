import Std

/-!
S. Pineda Montoya, *Excess multiplicities and sparse coordinates*, §7.1.
The integer inequalities are stated after clearing the positive factor r + 1.
The variables t, e, h are the multiplicity, assigned exponent and residual
valuation in the paper. The case v = t (r + 1) needs the cap on e.
-/

namespace WittABC.Excess

/-- For positive v, the ceiling of v/(r+1). -/
def multiplicity (r v : Nat) : Nat := (v - 1) / (r + 1) + 1

def exponent (r v : Nat) : Nat := min r (v / multiplicity r v)

def residual (r v : Nat) : Nat := v - exponent r v * multiplicity r v

/-- Characterization by consecutive multiples, including equality on the right. -/
theorem ceiling {v : Nat} (r : Nat) (hv : 1 ≤ v) :
    (multiplicity r v - 1) * (r + 1) < v ∧ v ≤ multiplicity r v * (r + 1) := by
  have h := Nat.div_add_mod (v - 1) (r + 1)
  have hm := Nat.mod_lt (v - 1) (show 0 < r + 1 by omega)
  unfold multiplicity
  rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (r+1)]
  omega

/-- Height, Lemma 7.1. The equality verifies that natural subtraction in
the residual is also valid as ordinary integer subtraction. -/
theorem integer {r v : Nat} (hr : 2 ≤ r) (hv : 1 ≤ v) :
    let t := multiplicity r v
    let e := exponent r v
    let h := residual r v
    1 ≤ e ∧ e ≤ r ∧ 1 ≤ t ∧ 0 ≤ h ∧ v = e*t + h ∧
      (r-1)*(v-1) ≤ (r+1)*((e-1)*t) := by
  let t := multiplicity r v
  let e := exponent r v
  have ht : 1 ≤ t := Nat.succ_pos _
  have ht' : t ≤ v := by
    have h := Nat.div_le_self (v-1) (r+1)
    unfold t multiplicity
    omega
  have hq : 1 ≤ v/t := (Nat.le_div_iff_mul_le ht).mpr (by simpa)
  have he : 1 ≤ e := Nat.le_min.mpr ⟨by omega, hq⟩
  have her : e ≤ r := Nat.min_le_left _ _
  have hev : e*t ≤ v := (Nat.le_div_iff_mul_le ht).mp (Nat.min_le_right _ _)
  have hlo : (t - 1)*(r + 1) < v := (ceiling r hv).1
  have hhi : v ≤ t*(r + 1) := (ceiling r hv).2
  refine ⟨he, her, ht, Nat.zero_le _, ?_, ?_⟩
  · exact (Nat.add_sub_of_le hev).symm
  · change (r-1)*(v-1) ≤ (r+1)*((e-1)*t)
    have hleft : (r-1)*(v-1)+2*(v-1) = (r+1)*(v-1) := by
      rw [← Nat.add_mul, show r-1+2 = r+1 by omega]
    have het : (e-1)*t+t = e*t := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel he]
    have hlo' : (t-1)*(r+1) ≤ v-1 := by omega
    by_cases h : v/t ≤ r
    · have heq : e = v/t := Nat.min_eq_right h
      have hv' : v < e*t+t := by
        rw [heq, Nat.mul_comm]
        have := Nat.div_add_mod v t
        have := Nat.mod_lt v ht
        omega
      have hbudget : v-1 ≤ (e-1)*t + 2*(t-1) := by omega
      have scaled := Nat.mul_le_mul_left (r+1) hbudget
      rw [Nat.mul_add, Nat.mul_left_comm (r+1) 2, Nat.mul_comm (r+1) (t-1)] at scaled
      omega
    · have heq : e = r := Nat.min_eq_left (show r ≤ v/t by omega)
      rw [heq]
      have hbudget : v-1 ≤ (r+1)*t := by rw [Nat.mul_comm]; omega
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left (r-1) hbudget

#print axioms ceiling
#print axioms integer
end WittABC.Excess
