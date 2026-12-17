import Std

/-!
The finite-height integer certificates in Height, thm:finite, j = 42.
The published chain of bit-size upper bounds is evaluated directly.
Neither the arithmetic vanishing theorem nor binary elimination is inferred.
-/
namespace WittABC.Height

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000

/-- Binary length, positive inputs only in the certificates. -/
def bits (x : Nat) := if x = 0 then 0 else x.log2 + 1

theorem bits_spec (x : Nat) (hx : x ≠ 0) :
    2^(bits x - 1) ≤ x ∧ x < 2^bits x := by
  simp only [bits, ite_eq_right hx, Nat.add_sub_cancel]
  exact (Nat.log2_eq_iff hx).mp rfl

/-- The deletion count D changes C, while k still uses the original r. -/
def cost (s r N D : Nat) : Nat :=
  let m := s - 1
  let bκ := bits (2*s+2) + bits N + 2*m*(bits (2*m) + bits (N+1))
  let bk := 2 + max (max (3*bits (r+2) + bits (N+1)) (bκ+2)) 1
  let C := 70*(3*(r-D)+5)
  let bX := 11 + 8*bk
  let bU := 20*bX
  let bR := (22*C*s+40)*bX
  let z := 2*(bits (6*C*s)).sqrt+3
  let bA := 2 + C*(bits s+1)*s^2*z^2 + C*s*(7+3*bits s+2*bits z+4*bits (C*s)+4*bU)
  let bM := bR + 1 + 2*bA
  let c₀ := (84*s + 94 + max s 2000)*530
  let bL := c₀*(200*(7+3*bM) + 200*s^2)
  let bF := bL + 1 + bR
  2*(14+8*bk+bF+1)+1

/-- e is 10⁷ times the power loss ρ, w is 10¹⁰ times the lower bound L₀. -/
structure Row where
  u : Nat
  r : Nat
  M : Nat
  w : Nat
  e : Nat
  deleted : Nat

def rowIII : Row := ⟨17604151,54653,112863204,1081064843961,12679200,12426⟩
def rowF : Row := ⟨16777212,56972,134217726,1081123712066,12681500,12954⟩
def rowH : Row := ⟨16777210,56928,134217726,1081123710874,12681471,12944⟩
def rowH16 : Row := ⟨16777169,56886,134217726,1081123686436,12681443,12934⟩

def Row.s (x : Row) := x.u * 2^128
def Row.N (x : Row) := x.M * x.s^2
def Row.d (x : Row) := x.N * (x.w - 1000*x.e) / (2*x.w)
def Row.J (x : Row) (D : Nat) := cost x.s x.r x.N D

/-- Corollary cor:thin-short, with a single floor after addition. -/
def short (r : Nat) : Nat :=
  let n := r/2 - 1
  let u := min n ((r+1)/4)
  1 + (2*u*(u+1)+(n-u)*(r+1))/(2*(r+1))

def mesh (x : Row) : Prop :=
  x.w > 1000*x.e ∧ x.e > 10740000 ∧ x.w < 110*10^10 ∧ x.s ≥ 10^10 ∧
  2^151 < x.s ∧ x.s < 2^153 ∧ x.M % 3 = 0 ∧ 24*x.s*110*10^6 < x.N ∧
  1 ≤ x.d ∧ 2*x.d < x.N ∧ 2*x.w*(x.d+1) ≤ x.N*(x.w-10740000000) ∧
  42*(x.r+1)*(x.N+12*x.s^2+1) ≤ 85*(x.r-1)*x.d ∧
  3*bits (x.r+2) + bits (x.N+1) < 2*(x.s-1) ∧
  0 < short x.r ∧ short x.r ≤ x.deleted ∧ x.deleted < x.r

theorem mesh42 : mesh rowIII ∧ mesh rowF ∧ mesh rowH ∧ mesh rowH16 := by
  unfold mesh
  decide +kernel

/-- Exact inequalities for the H16 full-deletion column, v=525495. -/
theorem finiteH16 :
    rowH16.r - rowH16.deleted = 43952 ∧
    70*(3*(rowH16.r - rowH16.deleted)+5) = 9230270 ∧
    2^525494 < (rowH16.J rowH16.deleted + 1)^1000 ∧
    (rowH16.J rowH16.deleted + 1)^1000 < 2^525495 := by decide +kernel

/-- Each cell is the *least* integer v giving the strict upper inequality. -/
def bounds (x : Row) (full reduced thin : Nat) : Prop :=
  2^(full-1) < (x.J 0 + 1)^1000 ∧ (x.J 0 + 1)^1000 < 2^full ∧
  2^(reduced-1) < (x.J (short x.r) + 1)^1000 ∧ (x.J (short x.r) + 1)^1000 < 2^reduced ∧
  2^(thin-1) < (x.J x.deleted + 1)^1000 ∧ (x.J x.deleted + 1)^1000 < 2^thin

theorem finiteTable :
    bounds rowIII 526022 525722 525650 ∧ bounds rowF 525869 525570 525497 ∧
    bounds rowH 525868 525569 525496 ∧ bounds rowH16 525867 525568 525495 := by
  unfold bounds
  decide +kernel

/-- Intermediate estimates used in the same-deficit comparison. -/
theorem baselines :
    let h := 4*42 - 42/11 - 2
    let s := 2^h + 1
    let E := 2^54 * 42^2 * (42+300) * s^3
    let J₀ := cost s (600*42) (40*s^2*(20*(2*h+5)+77)) 0
    let J₁ := cost (2^152) 95000 ((2^152)^6) 0
    let s₂ := 1073*2^142
    let J₂ := cost s₂ 81250 (2^28*s₂^2) 0
    h = 163 ∧ bits E = 563 ∧ 2^56220 < (E+1)^100 ∧ (E+1)^100 < 2^56221 ∧
    2^55777 < (J₀+1)^100 ∧ (J₀+1)^100 < 2^55778 ∧ J₁+1 < 2^528 ∧
    (J₂+1)^5 < 2^2633 ∧ (J₂+1)^1000 < 2^526593 := by decide +kernel

#print axioms finiteTable
#print axioms baselines
#print axioms bits_spec
#print axioms mesh42
#print axioms finiteH16

end WittABC.Height
