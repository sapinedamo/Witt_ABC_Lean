import Std
/- Isolated arithmetic implications after clearing denominators.
   No assertion concerning tensor geometry or the full ABC argument. -/
namespace WittABC.Margins
theorem activation (base d lhs u v fee overhead one : Int)
    (hd : 0 < d) (lo : base + 7*d ≤ lhs)
    (a : u ≤ base + d) (b : v ≤ base + d)
    (c : fee ≤ 2*d) (e : overhead ≤ 2*d) (o : one ≤ d)
    (hi : lhs ≤ fee + overhead + one + max u v) : False := by
  omega
theorem price_path (P : Nat → Int) (step : Int)
    (h : ∀ i, P i + step ≤ P (i+1)) (n : Nat) :
    P 0 + n * step ≤ P n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    have hb := h n
    omega
theorem gain (e x y z : Int) (hx : 0 < x) (he : 80*x ≤ e)
    (hy : 2048*y ≤ x) (hz : 2048*z ≤ y) :
    1000*x + 12000*z < 71*e - 1500*y - 500*x := by omega
theorem tail : (1000000000 : Nat) >
    8192 * (100000 + 2000 + 16667) := by decide
#print axioms activation
#print axioms price_path
#print axioms gain
#print axioms tail
end WittABC.Margins
