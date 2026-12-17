import WittABC.TensorTransfer.T2Design

/-!
# Joint recovery budget for the rectangles and the focus
Transport §12. A single prime and the same size exponent suffice for
all choices of active channels including the empty choice.
-/
namespace WittABC.TensorTransfer

theorem recovery_size {n N B V D H p s m : ℕ}
    (hp : 1 ≤ p) (hB : B ≤ V) (hV : V ≤ p^(s*m))
    (hrect : N*D^(2*n) ≤ p) (hfocus : H ≤ p) :
    (∀ h : ℕ, h ≤ n → N*D^(2*n)*(B*V)^h ≤ p^(1+2*n*s*m)) ∧
      H*(B^n)^2 ≤ p^(1+2*n*s*m) := by
  have h1 := hB.trans hV
  have h2 (h : ℕ) (hh : h ≤ n) : (B*V)^h ≤ p^(2*n*s*m) := by
    calc
      _ ≤ (p^(s*m) * p^(s*m))^h := Nat.pow_le_pow_left (Nat.mul_le_mul h1 hV) _
      _ = p^(2*h*s*m) := by rw [← pow_add, ← pow_mul]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right hp (by gcongr)
  rw [pow_add, pow_one]
  constructor
  · exact fun h hh => Nat.mul_le_mul hrect (h2 h hh)
  · refine Nat.mul_le_mul hfocus ?_
    rw [← pow_mul, mul_comm n, pow_mul, sq]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hB) n).trans (h2 n le_rfl)

#print axioms recovery_size
end WittABC.TensorTransfer
