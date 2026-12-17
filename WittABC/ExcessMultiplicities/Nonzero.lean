import WittABC.ExcessMultiplicities.PrimeColumns
import Mathlib.Algebra.CharP.Lemmas

/-! Height §§7.2, 8.2. Evaluate the specialized certificate at the
actual integral point. The prime selected by the criterion avoids bc.
-/
noncomputable section
namespace WittABC.Excess.ReducedArray
open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry

variable {t : Triple} {r D : ℕ} (z : ReducedArray t r D)
variable {d m N κ p : ℕ} [Fact p.Prime]

private theorem base_image (K ι : Type) [Field K] (m p : ℕ) [Fact p.Prime]
    (y : ι → ℤ) (i : ι) :
    ev K (fun _ : ι => m+1) (wittVector_2 p K y)
      (grpOver p _ K (X i)) = (y i : K) ^ p ^ m := by
  have eq (a : ℤ) : (a : WittVector p K).coeff 0 = (a : K) :=
    map_intCast WittVector.constantCoeff a
  simp only [grpOver, aeval_X, aevalIdentity, WittVector.coeff_mk,
    dite_eq_left (Nat.succ_pos m), Nat.add_sub_cancel, map_pow, ev, wittVector_2]
  erw [MvPolynomial.aeval_X]
  exact congrArg (fun x : K => x ^ p ^ m) (eq (y i))

/-- Both factors stay nonzero after the same Frobenius power. -/
theorem nonzero (hp : ¬ (p:ℤ) ∣ (z.system d (m+1) N κ).avoid) :
    (z.system d (m+1) N κ).atPoint (m+1) p
      (grpOver p _ (PrimeFieldClosure p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^
        (2 * κ + 1))) ≠ 0 := by
  have hbc : (t.b : PrimeFieldClosure p) * t.c ≠ 0 := by
    have h := mt (CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p
      (z.system d (m+1) N κ).avoid).mp hp
    simpa [system] using h
  simp only [Project11.System.atPoint, map_pow, map_mul, map_add, base_image]
  simp only [system, point, input, Int.cast_natCast]
  change ((t.b : PrimeFieldClosure p) ^ p ^ m *
    ((t.a : PrimeFieldClosure p) ^ p ^ m + (t.b : PrimeFieldClosure p) ^ p ^ m)) ^
      (2 * κ + 1) ≠ 0
  rw [← add_pow_char_pow, ← Nat.cast_add, t.sum, ← mul_pow]
  exact pow_ne_zero _ (pow_ne_zero _ hbc)

#print axioms nonzero

end WittABC.Excess.ReducedArray
