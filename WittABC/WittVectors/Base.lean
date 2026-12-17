import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.Ring

/-! Truncated Witt arithmetic at an ordinary point.
The zeroth slot controls the elementary three-line auxiliary form.
The extension to higher slots requires the carry polynomials. -/
noncomputable section
namespace WittABC.Witt
variable {p s : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- The base coordinate at positive length, with Mathlib's Witt ring laws. -/
def base : TruncatedWittVector p (s+1) R →+* R where
  toFun x := x.coeff 0
  map_zero' := by simp
  map_one' := by
    change (1 : WittVector p R).coeff 0 = 1
    exact WittVector.one_coeff_zero p R
  map_add' x y := by
    obtain ⟨u, rfl⟩ := WittVector.truncate_surjective p (s+1) R x
    obtain ⟨v, rfl⟩ := WittVector.truncate_surjective p (s+1) R y
    rw [← map_add]
    simp only [WittVector.coeff_truncate, Fin.val_zero, WittVector.add_coeff_zero]
  map_mul' x y := by
    obtain ⟨u, rfl⟩ := WittVector.truncate_surjective p (s+1) R x
    obtain ⟨v, rfl⟩ := WittVector.truncate_surjective p (s+1) R y
    rw [← map_mul]
    simp only [WittVector.coeff_truncate, Fin.val_zero, WittVector.mul_coeff_zero]

abbrev Vec (p s : ℕ) (R : Type*) := TruncatedWittVector p (s+1) R

def threeLine (x y : Vec p s R) : R := base x * base y * base (x+y)

theorem ordinary [IsDomain R] (x y : Vec p s R) :
    threeLine x y ≠ 0 ↔ base x ≠ 0 ∧ base y ≠ 0 ∧ base x + base y ≠ 0 := by
  simp [threeLine, and_assoc]

/-- In the sum chart the moving variable is z, and x = z-y. -/
theorem sumChart (z y : Vec p s R) :
    threeLine (z-y) y = (base z - base y) * base y * base z := by
  simp [threeLine]

theorem firstPower (g y : Vec p s R) (h : ℕ) :
    base g ^ h ∣ threeLine (g^h) y := by
  simp only [threeLine, map_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem sumPower (g y : Vec p s R) (h : ℕ) :
    base g ^ h ∣ threeLine (g^h-y) y := by
  rw [sumChart, map_pow]
  exact dvd_mul_left _ _

#print axioms ordinary
#print axioms sumChart
#print axioms firstPower
#print axioms sumPower
end WittABC.Witt
