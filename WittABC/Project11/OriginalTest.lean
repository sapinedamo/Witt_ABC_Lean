import WittABC.Project11.Harmonic
import WittABC.Project11.Width
import WittABC.ExplicitConstants.Height

/-! Project 11, readable edition 91ea0fd9, AuxiliaryBinaryForms/DisjointUnion.
The following two definitions are from the upstream source. See Vendor/Project11.
The obstruction concerns this sufficient cardinality condition only. -/
noncomputable section
namespace Arithmetic.ChartVanishingPolynomial

def expLog_2 (m D i : ℕ) (T : ℝ) : ℝ := m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)
def ParWidthFactorialBoundTestData (q m D i N : ℕ) (T : ℝ) : Prop :=
  q * (D + i : ℝ) + q * expLog_2 m D i T ≤ N + (q - 2 : ℝ) * (T * (harmonic m : ℝ) - 2)

end Arithmetic.ChartVanishingPolynomial

namespace WittABC.Project11
open Real Height Arithmetic.ChartVanishingPolynomial

private theorem failed_test {m d N i : ℕ} {T : ℝ}
    (hm : 32 ≤ m) (hmax : m ≤ 2^152) (hN : 10000*N ≤ 20238*d)
    (hi : 1 ≤ i) (hT : 0 < T) :
    ¬ ParWidthFactorialBoundTestData 3 m d i N T := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hi' : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hn : 10000*(N:ℝ) ≤ 20238*d := by exact_mod_cast hN
  have ⟨hh,hl⟩ := harmonic_bound m hm hmax
  have hstrict : (harmonic m : ℝ) < 3.11 + 0.9762*log m := by linarith
  have w := mul_le_mul_of_nonneg_left
    (width_lower (log m - (d:ℝ)/T) (i/T) (by positivity)) hT.le
  rw [sub_eq_add_neg, exp_add, exp_log hm', ← neg_div, ← neg_div] at w
  have hz : 0 ≤ (m:ℝ) * exp (-(d:ℝ)/T) * (T/i) := by positivity
  have wd : T * (-(d:ℝ)/T) = -(d:ℝ) := by field_simp
  have wi : T * ((i:ℝ)/T) = i := by field_simp
  intro h
  unfold ParWidthFactorialBoundTestData expLog_2 at h
  push_cast at h
  linarith only [h, hn, hz, w, wd, wi, mul_lt_mul_of_pos_left hstrict hT]

/-- No choice of the two free positive parameters makes the original
Project 11 width test pass at the paper's H16 data. -/
theorem original_test_fails {i : ℕ} {T : ℝ} (hi : 1 ≤ i) (hT : 0 < T) :
    ¬ ParWidthFactorialBoundTestData 3 (rowH16.s-1) rowH16.d i rowH16.N T :=
  failed_test (by decide +kernel) (by decide +kernel) (by decide +kernel) hi hT

#print axioms original_test_fails
end WittABC.Project11
