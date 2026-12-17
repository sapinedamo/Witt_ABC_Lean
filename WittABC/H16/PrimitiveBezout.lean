import WittABC.H16.PrimitiveDefs
import WittABC.ABC.Ordered
import Mathlib.Tactic.FinCases

namespace WittABC.H16

theorem boundedBezout (t : WittABC.Upstream.Ordered) :
    ∃ v : Fin 2 → ℤ, (t.a:ℤ)*v 0+t.b*v 1=1 ∧ ∀ i, |(v i : ℝ)| ≤ t.c := by
  obtain ⟨r,s,hrs⟩ := t.cop.isCoprime
  let a : ℤ := t.a
  let b : ℤ := t.b
  have ha : 0 < a := by unfold a; exact_mod_cast t.apos
  have hb : 0 < b := by unfold b; exact_mod_cast t.bpos
  let x := r % b
  let y := s + (r / b)*a
  have hx : 0 ≤ x := Int.emod_nonneg _ hb.ne'
  have hu : x < b := Int.emod_lt_of_pos _ hb
  have he : a*x + b*y = 1 := by
    change r*a + s*b = 1 at hrs
    unfold x y
    linear_combination hrs + a * (Int.emod_add_mul_ediv r b)
  have hy : |y| ≤ a+1 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg ha.le hx,mul_lt_mul_of_pos_left hu ha]
  refine ⟨![x,y],he,?_⟩
  intro i
  rw [← t.add]
  fin_cases i
  · change |(x : ℝ)| ≤ _
    exact_mod_cast (show |x| ≤ a+b by rw [abs_of_nonneg hx]; omega)
  · change |(y : ℝ)| ≤ _
    exact_mod_cast (show |y| ≤ a+b by omega)

#print axioms boundedBezout
end WittABC.H16