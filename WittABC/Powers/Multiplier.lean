import WittABC.Jets.Weight
import OAI.NumberTheory.ABC.Vanishing.Stability

/-! Orders eq:fwd, Transport Appendix A. The independent multiplier cannot
be dropped indiscriminately. We use translation with zero increment for the
tame direction and specialize the multiplier to one for the converse. -/
noncomputable section
namespace WittABC.Powers
open MvPolynomial OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Count

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {R : Type} [CommRing R]

def gBase (i : Fin 3 × Fin s) : ℝ := if i = (0,0) then 1 else 0

/-- In order, the three independent Witt variables are G, Z, Y. -/
def multiplied (p : ℕ) [Fact p.Prime] (e : ℕ) (f : WP (Fin 2) s R) : WP (Fin 3) s R :=
  waeval (p := p) ![wx 0 ^ e * wx 1, wx 2] f

theorem specialize {e : ℕ} {d : ℝ} {f : WP (Fin 2) s R}
    (h : Low gBase d (multiplied p e f)) : Low xBase d (powX p e f) := by
  let z : Fin 3 → W p s (WP (Fin 2) s R) := ![wx 0, 1, wx 1]
  have hx : ∀ i : Fin 2 × Fin s, 0 ≤ xBase i := by
    intro i
    unfold xBase
    split <;> norm_num
  have hh : Low xBase d (waeval z (multiplied p e f)) := by
    refine Low.aeval h ?_
    intro i
    unfold gBase
    split
    · subst i
      change Low xBase 1 (X (0,0) : WP (Fin 2) s R)
      exact Low.X (by simp [xBase])
    · exact Low.any hx
  rw [multiplied, Vanishing.Stability.algHom_binary, map_mul, map_pow,
    map_waeval_wx, map_waeval_wx, map_waeval_wx] at hh
  change Low xBase d (waeval (p := p) ![wx 0 ^ e * 1, wx 1] f) at hh
  rwa [mul_one] at hh

theorem tame [CharP R p] {e : ℕ} (he : ¬ p ∣ e) (d : ℝ) (f : WP (Fin 2) s R) :
    Low gBase d (multiplied p e f) ↔ Low xBase d (powX p e f) := by
  refine ⟨specialize, fun h => ?_⟩
  have hw : ∀ i : Fin 3 × Fin s, 0 ≤ gBase i := by
    intro i
    unfold gBase
    split <;> norm_num
  have hG : Low gBase 1 (W.base (wx (p := p) (s := s) (R := R) (0 : Fin 3))) :=
    Low.X (by simp [gBase])
  have hΔ : WLow gBase ((s + e : ℕ) : ℝ) (0 : W p s (WP (Fin 3) s R)) := by
    intro j
    rw [W.slot_zero]
    exact Low.zero
  have h' := Vanishing.Stability.translation (Z := wx 1) (Y := wx 2)
    hw (k := s+e) (by omega) he h hG hΔ
  rw [add_zero] at h'
  exact h'

theorem realCriterion (p : ℕ) [Fact p.Prime] (e : ℕ) (d : ℝ) (f : WP (Fin 2) s R) :
    Low xBase d (powX p e f) ↔
    (X (0,0) : WP (Fin 2) s R)^⌈d⌉₊ ∣ powX p e f := by
  rw [← powerCriterion]
  have eq (m : Fin 2 × Fin s →₀ ℕ) : Finsupp.weight xBase m = (m (0,0) : ℝ) := by
    rw [Finsupp.weight_eq_sum]
    simp [xBase, nsmul_eq_mul]
  unfold Low
  simp only [eq, Nat.cast_le, Nat.ceil_le]

theorem tameCriterion [CharP R p] {e : ℕ} (he : ¬ p ∣ e) (d : ℝ) (f : WP (Fin 2) s R) :
    Low gBase d (multiplied p e f) ↔
    (X (0,0) : WP (Fin 2) s R)^⌈d⌉₊ ∣ powX p e f :=
  (tame he d f).trans (realCriterion p e d f)

#print axioms specialize
#print axioms tame
#print axioms realCriterion
#print axioms tameCriterion
end WittABC.Powers
