import WittABC.H16.FormsBlocks
import WittABC.Project11.MeshH16

/-!
S. Pineda Montoya, Height, Zenodo 3.0.0, prop:alt-square, cor:alt-mesh.
The credit uses the separately rounded kernel and exclusion integrals.
The chart decompositions, the integral bounds themselves and the comparison
with the discrete signed count remain explicit inputs.
-/
noncomputable section
namespace WittABC.Project11
open OAI.NumberTheory.ABC.Witt WittABC.Generic WittABC.Height WittABC.H16
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- The sixteen-pair kernel factor multiplied by the integral after exclusion. -/
def squareCredit (R Z' : ℝ) : ℝ :=
  (15548897 / 11534336) * (0.99999 * R - 0.000062) * Z'

/-- The two separate downward roundings still imply the printed credit. -/
theorem squareCredit_lower {R Z' : ℝ}
    (hR : 0.051671914 ≤ R) (hZ : 0.004314192 ≤ Z') :
    0.000300147 ≤ squareCredit R Z' := by
  refine le_trans (b := squareCredit 0.051671914 0.004314192) ?_ ?_
  · norm_num [squareCredit]
  unfold squareCredit
  apply mul_le_mul _ hZ (by norm_num)
  · exact mul_nonneg (by norm_num) (by linarith only [hR])
  · exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hR (by norm_num)) _) (by norm_num)

/-- Tail, finite central correction, small interval with positive H, and mesh. -/
def comparisonLoss (s : ℕ) (B : ℝ) : ℝ :=
  (0.432 + 0.13 * 0.027) / s + 0.004 * 0.003 * 0.001 + 100 / B

theorem comparisonLoss_lt {s : ℕ} {B : ℝ} (hs : 10^5 ≤ s)
    (hB : 100 / B ≤ (5/10^5)/(s:ℝ)) :
    comparisonLoss s B < 0.0000045 := by
  have hs' : (100000:ℝ) ≤ s := by exact_mod_cast hs
  unfold comparisonLoss
  apply lt_of_le_of_lt (add_le_add le_rfl hB)
  rw [add_right_comm, ← add_div]
  exact lt_of_le_of_lt
    (add_le_add_left (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs') _)
    (by norm_num)

set_option exponentiation.threshold 1024 in
/-- The weight needed by the cyclic product and energy tail. -/
theorem credit_degree {p : ℕ} [Fact p.Prime] :
    3*rowH16.s^6 ≤ rowH16.N*p^(rowH16.s-1) := by
  have hp : p.Prime := Fact.out
  exact (show 3*rowH16.s^6 ≤ 2^920 by decide +kernel).trans
    ((Nat.pow_le_pow_left hp.two_le _).trans
      ((Nat.pow_le_pow_right hp.pos (show 920 ≤ rowH16.s-1 by decide +kernel)).trans
        (Nat.le_mul_of_pos_left _ (show 0 < rowH16.N by decide +kernel))))

/-- Height §6, specialized to the weight in §9.2. The hypotheses on the five
integrals use the printed outward roundings. The count comparison uses the
square kernel and the actual mesh before the final numerical allowances. -/
theorem estimated_h16 {p : ℕ} [Fact p.Prime] [NeZero rowH16.s] {K : Type} [Field K]
    (Γ : Fin 3 → MatW p rowH16.s K) (hr : rowH16.r < p)
    (ha : ∀ i, adapted Γ (rowH16.N*p^(rowH16.s-1)/3) i)
    {x y z R Z' : ℝ} (hx : 1.294900091 ≤ x) (hy : -0.041574926 ≤ y)
    (hz : z ≤ 1.253619191) (hR : 0.051671914 ≤ R) (hZ : 0.004314192 ≤ Z')
    (h : let s := rowH16.s
         let D₀ := rowH16.N*p^(s-1)/3
         x+y-z+squareCredit R Z' - comparisonLoss s (bed s D₀) ≤
           lattice p s D₀ K / normalizer p s D₀) :
    estimated Γ (rowH16.N*p^(rowH16.s-1)) := by
  have hs : 10^5 ≤ rowH16.s := by decide +kernel
  obtain ⟨_, _, _, _, _, _, _, _, hm⟩ := mesh_losses hr
  refine estimated_of_lattice Γ hs credit_degree ha hx hy hz (squareCredit_lower hR hZ) ?_
  exact le_trans (sub_le_sub_left (comparisonLoss_lt hs hm).le _) h

#print axioms squareCredit_lower
#print axioms comparisonLoss_lt
#print axioms credit_degree
#print axioms estimated_h16
end WittABC.Project11
