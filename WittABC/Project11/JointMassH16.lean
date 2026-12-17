import WittABC.Project11.JointBoxH16
import WittABC.Project11.JointOrderH16
import WittABC.Project11.JointRoundMass
import WittABC.Project11.ShapeH16

/-! Height §6. The continuous joint event is covered by exactly the rejected
profile boxes needed in the rank inequality, with an explicit rounding reserve. -/
noncomputable section
namespace WittABC.Project11.Joint
open Finset Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open MeasureTheory WittABC.Project11.Moment
open scoped ENNReal

open scoped Classical
open WittABC.H16 WittABC.Height Signed JointRound

theorem compare {p s N : ℕ} [Fact p.Prime] [NeZero s] (k : ℕ)
    (hs : 47 ≤ s) (hb : 0 < bed s N) (hl : (N:ℝ)/bed s N = 2*(log s + 2.754))
    (hm : 2*(∑ i ∈ Ico 1 s, width p (bed s N) i) < 1/10^14) :
    value s (1.1751 + centre s N k + 0.00000000000001) ≤ ENNReal.ofReal (mass p s N k) := by
  let x := Moment.shift + log s
  let d := 1.1751 + centre s N k + 0.00000000000001
  have he : x+d = k/bed s N := by
    unfold x d Moment.shift centre
    rw [sub_div,div_right_comm (N:ℝ),hl]
    ring
  let T := univ.filter (rejected (k := k) (s := s) p N)
  let lo := left (k := k) (s := s) p (bed s N)
  let hi := fun u i => lo u i + width p (bed s N) i
  have hs' : slots (order s) = Ico 1 s := all_slots hs
  have hcov : Covered (order s) T lo hi x d := by
    unfold Covered
    rw [hs']
    intro z hz hu hv
    rw [he] at hu
    rw [sum_slope hs, show x+2*d = k/bed s N + 1.1751 + centre s N k + 1/10^14 by
      rw [show x+2*d = x+d+d by ring, he]; unfold d; ring] at hv
    have hev : JointRound.Event s N k z := ⟨hu,hv⟩
    obtain ⟨u,hh⟩ := cover (p := p) hb hev hz
    exact ⟨u, mem_filter.mpr ⟨mem_univ u, reject_of_box hs hb hm hev hh⟩, hh⟩
  have hab (u i) : lo u i ≤ hi u i := le_add_of_nonneg_right (by unfold width; positivity)
  rw [← run_eq, ← mass_ennreal p k hb]
  refine le_trans (boxes (valid s) (unique hs) hab hcov) (le_of_eq ?_)
  rw [hs']
  refine sum_congr rfl fun u _ => ?_
  rw [← ENNReal.ofReal_prod_of_nonneg]
  · rfl
  intro i _
  unfold prob
  exact sub_nonneg.mpr (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hab u i) (by simp)))

theorem scalar {p : ℕ} [Fact p.Prime] [NeZero rowH16.s] (hr : rowH16.r < p) :
    Scalar p rowH16.s (rowH16.N * p^(rowH16.s-1) / 3) 0.051671914 := by
  apply ShapeH16.scalar hr le_rfl
  intro k _ hv
  have hs : 10^10 ≤ rowH16.s := by decide +kernel
  have hb : 0 < bed rowH16.s (rowH16.N * p^(rowH16.s-1) / 3) := (mesh_losses hr).2.1
  have hp : 0 ≤ mass p rowH16.s (rowH16.N * p^(rowH16.s-1) / 3) k := by
    unfold mass
    apply div_nonneg _ (partition_pos hb).le
    exact sum_nonneg fun u _ => by split <;> positivity
  apply (ENNReal.ofReal_le_ofReal_iff hp).mp
  exact (credit hs hv).trans (compare k (le_trans (by decide) hs) hb
    (mesh_losses hr).2.2.1 (mesh hr))

#print axioms compare
#print axioms scalar
end WittABC.Project11.Joint
