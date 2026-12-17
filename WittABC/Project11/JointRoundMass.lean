import WittABC.Project11.JointRound
import Mathlib.MeasureTheory.Measure.Basic

/-!
Height §6. The exact finite sum of rectangle probabilities at the
H16 profile cutoff. No independence assumption is used for the cover.
-/
noncomputable section
namespace WittABC.Project11.JointRound
open Finset Real WittABC.H16 WittABC.Height WittABC.Project11.Signed MeasureTheory
open scoped Classical ENNReal
set_option maxHeartbeats 1300000

variable {p s N k : ℕ} [NeZero s]

theorem cover_sum [Fact p.Prime] {B : ℝ} (hb : 0 < B) {z : ℕ → ℝ}
    (hz : ∀ i ∈ Ico 1 s, 0 ≤ z i) (he : (∑ i ∈ Ico 1 s, z i) ≤ k/B) :
    ∃ u : Profile s k, Box p B u z := by
  have hp := (Fact.out (p := p.Prime)).pos
  have hw (i : ℕ) : 0 < width p B i := by unfold width; positivity
  have ht (i : ℕ) (hi : i ∈ Ico 1 s) : ⌊z i / width p B i⌋₊ ≤ s^2*k := by
    have hi' : z i ≤ k/B := (single_le_sum hz hi).trans he
    have hu : z i / width p B i ≤ (k:ℝ) := by
      rw [div_le_iff₀ (hw i), width, ← mul_div_assoc]
      exact hi'.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (by exact_mod_cast Nat.one_le_pow i _ hp)) hb.le)
    have hle : (⌊z i / width p B i⌋₊:ℝ) ≤ k :=
      (Nat.floor_le (div_nonneg (hz i hi) (hw i).le)).trans hu
    exact le_trans (by exact_mod_cast hle : ⌊z i / width p B i⌋₊ ≤ k)
      (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos s) _))
  let u : Profile s k := fun i =>
    ⟨if i = 0 then 0 else ⌊z i.val / width p B i.val⌋₊, by
      split
      · exact Nat.zero_lt_one
      · rename_i h
        exact Nat.lt_succ_of_le (ht _ (mem_Ico.mpr
          ⟨Nat.pos_of_ne_zero (fun e => h (Fin.ext e)),i.isLt⟩))⟩
  refine ⟨u, fun i hi => ?_⟩
  obtain ⟨ha,hb'⟩ := mem_Ico.mp hi
  have hn : (⟨i,hb'⟩ : Fin s) ≠ 0 := fun h => Nat.ne_of_gt ha (congrArg Fin.val h)
  have hu : entry u i = ⌊z i / width p B i⌋₊ := by
    rw [entry, dite_eq_left hb']
    simp only [u,ite_eq_right hn]
  rw [left,hu]
  refine ⟨(le_div_iff₀ (hw i)).mp (Nat.floor_le (div_nonneg (hz i hi) (hw i).le)), ?_⟩
  simpa only [add_mul,one_mul] using (div_lt_iff₀ (hw i)).mp
    (Nat.lt_floor_add_one (z i / width p B i))

theorem cover [Fact p.Prime] {z : ℕ → ℝ} (hb : 0 < bed s N)
    (he : Event s N k z) (hz : ∀ i ∈ Ico 1 s, 0 ≤ z i) :
    ∃ u : Profile s k, Box p (bed s N) u z := cover_sum hb hz he.1

def rectangle (p : ℕ) (B : ℝ) (u : Profile s k) : ℝ :=
  ∏ i ∈ Ico 1 s, (exp (-(i:ℝ)*left p B u i) -
    exp (-(i:ℝ)*(left p B u i+width p B i)))

private theorem factors (p : ℕ) (B : ℝ) (u : Profile s k) (i : ℕ) :
    exp (-(i:ℝ)*left p B u i) - exp (-(i:ℝ)*(left p B u i+width p B i)) =
    exp (-1/B)^(entry u i*(i*p^i)) * (1-exp (-((i:ℝ)*(p:ℝ)^i)/B)) := by
  rw [mul_add, exp_add, ← mul_one_sub, ← exp_nat_mul]
  unfold left width
  rw [show -(i:ℝ) * ((entry u i:ℝ) * ((p:ℝ)^i/B)) =
        ((entry u i * (i*p^i):ℕ):ℝ) * (-1/B) by push_cast; ring,
      show -(i:ℝ)*((p:ℝ)^i/B) = -((i:ℝ)*(p:ℝ)^i)/B by ring]

private theorem normal (p s : ℕ) [NeZero s] (B : ℝ) :
    (partition p s B)⁻¹ = ∏ i ∈ Ico 1 s, (1-exp (-((i:ℝ)*(p:ℝ)^i)/B)) := by
  unfold partition
  let f := fun i : ℕ => if i = 0 then 1 else (1-exp (-((i:ℝ)*(p:ℝ)^i)/B))⁻¹
  change (∏ i : Fin s, f i.val)⁻¹ = _
  rw [Fin.prod_univ_eq_prod_range f, ← prod_range_mul_prod_Ico f (NeZero.one_le : 1 ≤ s)]
  rw [prod_range_one, show f 0 = 1 by simp [f], one_mul, ← prod_inv_distrib]
  refine prod_congr rfl fun i hi => ?_
  simp [f, Nat.ne_of_gt (mem_Ico.mp hi).1]

theorem rectangle_eq (p : ℕ) (B : ℝ) (u : Profile s k) :
    rectangle p B u = exp (-1/B)^(profileEnergy p u) / partition p s B := by
  have h : profileEnergy p u = ∑ i ∈ Ico 1 s, entry u i*(i*p^i) := by
    rw [← slots_sum _ _ (by simp)]
    simp only [profileEnergy,entry_val]
  unfold rectangle
  simp_rw [factors]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, div_eq_mul_inv _ (partition p s B), normal, h]

theorem mass_eq (p N : ℕ) (s k : ℕ) [NeZero s] :
    mass p s N k =
      ∑ u ∈ univ.filter (rejected (k := k) (s := s) p N), rectangle p (bed s N) u := by
  rw [mass, ← sum_filter, div_eq_mul_inv, sum_mul]
  simp_rw [rectangle_eq, div_eq_mul_inv]

theorem rectangle_prod (p : ℕ) (B : ℝ) (u : Profile s k) :
    (∏ i ∈ Ico 1 s, (exp (-(i:ℝ)*left p B u i) -
      exp (-(i:ℝ)*(left p B u i+width p B i)))) =
    exp (-1/B)^(profileEnergy p u) / partition p s B := rectangle_eq p B u

theorem mass_ennreal (p : ℕ) [Fact p.Prime] {s N : ℕ} [NeZero s] (k : ℕ)
    (hb : 0 < bed s N) :
    (∑ u ∈ univ.filter (rejected (k := k) (s := s) p N),
      ENNReal.ofReal (rectangle p (bed s N) u)) = ENNReal.ofReal (mass p s N k) := by
  rw [mass_eq, ENNReal.ofReal_sum_of_nonneg]
  intro u _
  rw [rectangle_eq]
  exact div_nonneg (by positivity) (partition_pos hb).le

/-- The joint event is dominated by the finite sum of the indicators of
the rectangles contributing to the reflected rank, before integrating. -/
theorem event_bound [Fact p.Prime] (hs : 47 ≤ s) (hb : 0 < bed s N)
    (hm : 2*(∑ i ∈ Ico 1 s, width p (bed s N) i) < 1/10^14)
    (z : ℕ → ℝ) (hz : ∀ i ∈ Ico 1 s, 0 ≤ z i) :
    (if Event s N k z then (1:ℝ≥0∞) else 0) ≤
      ∑ u ∈ univ.filter (rejected (k := k) (s := s) p N),
        if Box p (bed s N) u z then 1 else 0 := by
  split
  · rename_i he
    obtain ⟨u,hu⟩ := cover (p := p) hb he hz
    have hr := reject_of_box hs hb hm he hu
    apply le_trans _ (single_le_sum (f := fun w : Profile s k =>
      if Box p (bed s N) w z then (1:ℝ≥0∞) else 0) (fun _ _ => zero_le)
      (mem_filter.mpr ⟨mem_univ u,hr⟩))
    simp [hu]
  · exact zero_le

#print axioms cover_sum
#print axioms cover
#print axioms rectangle_eq
#print axioms rectangle_prod
#print axioms mass_eq
#print axioms mass_ennreal
#print axioms event_bound
end WittABC.Project11.JointRound
