import WittABC.Project11.SignedH16
import WittABC.Project11.UnivariateH16
import WittABC.Project11.ReflectionH16

/-! Height §6. The order test on reflected monomials is a strict inequality.
Pass from a dimension inequality at each cutoff to the weighted rank credit.
This file does not assume a positive signed dimension or the existence of a form. -/
noncomputable section
namespace WittABC.Project11.Signed
open WittABC.H16 Finset Real
open scoped Classical

variable {p s N k : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
set_option maxHeartbeats 800000

def entry (u : Profile s k) (i : ℕ) := if h : i < s then (u ⟨i,h⟩).val else 0

def reflected (p : ℕ) (u : Profile s k) : ℝ :=
  heightWeight p u + ∑ i ∈ ReflectionH16.indices, (p:ℝ)^(2*i) *
    ((entry u (2*i):ℝ) - ((entry u i / (2*p^i) : ℕ):ℝ))

def rejected (p N : ℕ) (u : Profile s k) : Prop :=
  heightWeight p u ≤ k ∧ 2*(k:ℝ) - test s N 0 0 2 < reflected p u

def mass (p s N k : ℕ) [NeZero s] : ℝ :=
  (∑ u : Profile s k, if rejected p N u then
    exp (-1/bed s N)^(profileEnergy p u) else 0) / partition p s (bed s N)

/-- Rank comparison still needed at each cutoff, before any exponential law. -/
def RankAt (p s N k : ℕ) [NeZero s] [Fact p.Prime] (K : Type) [Field K] : Prop :=
  ∀ l : ℕ, (∑ u : Profile s k, if rejected p N u ∧ profileEnergy p u < l then (1:ℝ) else 0)
    ≤ levelBlock p s N K none k l - levelBlock p s N K (some 0) k l

theorem reflected_credit (hb : 0 < bed s N) (h : RankAt p s N k K) :
    mass p s N k ≤ block p s N K none k - block p s N K (some 0) k := by
  let q := exp (-1/bed s N)
  have hq : 0 ≤ q := (exp_pos _).le
  have hq' : q ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hb.le)
  let f (l : ℕ) := ∑ u : Profile s k,
    if rejected p N u ∧ profileEnergy p u < l then (1:ℝ) else 0
  let g (l : ℕ) := levelBlock p s N K none k l - levelBlock p s N K (some 0) k l
  have hz : f 0 = g 0 := by simp [f,g,block_zero]
  unfold block mass
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (partition_pos hb).le
  have hfg := bracket_mono hq hq' hz h (s*k+1)
  apply le_trans _ (le_trans hfg _)
  · unfold f
    rw [bracket_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro u _
    by_cases hbad : rejected p N u
    · simp only [hbad, true_and, ite_true]
      rw [bracket_jump _ _ (Nat.lt_succ_of_le (UniH16.energy_le hbad.1)), mul_one]
    · simp [hbad, bracket]
  · unfold rawBlock bracket g q
    rw [← sum_sub_distrib]
    apply le_of_eq
    apply sum_congr rfl
    intro l _
    ring

/-- The scalar estimates are stated exclusively for sums of real numbers.
No polynomial spaces or ranks occur in them. -/
structure Scalar (p s N : ℕ) [NeZero s] (R : ℝ) : Prop where
  shape : ∀ k ≤ N, Shape R s (centre s N k)
  cap : ∀ k ≤ N, distribution p s k (bed s N) k ≤ upper s (centre s N k)
  base : ∀ k ≤ N, dir s N 0 1 ≤ k → A (centre s N k) ≤ distribution p s k (bed s N) k
  rows : ∀ k ≤ N, ∀ j, dir s N 0 j ≤ k → cost p s N k j ≤ loss j (centre s N k)
  square : ∀ k ≤ N, 0.968 < centre s N k → gain R (centre s N k) ≤ mass p s N k

theorem from_rank {R : ℝ} (hb : 0 < bed s N) (h : Scalar p s N R)
    (hr : ∀ k ≤ N, 0.968 < centre s N k → RankAt p s N k K) :
    Marginal p s N K R := by
  refine ⟨h.shape, ?_, ?_, h.rows, ?_⟩
  · intro k hk
    rw [block, univariate_h16]
    exact h.cap k hk
  · intro k hk hv
    rw [block, univariate_h16]
    exact h.base k hk hv
  · intro k hk hv
    exact (h.square k hk hv).trans (reflected_credit hb (hr k hk hv))

#print axioms reflected_credit
#print axioms from_rank
end WittABC.Project11.Signed
