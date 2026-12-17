import WittABC.Project11.SquareGraded

/-!
# Three ordered projections for the square test

Height, prop:fourpairs. The surviving terms after each projection
are all tied terms. The rank comparison works without choosing a
total monomial order refining the energy and the secondary score.
-/
noncomputable section
namespace WittABC.Project11.SquareH16
open OAI.NumberTheory.ABC.Witt MvPolynomial Finset ReflectionH16
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {K : Type} [Field K] {J : Type}

private theorem max_component {M : Type} [AddCommGroup M] [LinearOrder M]
    {w : ℕ → M} {d : J → M} {f g : J → MvPolynomial ℕ K}
    (hf : ∀ i, Cap w (d i) (f i))
    (hg : ∀ i, weightedHomogeneousComponent w (d i) (f i) = g i)
    (c : J → K) {U : Finset J} (hu : U.Nonempty) :
    ∃ (V : Finset J) (t : M), V.Nonempty ∧ V ⊆ U ∧ (∃ a ∈ U, t = d a) ∧
      Cap w t (∑ i ∈ U, c i • f i) ∧
      weightedHomogeneousComponent w t (∑ i ∈ U, c i • f i) = ∑ i ∈ V, c i • g i := by
  obtain ⟨a, ha, hmax⟩ := exists_max_image U d hu
  refine ⟨U.filter (fun i => d i = d a), d a, ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩,
    filter_subset _ _, ⟨a, ha, rfl⟩, ?_, ?_⟩
  · refine OnSupp.sum ?_
    intro i hi
    exact OnSupp.smul (show Cap w (d a) (f i) from
      fun m hm => (hf i m hm).trans (hmax i hi)) _
  · rw [map_sum, sum_filter]
    apply sum_congr rfl
    intro i hi
    rw [map_smul]
    split
    · next he => rw [← he, hg]
    · next he =>
      have hz : weightedHomogeneousComponent w (d a) (f i) = 0 :=
        weightedHomogeneousComponent_eq_zero' _ _ fun m hm =>
          ((hf i m hm).trans_lt (lt_of_le_of_ne (hmax i hi) he)).ne
      rw [hz, smul_zero]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Each column is bihomogeneous in the two input gradings. In the
positive-slot output grading it has a specified initial polynomial. -/
structure Column (p : ℕ) (f g : MvPolynomial ℕ K) (d : ℝ) (e : ℚ) (r : ℝ) : Prop where
  energy : IsWeightedHomogeneous (E p) f d
  score : IsWeightedHomogeneous (slotScore p) f e
  pivot : Initial (fun j : ℕ => (p:ℝ)^j) r (aeval (shear p X) f) g

/-- Independence of the reflected output pivots forces independence
for the actual Witt test modulo every allowed output support. -/
theorem no_cancellation [Fintype J] {d r : J → ℝ} {e : J → ℚ}
    {f g : J → MvPolynomial ℕ K} {b : ℝ}
    (hf : ∀ i, Column p (f i) (g i) (d i) (e i) (r i))
    (hg : LinearIndependent K g) (hr : ∀ i, b < r i) (c : J → K)
    (h : Deg (fun j : ℕ => (p:ℝ)^j) b
      (aeval (psi p : ℕ → MvPolynomial ℕ K) (∑ i, c i • f i))) :
    ∀ i, c i = 0 := by
  intro i
  by_contra hi
  let U := univ.filter (fun j => c j ≠ 0)
  have hU : U.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hsum : (∑ j ∈ U, c j • f j) = ∑ j, c j • f j := by
    apply sum_subset (filter_subset _ _)
    intro j hj hn
    have hz : c j = 0 := by_contra fun hne => hn (mem_filter.mpr ⟨hj,hne⟩)
    rw [hz, zero_smul]
  rw [← hsum] at h
  obtain ⟨V, D, hV, hVU, _, hD, hsumD⟩ := max_component (w := E p) (d := d) (f := f) (g := f)
    (fun j _ hm => ((hf j).energy (mem_support_iff.mp hm)).le)
    (fun j => weightedHomogeneousComponent_eq_self (hf j).energy) c hU
  obtain ⟨W, A, hW, hWV, _, hA, hsumA⟩ := max_component (w := slotScore p) (d := e) (f := f) (g := f)
    (fun j _ hm => ((hf j).score (mem_support_iff.mp hm)).le)
    (fun j => weightedHomogeneousComponent_eq_self (hf j).score) c hV
  rw [← hsumD] at hA
  have hs := square_grade_support (p := p) (d := D) (e := A) hD hA h
  rw [grade, hsumD, hsumA, map_sum] at hs
  simp only [map_smul] at hs
  obtain ⟨T, B, hT, hTW, ⟨j, _, rfl⟩, _, hp⟩ :=
    max_component (w := fun j : ℕ => (p:ℝ)^j) (d := r)
      (f := fun i => aeval (shear p X) (f i)) (g := g)
      (fun i => (hf i).pivot.cap) (fun i => (hf i).pivot.project) c hW
  have hz : ∑ a ∈ T, c a • g a = 0 := by
    rw [← hp]
    exact weightedHomogeneousComponent_eq_zero' _ _ fun m hm => ((hs m hm).trans_lt (hr j)).ne
  obtain ⟨a, ha⟩ := hT
  exact (mem_filter.mp (hVU (hWV (hTW ha)))).2
    (linearIndependent_iff'.mp hg T c hz a ha)

#print axioms no_cancellation
end WittABC.Project11.SquareH16
