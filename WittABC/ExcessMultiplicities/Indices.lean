import WittABC.ExcessMultiplicities.Reduced

/-! Height, Lemma 8.1. Delete exactly d of the marked positions.
Every moved factor lands at 1 or at an unmarked position, even when
the number of marks exceeds d and some marked positions remain. -/

namespace WittABC.Excess
open Finset

theorem chooseIndices {r d : ℕ} (hr : 2 ≤ r) (hd : d+1 ≤ r)
    (m : ℕ → ℕ) (hb : ∀ i < r+1, m i ≤ 1)
    (ha : ∀ i, i+1 < r+1 → m i + m (i+1) ≤ 1)
    (h0 : m 0 = 0) (h1 : m 1 = 0)
    (hc : d ≤ ∑ i ∈ range (r+1), m i) :
    ∃ E : Finset ℕ, E ⊆ Icc 2 r ∧ E.card = r-(d+1) ∧
      ∀ e ∈ Icc 1 r, e-m e ≤ e ∧ (e-m e = 1 ∨ e-m e ∈ E) := by
  let marked := (range (r+1)).filter (fun i => m i = 1)
  have enough : d ≤ marked.card := by
    refine hc.trans ?_
    unfold marked
    rw [card_eq_sum_ones, sum_filter]
    refine sum_le_sum fun i hi => ?_
    have h := hb i (mem_range.mp hi)
    split <;> omega
  obtain ⟨D, hD, hcard⟩ := exists_subset_card_eq enough
  have inside : D ⊆ Icc 2 r := by
    intro i hi
    obtain ⟨hir, hm⟩ := mem_filter.mp (hD hi)
    have hne0 : i ≠ 0 := fun h => by rw [h, h0] at hm; contradiction
    have hne1 : i ≠ 1 := fun h => by rw [h, h1] at hm; contradiction
    exact mem_Icc.mpr (by have := mem_range.mp hir; omega)
  refine ⟨Icc 2 r \ D, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset inside, Nat.card_Icc, hcard]
    rw [← Nat.sub_add_cancel hr] at hd ⊢
    omega
  · intro e he
    obtain ⟨he1, her⟩ := mem_Icc.mp he
    have he' := hb e (by omega)
    refine ⟨Nat.sub_le _ _, ?_⟩
    by_cases h : e - m e = 1
    · exact Or.inl h
    have hlow : 2 ≤ e - m e := by
      by_cases eq : e = 1
      · rw [eq, h1] at h
        contradiction
      omega
    refine Or.inr (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hlow, by omega⟩, ?_⟩)
    intro hmem
    have hm := (mem_filter.mp (hD hmem)).2
    by_cases hz : m e = 0
    · rw [hz, Nat.sub_zero, hz] at hm
      contradiction
    have hnext : e - m e + 1 = e := by omega
    have hadj := ha (e - m e) (by omega)
    rw [hnext] at hadj
    omega

#print axioms chooseIndices
end WittABC.Excess
