import WittABC.Project11.SquareNormalize
import WittABC.Project11.SquarePivots

/-!
# Rank comparison at the actual energy cutoff
Height, prop:fourpairs and prop:alt-square. A family of restored
two-point products is tested in the quotient by the full power block.
-/
noncomputable section
namespace WittABC.Project11.SquareH16
open OAI.NumberTheory.ABC.Witt MvPolynomial Finset WittABC.H16 Signed Module
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {p s k N : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K] [CharP K p]

abbrev Bad (p s N k l : ℕ) [NeZero s] :=
  {u : Profile s k // rejected p N u ∧ profileEnergy p u < l}

private theorem quotient_dimension {V J : Type} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype J] (A B : Submodule K V) (hBA : B ≤ A)
    (f : J → V) (hin : ∀ i, f i ∈ A)
    (h : ∀ c : J → K, (∑ i, c i • f i) ∈ B → ∀ i, c i = 0) :
    Fintype.card J + finrank K B ≤ finrank K A := by
  let L := B.mkQ.comp A.subtype
  have he : (LinearMap.ker L).map A.subtype = B := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero B).mp hu
    intro hx
    exact ⟨⟨x,hBA hx⟩, (Submodule.Quotient.mk_eq_zero B).mpr hx, rfl⟩
  let v (i : J) : LinearMap.range L := ⟨L ⟨f i, hin i⟩, _, rfl⟩
  have hi : LinearIndependent K v := by
    apply LinearIndependent.of_comp (LinearMap.range L).subtype
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply h
    apply (Submodule.Quotient.mk_eq_zero B).mp
    change B.mkQ (∑ i, c i • f i) = 0
    rw [map_sum]
    simp only [map_smul]
    exact hc
  have hr := L.finrank_range_add_finrank_ker
  rw [← he, Submodule.finrank_map_subtype_eq]
  exact (Nat.add_le_add_right hi.fintype_card_le_finrank _).trans_eq hr

/-- The restored columns suffice even when all powers are imposed. -/
theorem rank_at_level (l : ℕ) {d : Bad p s N k l → ℝ} {e : Bad p s N k l → ℚ}
    {F : Bad p s N k l → forms p s k K}
    {G : Bad p s N k l → MvPolynomial ℕ K}
    (hin : ∀ i, F i ∈ univariate p s k K ⊓ filtration p s k K l)
    (hc : ∀ i, Column p (normalize p s K (F i).val) (G i) (d i) (e i) (reflected p i.val))
    (hg : LinearIndependent K G) :
    (∑ u : Profile s k, if rejected p N u ∧ profileEnergy p u < l then (1:ℝ) else 0) ≤
      levelBlock p s N K none k l - levelBlock p s N K (some 0) k l := by
  let A := univariate p s k K ⊓ filtration p s k K l
  let B := powerBlock p s N k K 0 ⊓ filtration p s k K l
  have hBA : B ≤ A := by
    refine inf_le_inf ?_ le_rfl
    unfold powerBlock
    split
    · exact bot_le
    · exact inf_le_left
  have hbound : Fintype.card (Bad p s N k l) + finrank K B ≤ finrank K A := by
    apply quotient_dimension A B hBA F hin
    intro c hmem
    have hout := power_output (show (∑ i, c i • F i) ∈ powerBlock p s N k K 0 from hmem.1)
    apply no_cancellation hc hg (fun i => i.property.1.2) c
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, action] at hout ⊢
    exact hout
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, le_sub_iff_add_le]
  change _ + (finrank K B : ℝ) ≤ (finrank K A : ℝ)
  rw [← Fintype.card_subtype]
  exact_mod_cast hbound

#print axioms rank_at_level
end WittABC.Project11.SquareH16
