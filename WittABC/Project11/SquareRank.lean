import WittABC.Project11.SquareRestore
import WittABC.Project11.SquareProfiles
import WittABC.Project11.SquareProduct

/-!
# H16 rank credit for the actual Witt square

Height, prop:fourpairs and prop:alt-square. We construct one column
for each rejected profile. Clearing the two-point denominators first
avoids any need to choose bases adapted to the two filtrations. The
result applies simultaneously at all energy cutoffs.
-/
noncomputable section
namespace WittABC.Project11.SquareH16
open OAI.NumberTheory.ABC.Witt MvPolynomial Finset ReflectionH16 WittABC.H16 Signed
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

theorem rank_at (p s N k : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K] [CharP K p]
    (hs : 46 < s) (ho : (2:K) ≠ 0) :
    RankAt p s N k K := by
  intro l
  have hp := (Fact.out (p := p.Prime)).pos
  let t := (2:K)⁻¹
  have ht : 2*t = 1 := mul_inv_cancel₀ ho
  let F := fun i : Bad p s N k l => restoreForm p hs i.val t i.property.1.1
  let G := fun i : Bad p s N k l => monomial (outputIndex p i.val) (1:K)
  let d := fun i : Bad p s N k l => ∑ j : Fin s, (i.val j).val • E p j.val
  let e := fun i : Bad p s N k l => ∑ j : Fin s, (i.val j).val • slotScore p j.val
  apply rank_at_level l (d := d) (e := e) (F := F) (G := G)
  · exact fun i => restore_level p hs i.val t i.property.1.1 i.property.2
  · intro i
    have hz : ∀ j : Fin s, j.val = 0 → (i.val j).val = 0 := by
      intro j hj
      rw [show j = 0 from Fin.ext hj]
      exact UniH16.base_zero _
    have hc := product_column univ (fun j : Fin s => j.val) (fun j => (i.val j).val) ht hp hz
    rw [sum_reflected p hs i.val] at hc
    change Column p (normalize p s K (restored p hs i.val t)) _ _ _ _
    rw [normalize_restored]
    exact hc
  · exact pivot_independent (fun i j h => Subtype.ext (output_injective hp hs h))

#print axioms rank_at

open WittABC.Height

/-- The exact H16 parameters. Only the lower bound on the prime is
needed here. The rank estimate also holds outside the credit interval. -/
theorem rank_h16 {p : ℕ} [Fact p.Prime] [NeZero rowH16.s] (hp : rowH16.r < p)
    (K : Type) [Field K] [CharP K p] (k : ℕ) :
    RankAt p rowH16.s (rowH16.N * p^(rowH16.s-1) / 3) k K := by
  apply rank_at _ _ _ _ _ (by decide +kernel)
  intro h
  have hd := (CharP.cast_eq_zero_iff K p 2).mp (by simpa only [Nat.cast_ofNat] using h)
  exact (not_le.mpr (lt_of_le_of_lt (by decide : 2 ≤ rowH16.r) hp))
    (Nat.le_of_dvd (by decide) hd)

#print axioms rank_h16
end WittABC.Project11.SquareH16
