import WittABC.Project11.RankH16
import WittABC.Project11.InitialH16
import WittABC.Project11.TwoPointH16

/-! Height §§6 and 9.2. Boundary of the proof at the exact H16 mesh.
The hypotheses separate two algebraic dimension assertions from scalar
estimates. None of the hypotheses quantifies over nonzero forms. -/
noncomputable section
namespace WittABC.Project11.Signed
open ArithmeticProofFramework.ResidueGeometry Arithmetic.WittCoordinateVanishing
open WittABC.Height WittABC.H16 InitialH16 Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- A purely numerical comparison, independent of fields or matrix ranks. -/
def Enclosures (p s N : ℕ) [NeZero s] : Prop :=
  ∃ x y z R Z' : ℝ, 1.294900091 ≤ x ∧ -0.041574926 ≤ y ∧ z ≤ 1.253619191 ∧
    0.051671914 ≤ R ∧ 0.004314192 ≤ Z' ∧ Scalar p s N R ∧
    x+y-z+squareCredit R Z' - comparisonLoss s (bed s N) ≤
      (∑ k ∈ range (N+1), floorAt R s (centre s N k)) / bed s N

abbrev degree (p : ℕ) := rowH16.N * p^(rowH16.s-1)
abbrev Required (p : ℕ) :=
  rowH16.r < p ∧ factorialInProof_5 2 (rowH16.s-1) rowH16.N < p

/-- The two missing filtered-dimension comparisons and scalar estimates
suffice with the original costs of §9.2. -/
theorem sharpForms_of_comparisons
    (chart : ∀ (p : ℕ) [Fact p.Prime], Required p →
      letI : NeZero rowH16.s := ⟨by decide +kernel⟩
      ∀ i, adapted (charts p rowH16.s (PrimeFieldClosure p)) (degree p / 3) i)
    (rank : ∀ (p : ℕ) [Fact p.Prime], Required p →
      letI : NeZero rowH16.s := ⟨by decide +kernel⟩
      ∀ k ≤ degree p / 3, 0.968 < centre rowH16.s (degree p / 3) k →
        RankAt p rowH16.s (degree p / 3) k (PrimeFieldClosure p))
    (numeric : ∀ (p : ℕ) [Fact p.Prime], Required p →
      letI : NeZero rowH16.s := ⟨by decide +kernel⟩
      Enclosures p rowH16.s (degree p / 3)) :
    SharpForms rowH16.r (rowH16.s-1) rowH16.d rowH16.N := by
  let _ : NeZero rowH16.s := ⟨by decide +kernel⟩
  apply sharpForms_of_estimated
  intro p inst hr hk
  have hp : Required p := ⟨hr,hk⟩
  obtain ⟨x,y,z,R,Z',hx,hy,hz,hR,hZ,hsc,hsum⟩ := numeric p hp
  have hb : 0 < bed rowH16.s (degree p / 3) := (mesh_losses hr).2.1
  have hm := from_rank hb hsc (rank p hp)
  exact estimated_h16 _ hr (chart p hp) hx hy hz hR hZ
    (hsum.trans (sum_bound (by decide +kernel) hb hm))

#print axioms sharpForms_of_comparisons
end WittABC.Project11.Signed
