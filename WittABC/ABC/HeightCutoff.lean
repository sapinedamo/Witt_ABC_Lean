import WittABC.ExcessMultiplicities.Selection
import WittABC.ABC.Ordered
import WittABC.Applications.Fullness

/-! Height §9 at j = 42. Eliminate the radical branch even at equality
and transport the ordered exclusion to arbitrary positive coprime sums. -/
namespace WittABC.Excess
open Height Upstream Real

theorem strictMaximum {t : Triple} {u : ℝ} (hd : t.deficit (1/42))
    (h : (t.c : ℝ) < max u ((t.rad : ℝ) ^ (42/41 : ℝ))) : (t.c : ℝ) < u := by
  rcases lt_max_iff.mp h with h|h
  · exact h
  · rw [← log_lt_log_iff t.c_pos (rpow_pos_of_pos t.rad_pos _), log_rpow t.rad_pos] at h
    unfold Triple.deficit Triple.W Triple.H at hd
    linarith

/-- The arithmetic exclusion is needed only for ordered sums above B. -/
def ExclusionH16 (k κ : ℕ) (B : ℝ) : Prop :=
  ∀ t : Triple, t.a ≤ t.b → B ≤ t.H →
    ¬ ReducedRows t rowH16.r rowH16.deleted rowH16.d rowH16.s k rowH16.N κ

theorem cutoff525495 {k κ : ℕ} (hk : 4 ≤ k) {B : ℝ} (hb : 2 ≤ B)
    (hcost : B ≤ (2 : ℝ)^(rowH16.J rowH16.deleted)) (excl : ExclusionH16 k κ B)
    (t : Triple) (hd : t.rad ^ 42 ≤ t.c ^ 41) : (t.c : ℝ) < tower 3 525.495 := by
  refine (cutoff_iff (1/42) (tower 3 525.495)).mp ?_ t (t.integer42.mpr hd)
  intro z hz
  exact strictMaximum (t := forget z) hz
    (height525495 (forget z) z.ab hk hb hcost (excl _ z.ab))

theorem fullTriple525495 {k κ : ℕ} (hk : 4 ≤ k) {B : ℝ} (hb : 2 ≤ B)
    (hcost : B ≤ (2 : ℝ)^(rowH16.J rowH16.deleted)) (excl : ExclusionH16 k κ B)
    (t : Triple) {u v w : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 2 ≤ w)
    (h : (1:ℝ)/u + 1/v + 1/w < 1)
    (ha : Campana.Full u t.a) (hb' : Campana.Full v t.b) (hc : Campana.Full w t.c) :
    (t.c : ℝ) < tower 3 525.495 :=
  cutoff525495 hk hb hcost excl t
    (t.integer42.mp (Campana.hyperbolicSaving t hu hv hw h ha hb' hc))

#print axioms strictMaximum
#print axioms cutoff525495
#print axioms fullTriple525495
end WittABC.Excess
