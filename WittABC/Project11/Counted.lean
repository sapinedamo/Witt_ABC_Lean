import WittABC.Project11.Application
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
Project 11, readable revision 91ea0fd9, ExplicitBoundsAssembly/ConstantH.lean.
Apply maxInProof_61 before the uniform enlargement in constantHInProof.
The two carrier types are from IntegerPointAtomBounds/MvPolynomial2.lean.
The combined export instantiates the predicate P with Arithmetic.E.PairwiseIsCoprimeCondition.
-/
noncomputable section
namespace WittABC.Project11
open Arithmetic

abbrev Criterion := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ],
    ℕ → ℕ → ℕ → ℕ → ℕ → Prop

abbrev Vars (ι φ : Type) (s : ℕ) := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)
abbrev Rels (κ φ : Type) (s : ℕ) := κ ⊕ (Fin s × φ) × Fin 2

def Reduction (P : Criterion) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ),
    Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k →
    0 < n → n ≤ k → s ≤ k →
    P (Vars ι φ s) (Rels κ φ s) φ n s (1000*k^8) J₀ Q →
    IntegerPrimeVanishingCriterion ι κ φ n s k (max J₀ ((10^4*k^8*(Q+1))^2)) (Q+1)

def Counted : Prop :=
  ∃ P : Criterion, RationalAbc.UniformCriterionBudget P pairBudget ∧ Reduction P

theorem assembleCounted (P : Criterion) (pairs : RationalAbc.UniformCriterionBudget P pairBudget)
    (reduce : Reduction P) : Counted := ⟨P,pairs,reduce⟩

theorem countCarriers {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {a s k : ℕ}
    (hi : Fintype.card ι ≤ a) (hr : Fintype.card κ ≤ a) (hc : Fintype.card φ ≤ a)
    (ha : 0 < a) (hak : a ≤ k) (hs : s ≤ k) :
    let b := a + 1 + 4*s*Fintype.card φ
    Fintype.card (Vars ι φ s) ≤ b ∧ Fintype.card (Rels κ φ s) ≤ b ∧
    Fintype.card φ ≤ b ∧ 0 < b ∧ b ≤ 1000*k^8 := by
  have hk : 1 ≤ k := ha.trans_le hak
  have hprod := Nat.mul_le_mul hs (hc.trans hak)
  have hk2 : k*k ≤ k^8 := (sq k).symm.trans_le (Nat.pow_le_pow_right hk (by decide))
  have := Nat.le_mul_self k
  simp only [Vars, Rels, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    Nat.mul_assoc 4 s, Nat.mul_comm (s*Fintype.card φ) 4, Nat.mul_comm (s*Fintype.card φ) 2]
  omega

theorem System.primeCounted {ι κ φ : Type} (d : System ι κ φ) (source : Counted)
    [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k a : ℕ} {J : ℝ} (hi : Fintype.card ι ≤ a) (hr : Fintype.card κ ≤ a)
    (hc : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hsk : s ≤ k)
    (hJ : (countedBudget (a + 1 + 4*s*Fintype.card φ) s n k : ℝ) ≤ J) (ok : d.Valid s k J) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p:ℤ) ∣ d.avoid ∧ k < p ∧
      ∀ F ∈ d.space n k s p, d.atPoint n p F = 0 := by
  obtain ⟨P,pairs,reduce⟩ := source
  obtain ⟨hvar,hrel,hcol,hpos,hsize⟩ := countCarriers hi hr hc ha hak hsk
  let b := a + 1 + 4*s*Fintype.card φ
  have hk : 0 < k := hn.trans_le hnk
  have hkk : k ≤ 1000*k^8 := (Nat.le_self_pow (by decide : 8 ≠ 0) k).trans
    (Nat.le_mul_of_pos_left _ (by decide))
  have hp := pairs (Vars ι φ s) (Rels κ φ s) φ n s b (1000*k^8)
    hvar hrel hcol hpos hsize hn (hnk.trans hkk) (hsk.trans hkk)
  have criterion := reduce ι κ φ n s k _ _ (hi.trans hak) (hr.trans hak) (hc.trans hak) hn hnk hsk hp
  have hmax (x : ℕ) : x ≤ (10^4*k^8*(x+1))^2 :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_self_pow two_ne_zero _))
  rw [max_eq_right (hmax _)] at criterion
  apply criterion J d.point d.rel d.col d.mult d.weight d.cap d.avoid hJ ok.coordinates _ _
    ok.regular ok.height
  · exact fun i => ⟨(ok.relations i).1 _, (ok.relations i).2⟩
  · intro j hj
    exact ⟨fun f => ⟨(ok.columns j hj f).1 _, (ok.columns j hj f).2⟩,
      ok.coprime j hj, ok.margin j hj⟩

#print axioms countCarriers
#print axioms System.primeCounted
#print axioms assembleCounted
end WittABC.Project11
