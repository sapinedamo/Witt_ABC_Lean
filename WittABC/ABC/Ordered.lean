import OAI.NumberTheory.ABC.Rational.Base
import WittABC.Foundations.Towers

/-! Compatibility with the ordered triples in OpenAI's ABC rational input. -/

namespace WittABC.Upstream

abbrev Ordered := OAI.NumberTheory.ABC.Rational.Triple

theorem radical_eq (n : ℕ) : radical n = OAI.NumberTheory.ABC.radical n := rfl

def ordered (t : Triple) : Ordered :=
  if h : t.a ≤ t.b then
    ⟨t.a, t.b, t.c, t.a_pos, h, t.sum, t.coprime⟩
  else
    ⟨t.b, t.a, t.c, t.b_pos, le_of_not_ge h, (Nat.add_comm _ _).trans t.sum,
      t.coprime.symm⟩

def forget (t : Ordered) : Triple :=
  ⟨t.a, t.b, t.c, t.apos, t.bpos, t.cop, t.add⟩

theorem ordered_forget (t : Ordered) : ordered (forget t) = t := by
  unfold ordered
  rw [dite_eq_left (show (forget t).a ≤ (forget t).b from t.ab)]
  rfl

theorem ordered_c (t : Triple) : (ordered t).c = t.c := by
  unfold ordered
  split <;> rfl

theorem ordered_H (t : Triple) : (ordered t).H = t.H := by
  unfold OAI.NumberTheory.ABC.Rational.Triple.H Triple.H
  rw [ordered_c]

theorem ordered_R (t : Triple) : (ordered t).R = t.W := by
  unfold OAI.NumberTheory.ABC.Rational.Triple.R Triple.W Triple.rad
  rw [radical_eq, ordered_c]
  unfold ordered
  split
  · rfl
  · change Real.log (OAI.NumberTheory.ABC.radical (t.b * t.a * t.c)) = _
    rw [Nat.mul_comm t.b t.a]

/-- A real cutoff for ordered triples at a fixed deficit is equivalent to
the same cutoff on all primitive triples. The inequality includes equality. -/
theorem cutoff_iff (δ B : ℝ) :
    (∀ t : Ordered, t.R ≤ (1-δ)*t.H → (t.c : ℝ) < B) ↔
    (∀ t : Triple, t.deficit δ → (t.c : ℝ) < B) := by
  constructor
  · intro h t ht
    have hd : (ordered t).R ≤ (1-δ)*(ordered t).H := by
      rw [ordered_R, ordered_H]
      exact ht
    simpa only [ordered_c] using h (ordered t) hd
  · intro h t ht
    exact h (forget t) ht

#print axioms radical_eq
#print axioms ordered_forget
#print axioms ordered_c
#print axioms ordered_H
#print axioms ordered_R
#print axioms cutoff_iff

end WittABC.Upstream
