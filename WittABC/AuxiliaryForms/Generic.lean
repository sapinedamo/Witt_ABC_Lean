import OAI.NumberTheory.ABC.Effective.Line.FrobeniusComparison
import OAI.NumberTheory.ABC.Effective.Line.ValuedZeroEstimate
import OAI.NumberTheory.ABC.Effective.Line.DerivativeEstimate
import OAI.NumberTheory.ABC.Effective.Line.SpanIdentity
import WittABC.Jets.Weight

/-! Transport §A, eq:span-gens. Specialize the actual OpenAI generic span
result to two coordinates and discard the upper and lower window, preserving
the nonempty-product requirement. -/
noncomputable section
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Effective.Line
open MvPolynomial Filter

abbrev Slots (s : ℕ) := Fin 2 × Fin s

def generators {s : ℕ} [NeZero s] (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    (P : WP (Fin 2) s K) : Set (WP (Fin 2) s K) :=
  {g | ∃ m : Slots s →₀ ℕ, slotWeight p m ≤ p^(s-1) ∧ ∃ j : Slots s,
    g = X (1, 0) ^ slotWeight p m * X j ^ (p ^ (s-1-j.2.val)) * invDeriv p m P}

def nonemptyProducts {A : Type*} [Monoid A] (G : Set A) : Set A :=
  {g | ∃ l : List A, (∀ a ∈ l, a ∈ G) ∧ 0 < l.length ∧ g = l.prod}

/-- Quantifiers on the field and the polynomial are inside eventuality in p.
The upstream theorem even permits length one and T = 0. -/
theorem prescribedSpan (s U : ℕ) [NeZero s] :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p]
      [PerfectRing K p] (P : WP (Fin 2) s K), P ≠ 0 →
      Deg (wt p) (U * (p : ℝ) ^ (s-1)) P →
      ∃ h : WP (Fin 2) s K, h ≠ 0 ∧ h ∈ Span.base (Fin 2) s K ∧
        h ∈ Submodule.span (Span.base (Fin 2) s K) (nonemptyProducts (generators p P)) := by
  refine (derivativeBound (Valued.estimate Root.comparison) (Fin 2) s U).mono ?_
  intro p hp inst K _ _ _ P hn hd
  have hi : Span.Identity (Fin 2) s U p := Span.identity hp
  have hm : ∀ m : Slots s →₀ ℕ, Finsupp.weight (wt p) m ≤ (p:ℝ)^(s-1) →
      ∀ j : Slots s, ∃ n : ℕ, X (1, 0) ^ n * X j ^ (p ^ (s-1-j.2.val)) *
        invDeriv p m P ∈ generators p P := by
    intro m h j
    rw [← slotWeight_cast] at h
    exact ⟨slotWeight p m, m, by exact_mod_cast h, j, rfl⟩
  obtain ⟨n, h, hne, hb, hs⟩ := hi (K := K) 1 (generators p P) hn hd hm 1
  refine ⟨h, hne, hb, Submodule.span_mono ?_ hs⟩
  rintro g ⟨l, hl, hlo, _, rfl⟩
  exact ⟨l, hl, lt_of_lt_of_le (pow_pos inst.out.pos _) hlo, rfl⟩

#print axioms prescribedSpan
end WittABC.Generic
