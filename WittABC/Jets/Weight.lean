import OAI.NumberTheory.ABC.Witt.JetBasic
import OAI.NumberTheory.ABC.Count.Statement
import OAI.NumberTheory.ABC.Witt.AxisPowers
import WittABC.WittVectors.Base

/-! Natural slot weights and inclusive jet cutoffs in the notation of the papers. -/
noncomputable section
namespace WittABC
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ R : Type*} {s : ℕ}

/-- Sum of the slot weights counted with multiplicity. -/
def slotWeight (p : ℕ) (m : σ × Fin s →₀ ℕ) : ℕ :=
  Finsupp.weight (fun i : σ × Fin s => p ^ i.2.val) m

theorem slotWeight_cast (p : ℕ) (m : σ × Fin s →₀ ℕ) :
    (slotWeight p m : ℝ) = Finsupp.weight (wt p) m := by
  simp [slotWeight, Finsupp.weight_apply, Finsupp.sum, wt, nsmul_eq_mul]

variable {p : ℕ} [Fact p.Prime] [CommRing R]

/-- The same zeroth slot for the audited wrapper and Mathlib. -/
theorem wrapperBase (z : W p (s+1) R) :
    Witt.base (W.mathRingEquiv z) = z.slot 0 := rfl

/-- Jets include equality at the cutoff, even for non-integer radii. -/
theorem jetCoefficients (z : σ → W p s R) (r : ℝ) (P Q : WP σ s R) :
    Jet z r P Q ↔ ∀ m : σ × Fin s →₀ ℕ, (slotWeight p m : ℝ) ≤ r →
      (shift z P).coeff m = (shift z Q).coeff m := by
  simp only [slotWeight_cast, Jet.iff_coeff]

/-- Transport's pure-power test at integral order is exactly divisibility
by the base variable after Witt substitution. Orders also uses a free multiplier Z. -/
theorem powerCriterion [NeZero s] (p : ℕ) [Fact p.Prime] (e b : ℕ) (P : WP (Fin 2) s R) :
    Low OAI.NumberTheory.ABC.Count.xBase b (OAI.NumberTheory.ABC.Count.powX p e P) ↔
    (X (0,0) : WP (Fin 2) s R)^b ∣ OAI.NumberTheory.ABC.Count.powX p e P := by
  let Q := OAI.NumberTheory.ABC.Count.powX p e P
  have eq (m : Fin 2 × Fin s →₀ ℕ) :
      Finsupp.weight OAI.NumberTheory.ABC.Count.xBase m = (m (0,0) : ℝ) := by
    rw [Finsupp.weight_eq_sum]
    simp [OAI.NumberTheory.ABC.Count.xBase, nsmul_eq_mul]
  constructor
  · intro h
    have h' : ∀ m ∈ Q.support, ∀ _ : Unit, b ≤ m (0,0) := by
      intro m hm _
      have ht : (b : ℝ) ≤ Finsupp.weight OAI.NumberTheory.ABC.Count.xBase m := h m hm
      rw [eq] at ht
      exact_mod_cast ht
    have hq := prod_mul_divAxes (v := fun _ : Unit => ((0,0) : Fin 2 × Fin s))
      (b := fun _ => b) (fun _ _ _ => Subsingleton.elim _ _) h'
    refine ⟨divAxes Q (fun _ : Unit => ((0,0) : Fin 2 × Fin s)) (fun _ => b), ?_⟩
    simpa [Q] using hq.symm
  · rintro ⟨q, hq⟩
    rw [hq]
    have h1 : Low (OAI.NumberTheory.ABC.Count.xBase (s := s)) 1
        (X (0,0) : WP (Fin 2) s R) :=
      Low.X (by simp [OAI.NumberTheory.ABC.Count.xBase])
    have h0 : Low OAI.NumberTheory.ABC.Count.xBase 0 q := by
      intro m _
      rw [eq]
      exact Nat.cast_nonneg _
    simpa using (h1.pow b).mul h0

#print axioms slotWeight_cast
#print axioms wrapperBase
#print axioms jetCoefficients
#print axioms powerCriterion
end WittABC
