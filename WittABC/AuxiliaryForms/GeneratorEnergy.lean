import WittABC.AuxiliaryForms.Generic
import OAI.NumberTheory.ABC.Witt.Energy
import OAI.NumberTheory.ABC.Witt.TranslateBounds

/-! Transport A.3, Step 1. The independent energy loss on invariant
derivatives and the two normalizing factors in eq:span-gens. -/
noncomputable section
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {s p : ℕ} [Fact p.Prime] {K σ : Type} [Field K]

theorem derivative_energy {P : WP σ s K} {E : ℝ} (h : Deg (energy p) E P)
    (m : σ × Fin s →₀ ℕ) :
    Deg (energy p) (E - Finsupp.weight (energy p) m) (invDeriv p m P) := by
  have hsum : Deg (Sum.elim (energy p) (energy p)) E (coadd p P) := by
    apply h.waeval
    intro i
    change WEnergy _ _
    apply WEnergy.add <;> intro j <;> rw [W.slot_map, slot_wx, rename_X] <;> exact Deg.X le_rfl
  exact hsum.coeffL m

variable [NeZero s]

theorem generator_bidegree {P g : WP (Fin 2) s K} {D E : ℝ}
    (hD : Homog (wt p) D P) (hE : Deg (energy p) E P)
    (hg : g ∈ generators p P) :
    Homog (wt p) (D + (p:ℝ)^(s-1)) g ∧
    Deg (energy p) (E + (↑(s-1 : ℕ) : ℝ) * (p:ℝ)^(s-1)) g := by
  obtain ⟨m, _, j, rfl⟩ := hg
  have hj : j.2.val ≤ s - 1 := by omega
  have eq : (p:ℝ)^(s-1-j.2.val) * (p:ℝ)^j.2.val = (p:ℝ)^(s-1) := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have hY : Homog (wt p) 1 (X (1, 0) : WP (Fin 2) s K) := Homog.X (by simp [wt])
  have hX : Homog (wt p) ((p:ℝ)^j.2.val) (X j : WP (Fin 2) s K) := Homog.X rfl
  have eY : Deg (energy p) 0 (X (1, 0) : WP (Fin 2) s K) := Deg.X (by simp [energy])
  have eX : Deg (energy p) (j.2.val * (p:ℝ)^j.2.val) (X j : WP (Fin 2) s K) :=
    Deg.X le_rfl
  constructor
  · have hh := ((hY.pow (slotWeight p m)).mul (hX.pow (p^(s-1-j.2.val)))).mul
      (hD.invDeriv m)
    rw [slotWeight_cast, Nat.cast_pow, eq] at hh
    convert hh using 1
    ring
  · apply (((eY.pow _).mul (eX.pow _)).mul (derivative_energy hE m)).mono
    rw [Nat.cast_pow, mul_left_comm ((p:ℝ) ^ _) (j.2.val:ℝ), eq]
    have hj' : (j.2.val:ℝ) ≤ ↑(s-1 : ℕ) := by exact_mod_cast hj
    linarith [weight_nonneg (energy_nonneg p) m,
      mul_le_mul_of_nonneg_right hj' (pow_nonneg (Nat.cast_nonneg (α := ℝ) p) (s-1))]

theorem powered_bidegree {P g : WP (Fin 2) s K} {D : ℕ} {E : ℝ} {A : ℕ}
    (hD : Homog (wt p) D P) (hE : Deg (energy p) E P)
    (hg : g ∈ generators p (P ^ A)) :
    Homog (wt p) (↑(A * D + p^(s-1)) : ℝ) g ∧
    Deg (energy p) (A * E + (↑(s-1 : ℕ) : ℝ) * (p:ℝ)^(s-1)) g := by
  push_cast
  exact generator_bidegree (hD.pow A) (hE.pow A) hg

end WittABC.Generic
