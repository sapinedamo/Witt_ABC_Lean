import WittABC.TensorTransfer.T2Blocks

/-!
# Refinement of common channels to individual chain steps
Transport §§11–12. An inactive channel and an individual discrepancy
each have a single choice. A common channel chooses a step. This
preserves the original word coefficient and its two survival conditions.
-/
namespace WittABC.TensorTransfer
open Letter Finset

variable {n : ℕ} {S : Type} [Fintype S]
abbrev Slot (S : Type) := Option (Option S)
abbrev ChainWord (n : ℕ) (S : Type) := Fin n → Slot S

def color : Slot S → Fin 3
  | none => 0
  | some none => 2
  | some (some _) => 1

def coarse (w : ChainWord n S) : Word n := color ∘ w

def kept (n d e : ℕ) (S : Type) [Fintype S] : Finset (ChainWord n S) :=
  Finset.univ.filter fun w => coarse w ∈ survivors n d e

theorem kept_card (n d e : ℕ) (S : Type) [Fintype S] :
    (kept n d e S).card ≤ (Fintype.card S + 2)^n := by
  refine (Finset.card_le_univ _).trans ?_
  simp [ChainWord, Slot]

variable {R V M : Type} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M]

def refined (v : Letter → V) (steps : S → V) : Slot S → V
  | none => v F
  | some none => v I
  | some (some i) => steps i

theorem slot_sum (v : Letter → V) (steps : S → V)
    (hv : v C = ∑ k, steps k) (j : Fin 3) :
    v (readSlot F j) = ∑ q : Slot S, if color q = j then refined v steps q else 0 := by
  fin_cases j <;> simp [Fintype.sum_option, Slot, refined, color, readSlot, hv]

theorem refined_sum (d e : ℕ) (P : MultilinearMap R (fun _ : Fin n => V) M)
    (v : Fin n → Letter → V) (steps : Fin n → S → V)
    (hv : ∀ i, v i C = ∑ k, steps i k) :
    ∑ w ∈ survivors n d e, coefficient d e w • P (fun i => v i (readSlot F (w i))) =
      ∑ q ∈ kept n d e S, coefficient d e (coarse q) •
        P (fun i => refined (v i) (steps i) (q i)) := by
  have localSum (w : Word n) :
      P (fun i => v i (readSlot F (w i))) =
        ∑ q : ChainWord n S, if coarse q = w then
          P (fun i => refined (v i) (steps i) (q i)) else 0 := by
    rw [show (fun i => v i (readSlot F (w i))) =
        fun i => ∑ q : Slot S, if color q = w i then refined (v i) (steps i) q else 0
        from funext (fun i => slot_sum (v i) (steps i) (hv i) (w i))]
    rw [P.map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : coarse q = w
    · subst w
      simp [coarse]
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      apply P.map_coord_zero i
      change color (q i) ≠ w i at hi
      rw [ite_eq_right hi]
  simp_rw [localSum, Finset.smul_sum]
  rw [Finset.sum_comm, kept, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [smul_ite]

#print axioms kept_card
#print axioms slot_sum
#print axioms refined_sum
end WittABC.TensorTransfer
