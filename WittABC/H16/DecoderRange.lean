import WittABC.H16.DecoderIsolation
import WittABC.H16.DecoderRecovery

/-! A uniform H16 degree test in terms of the actual selected labels. -/
noncomputable section
namespace WittABC.H16.Direct
open NumberField Real StackPrice TensorTransfer Filter
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.HeightPrice (Menu)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open WittABC.Transport (primePool marking steps regime regime_correct scale_aux volumeScale mass workB)
open scoped Classical
set_option maxHeartbeats 1700000


/-- The spare digit pays for every extra unit in a separating exponent. -/
theorem room_of_support {T M : ℕ} (hT : digits^2 ≤ T) (hM : M < digits) :
    (M-1)*(ordinary T + 1) + ordinary T ≤ T := by
  have hd : 0 < digits := by have := digits_large.1; omega
  have hlow : digits ≤ ordinary T := by
    apply Nat.le_floor
    rw [le_div_iff₀ digitPos]
    exact_mod_cast (by rw [← sq]; exact hT : digits * digits ≤ T)
  have hhigh : ordinary T * digits ≤ T := by
    have h := (le_div_iff₀ digitPos).mp
      (Nat.floor_le (show 0 ≤ (T:ℝ) / digits by positivity))
    exact_mod_cast h
  have hpos : 2 ≤ digits := by have := digits_large.1; omega
  have ha := Nat.mul_le_mul_right (ordinary T) (show M-1+2 ≤ digits by omega)
  rw [Nat.add_mul, Nat.mul_comm digits] at ha
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- Repetition is free even when the list is longer than the digit count. -/
theorem support_list {X ι : Type} [DecidableEq ι] (N : ℕ)
    (z : Option X → ι) (x : List X) :
    supportSize (z ∘ fillLabels N none some x) ≤ x.length + 1 := by
  let u := (x.map (z ∘ some)).toFinset
  have h : Finset.univ.image (z ∘ fillLabels N none some x) ⊆ insert (z none) u := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    simp only [Function.comp_apply,fillLabels]
    split
    · next hi =>
      exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨_,List.getElem_mem hi,rfl⟩))
    · exact Finset.mem_insert_self ..
  exact (Finset.card_le_card h).trans ((Finset.card_insert_le ..).trans
    (Nat.add_le_add_right ((List.toFinset_card_le _).trans_eq (List.length_map ..)) 1))

#print axioms room_of_support
#print axioms support_list
end WittABC.H16.Direct
