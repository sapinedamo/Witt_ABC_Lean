import WittABC.TensorTransfer.PriceArray
import OAI.NumberTheory.ABC.Cost.ProbeRank
import OAI.NumberTheory.ABC.Decoder.Decode

/-! Transport §13. Extract rank from the residue decoder with no exceptional
channels. Adapt ABC.Cost.DataBasic to arbitrary lists, scales and rings. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Classical Kronecker

set_option maxHeartbeats 1500000

variable {O k K L R C B V δ : Type} [CommRing O] [Field k] [Field K] {n N : ℕ}
variable {S : L → Fin 3 → Matrix R C O}

def differences (S : L → Fin 3 → Matrix R C O) (σ : Fin N → L) (j : ℕ) :
    Probes N R C O :=
  fun i l => if i.val < j then S (σ i) 0 - S (σ i) l else 0

def spike (S : L → Fin 3 → Matrix R C O) (σ : Fin N → L) (i : Fin N) (l : Fin 3) :
    Probes N R C O :=
  fun i' l' => if i' = i ∧ l' = 0 then S (σ i) l else 0

def separate (S : L → Fin 3 → Matrix R C O) : Prop :=
  ∀ s l, l ≠ 0 → ∀ r, (∀ c, S s 0 r c = 0) ∨ (∀ c, S s l r c = 0)

variable [Fintype R] [Fintype C] [Nonempty B] [Fintype V] [Nonempty δ]
variable {β : ℝ} {π : Matrix B V k} {F : L → Fin n → δ → Matrix V B k}
variable {q : O →+* k} {e : O →+* K}

theorem probeRank (hq : Function.Surjective q) (he : Function.Injective e)
    (hβ : 0 ≤ β) (hπ : ∀ s j d, π * F s j d = 1)
    (hd : HasDecode β (fun s l => (S s l).map q) 0 π F) (s : L) :
    HasLeftInv ((S s 0).map e) := by
  obtain ⟨m⟩ := (inferInstance : Nonempty (Fin n → δ))
  obtain ⟨D,hD⟩ := hd s m
  have hsmall : ((∅ : Finset (Fin n)).card : ℝ) ≤ β*n := by
    simpa using mul_nonneg hβ (Nat.cast_nonneg n)
  have h := (hD s (fun j => F s j (m j)) ∅ hsmall (by intros; rfl)).2 rfl
  simp only [hπ, piKronecker_one, Matrix.one_kronecker_one] at h
  obtain ⟨_,hB⟩ := leftInverse_of_kronecker h
  exact leftInv (leftInverse_detect hq he hB)

omit [Fintype C] in
theorem subtractRank (hs : separate S) (s : L)
    (h : HasLeftInv ((S s 0).map e)) {l : Fin 3} (hl : l ≠ 0) :
    HasLeftInv ((S s 0 - S s l).map e) := by
  obtain ⟨B,hB⟩ := h
  rw [Matrix.map_sub]
  case hf => exact map_sub _
  apply leftInv
  refine leftInverse_sub ?_ hB
  intro r
  rcases hs s l hl r with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simp [h])

/-- Select one full block in each nonempty prefix, with replacement allowed.
The spike uses only the first alternative and the prefix uses alternative one. -/
theorem prefixRank (hq : Function.Surjective q) (he : Function.Injective e)
    (hβ : 0 ≤ β) (hπ : ∀ s j d, π * F s j d = 1)
    (hd : HasDecode β (fun s l => (S s l).map q) 0 π F) (hs : separate S)
    (σ : Fin N → L) (i : Fin N) {j : ℕ} (hj : i.val < j) :
    HasLeftInv (((differences S σ j) i 1).map e) ∧
      HasLeftInv (((spike S σ i 0) i 0).map e) := by
  have h := probeRank hq he hβ hπ hd (σ i)
  simp only [differences, hj, ite_true, spike, and_self]
  exact ⟨subtractRank hs _ h (by decide),h⟩

#print axioms probeRank
#print axioms subtractRank
#print axioms prefixRank

end WittABC.StackPrice
