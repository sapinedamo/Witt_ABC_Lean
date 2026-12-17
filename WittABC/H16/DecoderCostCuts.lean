import WittABC.H16.DecoderCostSlots

/-! The packet indices of the rectangle in Transport §§11–12 only
contain active slots. Extend tuples arbitrarily on the inactive slots
and obtain both required cuts as submatrices of the product stacks. -/
noncomputable section
namespace WittABC.H16.DecoderCost
open Finset Matrix Real
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.MatrixApprox
open WittABC.TensorTransfer WittABC.StackPrice
open scoped Classical
set_option maxHeartbeats 280000

variable {k D B V E I α δ : Type} [Field k] {n N : ℕ}
  [Fintype D] [Fintype V] [Fintype B] [Fintype I] [Nonempty B] [Nonempty V]
variable (m : D → α) (o : D → δ)
  (left : Fin N → Fin n → Matrix D I k) (right : Fin n → Matrix I D k)
  (input : Fin n → α → Matrix V B k) (F : Fin N → Fin n → δ → Matrix V B k)
  (hub : Fin n → I → Matrix V B k) (common : Fin n → E → I → D → Matrix V B k)
  (q : ChainWord n E)
local notation "M" => slot m o left right input F hub common q
local notation "Z" => Masks.reduced m o left right input F hub (chain left common) q

def expand {A : Type} [Nonempty A] (w : ChainWord n E)
    (v : ↥(Masks.active w) → A) (j : Fin n) : A :=
  if h : j ∈ Masks.active w then v ⟨j,h⟩ else Classical.arbitrary A

theorem expand_injective {A : Type} [Nonempty A] (w : ChainWord n E) :
    Function.Injective (expand (A:=A) w) := by
  intro v v' h
  funext j
  simpa [expand, j.property] using congrFun h j.val

omit [Fintype D] [Fintype V] [Fintype B] in
theorem reduced_eq (p : ↥(Masks.active q) → B) (x : Fin n → D)
    (t : Fin N) (y : Fin n → D) (v : ↥(Masks.active q) → V) :
    Z (p,x,(t,y),v) =
      ∏ j, M t j (y j) (x j) (expand q v j) (expand q p j) := by
  rw [Masks.reduced]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ Masks.active q
  · simp only [dite_eq_left hj, expand]
    have h : q j ≠ none := by
      intro hq
      exact (Finset.mem_filter.mp hj).2 (by simp [coarse,hq,color])
    cases hq : q j with
    | none => exact (h hq).elim
    | some l => cases l <;> simp [slot, hq, refined]
  · have h : q j = none := by
      cases hq : q j with
      | none => rfl
      | some l =>
        exfalso
        apply hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        cases l <;> simp [coarse,hq,color]
    rw [dite_eq_right hj]
    simp [slot,h,idle]

omit [Fintype D] [Fintype V] [Fintype B] in
theorem cut_hor :
    hcut Z =
      (vcat fun t => piKronecker (fun j => hor (M t j))).submatrix
        (fun r => (r.1.1, fun j => (r.1.2 j, expand q r.2 j)))
        (fun c j => (c.2 j, expand q c.1 j)) := by
  ext ⟨⟨t,y⟩,v⟩ ⟨p,x⟩
  exact reduced_eq m o left right input F hub common q p x t y v

omit [Fintype D] [Fintype V] [Fintype B] in
theorem cut_vert :
    vcut Z =
      (vcat fun t => piKronecker (fun j => vert (M t j))).submatrix
        (fun r => (r.2.1, fun j => (r.1 j, r.2.2 j)))
        (fun c j => (expand q c.1 j, expand q c.2 j)) := by
  ext ⟨x,t,y⟩ ⟨p,v⟩
  exact reduced_eq m o left right input F hub common q p x t y v

theorem card_cut :
    Nat.card ((↥(Masks.active q) → B) × (Fin n → D) × (Fin N × (Fin n → D)) ×
      (↥(Masks.active q) → V)) ≤
    Nat.card ((Fin n → B) × (Fin n → D) × (Fin N × (Fin n → D)) ×
      (Fin n → V)) := by
  refine Nat.card_le_card_of_injective
    (fun r => (expand q r.1,r.2.1,r.2.2.1,expand q r.2.2.2)) ?_
  rintro ⟨b,x,y,v⟩ ⟨b',x',y',v'⟩ h
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨expand_injective q h.1,h.2.1,h.2.2.1,expand_injective q h.2.2.2⟩

variable [Fintype E]
theorem cutRanks (r : Design) {s b rate : ℝ}
    (hN : N = WittABC.Transport.steps r.mu (n*b))
    (cost : Fin n → E → ℝ)
    (saving : ∀ j e, b/(1.57*s^2) ≤ cost j e)
    (hc : ∀ j e, Cuts D s (cost j e) (common j e))
    (hi : ∀ t j, Cuts D s (r.chi*rate*b) (delta (left t j) (hub j) (F t j ∘ o)))
    (w : ↥(kept n (r.d rate n) (r.e rate n) E)) :
    let p := r.pattern cost saving w
    let U := Masks.reduced m o left right input F hub (chain left common) w.val
    (hcut U).rank ≤ exp (horizontal (n*size D) p.active (size B) p.loss p.charge) ∧
    (vcut U).rank ≤ exp (vertical s p.loss p.charge) := by
  intro p U
  have hstep (j : Fin n) (e : E) (h : w.val j = some (some e)) :
      p.step j = cost j e := by
    simp only [p, Design.pattern, h]
  obtain ⟨hh,hv⟩ :=
    full_rank m o left right input F hub common cost w.val p rfl hstep hc hi hN
  unfold U
  rw [cut_hor,cut_vert]
  exact ⟨hh.submatrix _ _,hv.submatrix _ _⟩

#print axioms cutRanks
end WittABC.H16.DecoderCost
