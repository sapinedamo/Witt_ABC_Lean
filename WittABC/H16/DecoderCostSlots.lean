import WittABC.H16.DecoderCostLocal

/-! The slots of the retained tensor are inactive, common or individual.
Inactive slots have an all-ones packet factor. Its rank is one in the
vertical direction, and the horizontal bound uses only D columns. -/
noncomputable section
namespace WittABC.H16.DecoderCost
open Finset Matrix Real
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.MatrixApprox
open WittABC.TensorTransfer WittABC.StackPrice
open scoped Classical
set_option maxHeartbeats 180000
set_option Elab.async false

variable {k D B V E I α δ : Type} [Field k] {n N : ℕ}
  [Fintype D] [Fintype V] [Fintype B] [Fintype I]

variable (m : D → α) (o : D → δ)
  (left : Fin N → Fin n → Matrix D I k) (right : Fin n → Matrix I D k)
  (input : Fin n → α → Matrix V B k) (F : Fin N → Fin n → δ → Matrix V B k)
  (hub : Fin n → I → Matrix V B k) (common : Fin n → E → I → D → Matrix V B k)

def idle (M : Matrix D D k) (y x : D) : Matrix V B k := .of fun _ _ => M y x

def slot (q : ChainWord n E) (t : Fin N) (j : Fin n) (y x : D) : Matrix V B k :=
  match q j with
  | none => idle (left t j * right j) y x
  | some none => pieces (left t j) (right j) (input j (m x)) (F t j (o y))
      (hub j) y x Letter.I
  | some (some e) => chain left common t j y x e

omit [Fintype V] in
theorem idle_hor (M : Fin N → Matrix D D k) :
    LowRank (exp (size D)) (vcat (fun t => hor (idle (B:=B) (V:=V) (M t)))) := by
  let P : Matrix (Fin N × D) D k := vcat M
  have h := (LowRank.width P).submatrix (fun r : Fin N × D × V => (r.1,r.2.1))
    (fun c : D × B => c.1)
  exact h.mono (by rw [size, Nat.card_eq_fintype_card]; exact Real.le_exp_log _)

omit [Fintype D] in
theorem idle_vert (M : Fin N → Matrix D D k) :
    LowRank (exp 0) (vcat (fun t => vert (idle (B:=B) (V:=V) (M t)))) := by
  let P : Matrix (Fin N × D × D) Unit k := .of fun r _ => M r.1 r.2.2 r.2.1
  have h := (LowRank.width P).submatrix id (fun _ : B × V => ())
  exact h.mono (by simp)

theorem push_stack_hor (L : Fin N → Matrix D I k) {d : I → D → Matrix V B k}
    {c : ℝ} (h : LowRank c (hor d)) :
    LowRank c (vcat (fun t => hor (push (L t) d))) :=
  (push_hor (vcat L) h).submatrix (fun r : Fin N × D × V => ((r.1,r.2.1),r.2.2)) (id : D × B → D × B)

theorem push_stack_vert (L : Fin N → Matrix D I k) {d : I → D → Matrix V B k}
    {c : ℝ} (h : LowRank c (vert d)) :
    LowRank c (vcat (fun t => vert (push (L t) d))) :=
  (push_vert (vcat L) h).submatrix (fun r : Fin N × D × D => (r.2.1,r.1,r.2.2)) (id : B × V → B × V)

omit [Fintype D] [Fintype B] [Fintype V] in
theorem individual_eq (q : ChainWord n E) (t : Fin N) (j : Fin n)
    (hj : q j = some none) :
    slot m o left right input F hub common q t j =
      pull (delta (left t j) (hub j) (F t j ∘ o)) (right j) := by
  funext y x
  simp only [slot, hj, pieces, pull, delta, Function.comp_apply, mul_smul]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

variable {s rate b : ℝ} {r : Design} [Fintype E]
  (cost : Fin n → E → ℝ)
  (q : ChainWord n E) (p : r.Pattern n s rate b)
  (word : p.word = coarse q)
  (step : ∀ j e, q j = some (some e) → p.step j = cost j e)
  (hcommon : ∀ j e, Cuts D s (cost j e) (common j e))
  (hind : ∀ t j, Cuts D s (r.chi*rate*b) (delta (left t j) (hub j) (F t j ∘ o)))

local notation "M" => slot m o left right input F hub common q

omit [Fintype E] in
include word step hcommon in
theorem common_rank (j : Fin n) (h : q j ≠ some none) :
    LowRank (exp (p.slotH (size D) (size B) j)) (vcat fun t => hor (M t j)) ∧
    LowRank (exp (p.slotV j)) (vcat fun t => vert (M t j)) := by
  cases hj : q j with
  | none =>
    have he (t : Fin N) : M t j = idle (left t j * right j) := by
      funext y x
      simp only [slot,hj]
    simp only [he]
    simp [Design.Pattern.slotH, Design.Pattern.slotV, Design.Pattern.slotLoss,
      word, coarse, hj, color]
    rw [← Real.exp_zero]
    exact ⟨idle_hor (B:=B) (V:=V) (fun t => left t j * right j),
      idle_vert (B:=B) (V:=V) (fun t => left t j * right j)⟩
  | some l =>
    cases l with
    | none => exact (h hj).elim
    | some e =>
      have he (t : Fin N) : M t j = push (left t j) (common j e) := by
        funext y x
        simp only [slot,hj,chain]
      simp only [he]
      simp [Design.Pattern.slotH, Design.Pattern.slotV, Design.Pattern.slotLoss,
        word, coarse, hj, color, step j e hj]
      exact ⟨push_stack_hor (fun t => left t j) (hcommon j e).1,
        push_stack_vert (fun t => left t j) (hcommon j e).2⟩

omit [Fintype E] in
include word hind in
theorem individual_rank (t : Fin N) (j : Fin n) (h : q j = some none) :
    LowRank (exp (p.slotH (size D) (size B) j)) (hor (M t j)) ∧
    LowRank (exp (p.slotV j)) (vert (M t j)) := by
  rw [individual_eq m o left right input F hub common q t j h]
  simp [Design.Pattern.slotH, Design.Pattern.slotV, Design.Pattern.slotLoss,
    word, coarse, h, color]
  exact ⟨pull_hor (right j) (hind t j).1, pull_vert (right j) (hind t j).2⟩

omit [Fintype E] in
include word step hcommon hind in
theorem full_rank (hN : N = WittABC.Transport.steps r.mu (n*b)) :
    LowRank (exp (horizontal (n*size D) p.active (size B) p.loss p.charge))
      (vcat fun t => piKronecker (fun j => hor (M t j))) ∧
    LowRank (exp (vertical s p.loss p.charge))
      (vcat fun t => piKronecker (fun j => vert (M t j))) := by
  have hc := common_rank m o left right input F hub common cost q p word step hcommon
  have hi := individual_rank m o left right input F hub common q p word hind
  have hl : p.charge = Design.listCharge N (coarse q) := by
    unfold Design.Pattern.charge
    rw [word,hN]
    rfl
  unfold horizontal vertical
  rw [← p.sumH, ← p.sumV, hl]
  exact ⟨stack_product q (p.slotH (size D) (size B)) (fun t j => hor (M t j))
      (fun j h => (hc j h).1) (fun t j h => (hi t j h).1),
    stack_product q p.slotV (fun t j => vert (M t j))
      (fun j h => (hc j h).2) (fun t j h => (hi t j h).2)⟩

#print axioms full_rank
end WittABC.H16.DecoderCost
