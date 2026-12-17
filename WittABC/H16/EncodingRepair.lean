import WittABC.H16.EncodingBlocks

/-! # Repair via words and conjugation by matching permutations

All matching losses are charged by the cardinality of the exceptional
set times the number of packet columns. No assumption is made that a
matching remains exact on the unmatched indices.
-/
noncomputable section
namespace WittABC.H16.Encoding
open Matrix Finset Real
open OAI.NumberTheory.ABC.Transport
open OAI.NumberTheory.Transcendence.MatrixApprox
set_option maxHeartbeats 1300000

variable {D k V B : Type} [Fintype D] [DecidableEq D] [Field k] [Fintype V] [Fintype B]
variable {ℓ : ℕ}

theorem rank_identity (x y : D → Matrix V B k) (E : Finset D)
    (he : ∀ i, i ∉ E → x i = y i) :
    (discrepancy x y (1 : Matrix D D k)).rank ≤ E.card * Fintype.card B := by
  let T := blockDiagonal (fun i => x i - y i)
  have h : discrepancy x y (1 : Matrix D D k) =
      T.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
    ext ⟨i,v⟩ ⟨j,b⟩
    by_cases e : i = j
    · subst j; simp [T, discrepancy]
    · simp [T, discrepancy, Matrix.one_apply, blockDiagonal_apply', e]
  rw [h, Matrix.rank_submatrix, rank_blockDiagonal]
  rw [← Finset.sum_subset (subset_univ E) (by
    intro i _ hi
    rw [he i hi, sub_self, Matrix.rank_zero])]
  simpa using Finset.sum_le_sum (s := E) fun i _ => Matrix.rank_le_card_width (x i - y i)

theorem transfer (x y u v : D → Matrix V B k) (e : Equiv.Perm D)
    (E F : Finset D) (he : ∀ i, i ∉ E → x i = u (e i))
    (hf : ∀ i, i ∉ F → y i = v (e i)) (R : Move D) :
    (discrepancy x y ((relabel e R).mat.map (Int.castRingHom k))).rank ≤
    (discrepancy u v (R.mat.map (Int.castRingHom k))).rank +
      (E.card + F.card) * Fintype.card B := by
  let T := R.mat.map (Int.castRingHom k)
  let L := T.submatrix e e
  have h₁ := rank_identity x (u ∘ e) E he
  have h₂ := rank_identity (v ∘ e) y F (fun i hi => (hf i hi).symm)
  have h₃ := rank_mul x (u ∘ e) (v ∘ e) L 1
  have h₄ := rank_mul x (v ∘ e) y 1 L
  rw [mul_one] at h₃
  rw [one_mul] at h₄
  have hr : (discrepancy (u ∘ e) (v ∘ e) L).rank = (discrepancy u v T).rank := by
    unfold L
    rw [rank_relabel]
    simp [Function.comp_def]
  rw [hr] at h₃
  change (discrepancy x y L).rank ≤ (discrepancy u v T).rank + _
  rw [add_mul]
  omega

theorem transfer_identity (e : Equiv.Perm D) (R : Move D) (h : red ℓ R.mat = 1) :
    red ℓ (relabel e R).mat = 1 := by
  change (red ℓ R.mat).submatrix e e = 1
  rw [h, Matrix.submatrix_one_equiv]

theorem fixedShift_identity [Fact ℓ.Prime] {m : ℕ} (hm : m ≤ ℓ)
    (ν : ℕ) (w : ℤ) (hw : (ℓ:ℤ) ∣ w) :
    red ℓ (fixedShift hm ν w hw).mat = 1 :=
  correction_identity hm ν w hw

/-- A repair path lists the last applied factor first. -/
inductive Path (ℓ : ℕ) (a c : ℝ) :
    (D → Matrix V B k) → (D → Matrix V B k) → List (Move D) → Prop
  | nil (x) : Path ℓ a c x x []
  | step {x y z t} (R : Move D)
      (tail : Path ℓ a c x y t) (h : red ℓ R.mat = 1) (hc : R.cost ≤ c)
      (hr : ((discrepancy y z (R.mat.map (Int.castRingHom k))).rank:ℝ) ≤
        a*Fintype.card D*Fintype.card B) : Path ℓ a c x z (R :: t)

theorem path_total {a c : ℝ} {x y : D → Matrix V B k} {t : List (Move D)}
    (h : Path ℓ a c x y t) :
    red ℓ (word t).mat = 1 ∧ (word t).cost ≤ t.length*c ∧
      ((discrepancy x y ((word t).mat.map (Int.castRingHom k))).rank:ℝ) ≤
        t.length*a*Fintype.card D*Fintype.card B := by
  induction h with
  | nil =>
    have hz := rank_identity x x ∅ (fun _ _ => rfl)
    simp only [card_empty, zero_mul] at hz
    have h₀ : (discrepancy x x (1 : Matrix D D k)).rank = 0 := by omega
    simp [word, unitMove, red, Matrix.map_one, h₀]
  | @step y z t R _ h hc hr ih =>
    obtain ⟨ih₁,ih₂,ih₃⟩ := ih
    refine ⟨by rw [word, red_join, h, ih₁, one_mul], ?_, ?_⟩
    · change R.cost + (word t).cost ≤ _
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · change ((discrepancy x z ((R.mat * (word t).mat).map (Int.castRingHom k))).rank:ℝ) ≤ _
      rw [Matrix.map_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
      refine (Nat.cast_le (α := ℝ) |>.mpr (rank_mul x y z (R.mat.map (Int.castRingHom k)) ((word t).mat.map (Int.castRingHom k)))).trans ?_
      rw [Nat.cast_add]
      linarith only [hr,ih₃]

#print axioms rank_identity
#print axioms transfer
#print axioms transfer_identity
#print axioms fixedShift_identity
#print axioms path_total
end WittABC.H16.Encoding
