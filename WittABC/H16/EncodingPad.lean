import WittABC.H16.EncodingBlocks

/-! # Rank and congruence on a padded interpolation step

Outer slots come first and pad indices second. The two repairs run on
the pad at fixed slot. The central matrix runs on slots at fixed pad.
The input factor acts on the right.
-/
noncomputable section
namespace WittABC.H16.Encoding
open Matrix Finset Real
open OAI.NumberTheory.ABC.Transport
set_option maxHeartbeats 1600000

variable {P k V B : Type} [Fintype P] [DecidableEq P] [Field k] [Fintype V] [Fintype B]
variable {m ν ℓ : ℕ}

def middle (P : Type) [Fintype P] [DecidableEq P] (m ν : ℕ) (w : ℤ) :
    Move (Slot m ν × P) :=
  blocks (fun _ => shift m ν w) _ (fun _ => le_rfl)

def repair (A : Slot m ν → Move P) (c : ℝ) (hc : ∀ i, (A i).cost ≤ c) :
    Move (Slot m ν × P) :=
  relabel (Equiv.prodComm _ _) (blocks A c hc)

variable (A C : Slot m ν → Move P) {c : ℝ}
variable (ha : ∀ i, (A i).cost ≤ c) (hc : ∀ i, (C i).cost ≤ c)
def encoded (w : ℤ) := join (repair C c hc) (join (middle P m ν w) (repair A c ha))

theorem repair_red (h : ∀ i, red ℓ (A i).mat = 1) :
    red ℓ (repair A c ha).mat = 1 := by
  let e := Equiv.prodComm (Slot m ν) P
  change (red ℓ (blocks A c ha).mat).submatrix e e = 1
  rw [red_blocks]
  simp_rw [h]
  change (blockDiagonal (1 : Slot m ν → Matrix P P (ZMod ℓ))).submatrix e e = 1
  rw [Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

theorem encoded_red (hA : ∀ i, red ℓ (A i).mat = 1) (hC : ∀ i, red ℓ (C i).mat = 1)
    {w w' : ℤ} (hw : (w':ZMod ℓ) = w) :
    red ℓ (encoded A C ha hc w').mat = red ℓ (middle P m ν w).mat := by
  unfold encoded
  rw [red_join, red_join, repair_red C hc hC, repair_red A ha hA, one_mul, mul_one]
  unfold middle
  rw [red_blocks, red_blocks]
  exact congrArg Matrix.blockDiagonal (funext fun _ => red_H_eq hw m ν)

theorem encoded_cost (w : ℤ) :
    (encoded A C ha hc w).cost = 2*c + 10*(m:ℝ)*ν*log (scale m w) := by
  change c + (10*(m:ℝ)*ν*log (scale m w) + c) = _
  ring

theorem rank_repair (x y : Slot m ν × P → Matrix V B k) :
    (discrepancy x y ((repair A c ha).mat.map (Int.castRingHom k))).rank =
      ∑ i, (discrepancy (fun p => x (i,p)) (fun p => y (i,p))
        ((A i).mat.map (Int.castRingHom k))).rank := by
  let e := Equiv.prodComm (Slot m ν) P
  change (discrepancy x y
    (((blocks A c ha).mat.map (Int.castRingHom k)).submatrix e e)).rank = _
  rw [rank_relabel]
  unfold blocks
  rw [Matrix.blockDiagonal_map _ (Int.castRingHom k) (map_zero _), rank_blocks]
  rfl

theorem rank_middle (x y : Slot m ν × P → Matrix V B k) (w : ℤ) :
    (discrepancy x y ((middle P m ν w).mat.map (Int.castRingHom k))).rank =
      ∑ p, (discrepancy (fun i => x (i,p)) (fun i => y (i,p))
        ((H m ν w).map (Int.castRingHom k))).rank := by
  unfold middle blocks
  rw [Matrix.blockDiagonal_map _ (Int.castRingHom k) (map_zero _), rank_blocks]
  rfl

theorem encoded_rank (x u v y : Slot m ν × P → Matrix V B k) (w : ℤ)
    {a b : ℝ}
    (hA : ∀ i, ((discrepancy (fun p => x (i,p)) (fun p => u (i,p))
        ((A i).mat.map (Int.castRingHom k))).rank:ℝ) ≤ a*Fintype.card P*Fintype.card B)
    (hC : ∀ i, ((discrepancy (fun p => v (i,p)) (fun p => y (i,p))
        ((C i).mat.map (Int.castRingHom k))).rank:ℝ) ≤ a*Fintype.card P*Fintype.card B)
    (hM : ∀ p, ((discrepancy (fun i => u (i,p)) (fun i => v (i,p))
        ((H m ν w).map (Int.castRingHom k))).rank:ℝ) ≤ b*Fintype.card (Slot m ν)*Fintype.card B) :
    ((discrepancy x y ((encoded A C ha hc w).mat.map (Int.castRingHom k))).rank:ℝ) ≤
      (b+2*a)*Fintype.card (Slot m ν × P)*Fintype.card B := by
  let R := (repair A c ha).mat.map (Int.castRingHom k)
  let M := (middle P m ν w).mat.map (Int.castRingHom k)
  let L := (repair C c hc).mat.map (Int.castRingHom k)
  have e : (encoded A C ha hc w).mat.map (Int.castRingHom k) = L*(M*R) := by
    unfold encoded join
    rw [Matrix.map_mul, Matrix.map_mul]
  rw [e]
  have h := (rank_mul x v y L (M*R)).trans (Nat.add_le_add_left (rank_mul x u v M R) _)
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr h)
  unfold L M R
  rw [rank_repair, rank_middle, rank_repair]
  push_cast
  refine (add_le_add (Finset.sum_le_sum (fun i _ => hC i))
    (add_le_add (Finset.sum_le_sum (fun p _ => hM p))
      (Finset.sum_le_sum (fun i _ => hA i)))).trans_eq ?_
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Nat.cast_mul]
  ring

#print axioms repair_red
#print axioms encoded_red
#print axioms encoded_cost
#print axioms rank_repair
#print axioms rank_middle
#print axioms encoded_rank
end WittABC.H16.Encoding
