import WittABC.H16.DecoderCostLocal

/-! Telescoping common steps over an actual sequence of transport matrices.
Each step is composed with the prefix on the right and the suffix on the
left. The certificate consists of its two local ranks alone. -/
noncomputable section
namespace WittABC.H16.DecoderCost
open Finset Matrix Real
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.MatrixApprox
open WittABC.TensorTransfer WittABC.StackPrice
open scoped Classical
set_option maxHeartbeats 220000


variable {k D B V : Type} [Field k]
  [Fintype D] [Fintype B] [Fintype V]
  (T : ℕ → Matrix D D k) (f : ℕ → D → Matrix V B k)
  (d : ℕ → ℝ) {s : ℝ}

def travel : ℕ → Matrix D D k
  | 0 => 1
  | j+1 => T j * travel j

theorem splitPath (n : ℕ)
    (hc : ∀ j < n, Cuts D s (d j) (delta (T j) (f j) (f (j+1)))) :
    ∃ P : Fin n → D → D → Matrix V B k,
      (∀ y x, ∑ i, P i y x = travel T n y x • (f 0 x - f n y)) ∧
      (∀ i, Cuts D s (d i.val) (P i)) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_, fun i => Fin.elim0 i⟩
    intro y x
    by_cases h : y = x <;> simp [travel, Matrix.one_apply, h]
  | succ n ih =>
    obtain ⟨P,hP,hC⟩ := ih (fun j hj => hc j (by omega))
    let L : Fin n → D → D → Matrix V B k := fun i => push (T n) (P i)
    let R := pull (delta (T n) (f n) (f (n+1))) (travel T n)
    let Q : Fin (n+1) → D → D → Matrix V B k :=
      Fin.snoc (α := fun _ => D → D → Matrix V B k) L R
    have hL (i : Fin n) : Q i.castSucc = L i := by simp only [Q,Fin.snoc_castSucc]
    have hR : Q (Fin.last n) = R := by simp only [Q,Fin.snoc_last]
    refine ⟨Q, ?_, ?_⟩
    · intro y x
      rw [Fin.sum_univ_castSucc, hR, travel, Matrix.mul_apply, Finset.sum_smul]
      simp only [hL,L,R,push,pull,delta]
      rw [Finset.sum_comm]
      simp_rw [← Finset.smul_sum, hP]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_smul, ← mul_smul, mul_comm (travel T n i x), ← smul_add,
        sub_add_sub_cancel]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hR]
        have h := hc n (by omega)
        exact ⟨pull_hor _ h.1,pull_vert _ h.2⟩
      · rw [hL]
        exact ⟨push_hor _ (hC j).1,push_vert _ (hC j).2⟩

#print axioms splitPath
end WittABC.H16.DecoderCost
