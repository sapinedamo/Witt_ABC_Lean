import WittABC.ExcessMultiplicities.Common
import WittABC.ExcessMultiplicities.Reassign
import WittABC.ExcessMultiplicities.Score
import WittABC.ExcessMultiplicities.Indices

/-! Height, Lemma 8.1. Choose a single set for the three entries.
The argument works with every nonnegative deletion budget up to the floor. -/
namespace WittABC.Excess
open Real Finset WittABC.Height
set_option maxHeartbeats 1000000

theorem separatedBlocks {r x y : ℕ} {E : Finset ℕ} (hE : E ⊆ Icc 2 r)
    (hx : x.Coprime y) (a : ThinFactors x E) (b : ThinFactors y E) : thinSeparated a b := by
  intro i hi j hj
  exact Nat.Coprime.of_dvd (blockDvd a hi (lt_of_lt_of_le (by decide : 0 < 2)
    (mem_Icc.mp (hE hi)).1)) (blockDvd b hj (lt_of_lt_of_le (by decide : 0 < 2)
    (mem_Icc.mp (hE hj)).1)) hx

theorem selectUpTo (t : Triple) {r d : ℕ} (hr : 2 ≤ r)
    (hd : (d : ℚ) ≤ ∑ e ∈ range (r+1), weight r e) :
    Selection t r (d+1) := by
  have hd' : d+1 ≤ r := by
    have h := hd.trans (sum_le_sum (s := range (r+1)) (fun i _ => (weightBounds r i).2))
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
    have ht : (d:ℚ) < r := by linarith [show (2:ℚ) ≤ r by exact_mod_cast hr]
    exact Nat.succ_le_of_lt (by exact_mod_cast ht)
  let L := fun e => log (u r t.a e) + log (u r t.b e) + log (u r t.c e)
  obtain ⟨m, hb, hn, h0, h1, hc, hl⟩ := commonMarks hr hd L
  obtain ⟨E, hE, hcard, hf⟩ := chooseIndices hr hd' m hb hn h0 h1 hc
  let f := fun e => e - m e
  obtain ⟨a, ha⟩ := reassign hr t.a_pos.ne' f hf hE
  obtain ⟨b, hb'⟩ := reassign hr t.b_pos.ne' f hf hE
  obtain ⟨c, hc'⟩ := reassign hr (Nat.cast_ne_zero.mp t.c_pos.ne') f hf hE
  refine ⟨⟨E, hE, hcard, a, b, c, separatedBlocks hE t.coprime a b,
    separatedBlocks hE (pairwise t).1 a c, separatedBlocks hE (pairwise t).2 b c⟩, ?_⟩
  change _ ≤ thinPoints a + thinPoints b + thinPoints c
  rw [ha, hb', hc', ← sum_add_distrib, ← sum_add_distrib]
  apply (combinedSlack t hr).trans
  calc
    _ ≤ ∑ e ∈ Icc 1 r, ((e : ℝ)-1-(m e : ℝ)) * L e := by
      simp only [sub_mul, sum_sub_distrib]
      exact sub_le_sub le_rfl hl
    _ = _ := by
      refine sum_congr rfl fun e he => ?_
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp he
      have hm : m e ≤ e := (hb e (by omega)).trans hlo
      unfold L f
      rw [Nat.cast_sub hm]
      ring

def deletionBudget (r : ℕ) : ℕ :=
  (1 + (∑ e ∈ range (r+1), weight r e).floor : ℤ).toNat

/-- Lemma 8.1 including r = 2. The extra zero slots at 0, 1 and r do not
affect the sum. Every retained family is indexed by exactly the same set. -/
theorem selection (t : Triple) {r : ℕ} (hr : 2 ≤ r) :
    Selection t r (deletionBudget r) := by
  let q := ∑ e ∈ range (r+1), weight r e
  have hn : 0 ≤ q := sum_nonneg (fun i _ => (weightBounds r i).1)
  have hq : 0 ≤ q.floor := Rat.le_floor_iff.mpr (by simpa using hn)
  have hd : (q.floor.toNat : ℚ) ≤ q := by
    have he : (q.floor.toNat : ℚ) = (q.floor : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hq
    rw [he]
    exact Rat.floor_le q
  have eq : deletionBudget r = q.floor.toNat+1 := by
    change (1 + q.floor).toNat = _
    omega
  rw [eq]
  exact selectUpTo t hr hd

theorem selectedH16 (t : Triple) : Selection t rowH16.r H16count := by
  have eq : H16count = deletionBudget 56886 := by
    unfold H16count deletionBudget
    rw [blockTotal (by decide : 2 ≤ 56886) (by decide : 56886 ≤ 2^16+1)]
  rw [eq]
  exact selection t (by decide : 2 ≤ 56886)

/-- No selection hypothesis remains. Arithmetic exclusion and its true
cost at the reduced coordinate count still have to be supplied. -/
theorem height525495 (t : Triple) (hab : t.a ≤ t.b) {k κ : ℕ} (hk : 4 ≤ k)
    {B : ℝ} (hb : 2 ≤ B) (hcost : B ≤ (2 : ℝ)^(rowH16.J rowH16.deleted))
    (exclude : B ≤ t.H →
      ¬ ReducedRows t rowH16.r rowH16.deleted rowH16.d rowH16.s k rowH16.N κ) :
    (t.c : ℝ) < max (tower 3 525.495) ((t.rad : ℝ) ^ (42/41 : ℝ)) :=
  reduced525495 t hab hk hb hcost (selectedH16 t) exclude

#print axioms separatedBlocks
#print axioms selectUpTo
#print axioms selection
#print axioms selectedH16
#print axioms height525495
end WittABC.Excess
