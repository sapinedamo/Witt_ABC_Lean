import WittABC.Campana.WeightTools334
import WittABC.Campana.Slots334

/-! Campana, Lemma 3.3 and §3.4. Both coefficient projections of the
actual grouped Witt monomials meet the normalized support bounds. -/
noncomputable section
namespace WittABC.Campana.OneRow
open MvPolynomial Real Finset
open ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {m x : Fin 3 → ℕ} {p : ℕ} [Fact p.Prime]

private def PairWt (ω : Slot m → ℝ) (t : ℝ) (u : WittVector p (RingAt m p)) : Prop :=
  Wt p ω (t/p) (u.coeff 0) ∧ Wt p ω t (u.coeff 1)

namespace PairWt
variable {ω : Slot m → ℝ} {t s : ℝ} {u v : WittVector p (RingAt m p)}

private theorem one : PairWt ω 0 (1 : WittVector p (RingAt m p)) := by
  constructor
  · simp only [WittVector.one_coeff_zero, zero_div]
    exact Wt.one
  · simp

private theorem mul (hu : PairWt ω t u) (hv : PairWt ω s v) :
    PairWt ω (t+s) (u*v) := by
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  constructor
  · rw [WittVector.mul_coeff_zero, add_div]
    exact hu.1.mul hv.1
  · rw [mul_one_char]
    have a := hu.1.pow p
    have b := hv.1.pow p
    rw [mul_div_cancel₀ _ hp] at a b
    exact (a.mul hv.2).add ((b.mul hu.2).mono (add_comm _ _).le)

private theorem pow (hu : PairWt ω t u) (n : ℕ) : PairWt ω (n*t) (u^n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, pow_zero]
    exact one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hu

private theorem prod {α : Type} (s : Finset α) {f : α → WittVector p (RingAt m p)}
    {r : α → ℝ} (h : ∀ j ∈ s, PairWt ω (r j) (f j)) :
    PairWt ω (∑ j ∈ s, r j) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [sum_empty, prod_empty]
    exact one
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem basic (i : Slot m) : PairWt ω (ω i)
    (aevalIdentity p (fun _ : Slot m => 2) (PrimeFieldClosure p) i) := by
  constructor
  · erw [aevalIdentity, WittVector.coeff_mk, dite_eq_left (Nat.zero_lt_succ 1)]
    exact Wt.X₀ i
  · erw [aevalIdentity, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_self 1)]
    exact Wt.X₁ i (Fact.out : p.Prime).pos

end PairWt

theorem wt_group (p : ℕ) [Fact p.Prime] (ω : Slot m → ℝ) (i : Fin 3) {t : ℝ}
    (h : (∑ j : Fin (m i), ((m i + j.val : ℕ) : ℝ) * ω ⟨i,j⟩) ≤ t) :
    Wt p ω (t/p) (base m p i) ∧ Wt p ω t (slotOne m p i) := by
  have hh : PairWt ω (∑ j : Fin (m i), ((m i + j.val : ℕ) : ℝ) * ω ⟨i,j⟩)
      (aeval (aevalIdentity p (fun _ : Slot m => 2) (PrimeFieldClosure p)) (mono m i)) := by
    rw [mono, map_prod]
    apply PairWt.prod
    intro j _
    rw [map_pow, aeval_X]
    exact (PairWt.basic _).pow _
  erw [← mono_zero m p i]
  exact ⟨hh.1.mono (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)), hh.2.mono h⟩

private theorem unit_group (hm : Signature m) (p : ℕ) [Fact p.Prime] (i : Fin 3) :
    Wt p 1 (22/p) (base m p i) ∧ Wt p 1 22 (slotOne m p i) := by
  apply wt_group
  have h : m i = 3 ∨ m i = 4 := by have := hm.lower i; have := hm.upper i; omega
  simp only [Pi.one_apply, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((m i + j : ℕ):ℝ))]
  rcases h with h|h <;> rw [h] <;> norm_num [sum_range_succ]

private theorem unit_group_one (hm : Signature m) (p : ℕ) [Fact p.Prime] :
    Wt p 1 (12/p) (base m p 1) ∧ Wt p 1 12 (slotOne m p 1) := by
  apply wt_group
  have h : m 1 = 3 := by rcases hm with rfl|rfl <;> rfl
  simp only [Pi.one_apply, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((m 1 + j : ℕ):ℝ)), h]
  norm_num [sum_range_succ]

theorem baseWt (hm : Signature m) (p : ℕ) [Fact p.Prime] (i : Fin 3) :
    Wt p 1 (22/p) (base m p i) := (unit_group hm p i).1

theorem slotWt (hm : Signature m) (p : ℕ) [Fact p.Prime] (i : Fin 3) :
    Wt p 1 22 (slotOne m p i) := (unit_group hm p i).2

theorem baseWt1 (hm : Signature m) (p : ℕ) [Fact p.Prime] :
    Wt p 1 (12/p) (base m p 1) := (unit_group_one hm p).1

theorem slotWt1 (hm : Signature m) (p : ℕ) [Fact p.Prime] :
    Wt p 1 12 (slotOne m p 1) := (unit_group_one hm p).2

theorem log_group (hm : Signature m) (hf : ∀ i, Full (m i) (x i))
    (p : ℕ) [Fact p.Prime] (i : Fin 3) :
    let t := log (x i) / (72 * log (x 2))
    Wt p (input m x).weight (t/p) (base m p i) ∧ Wt p (input m x).weight t (slotOne m p i) := by
  apply wt_group
  simp only [input, div_eq_mul_inv, ← mul_assoc, ← sum_mul,
    log_coord_product (hf i) (by have := hm.lower i; omega), le_refl]
end WittABC.Campana.OneRow
