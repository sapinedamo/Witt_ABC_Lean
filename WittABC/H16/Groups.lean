import WittABC.H16.Fixed
import WittABC.H16.PrimitiveBezout
import OAI.NumberTheory.ABC.Rational.ProbesGrouping
import OAI.NumberTheory.ABC.Rational.ProbesDigits
import Mathlib.Algebra.BigOperators.Field

/-! Transport §§6 and 7. Group the actual triple, choose the exact digit
lengths and write the three entries and the signed Bézout data in one base.
The factorization and its log cost use OpenAI's ProbesGrouping. -/
noncomputable section
namespace WittABC.H16
open Real OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.ABC.Rational.Probes
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Classical OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option exponentiation.threshold 512
set_option maxHeartbeats 2000000

theorem digits_large : 10^20 ≤ digits ∧ 10^12 * len^4 ≤ digits := by
  have h := len_ge
  have hs : 1 ≤ len := by omega
  have ha : len^5 ≤ digits :=
    (Nat.pow_le_pow_right hs (by decide : 5 ≤ 300)).trans digit_scale.1
  have hb : len ≤ len^5 := le_self_pow₀ hs (by decide)
  have he := Nat.mul_le_mul_right (len^4) (show 10^12 ≤ len by omega)
  rw [← pow_succ'] at he
  exact ⟨by omega,he.trans ha⟩

theorem levels_pos : 0 < levels := pow_pos (by have := len_ge; omega) _

theorem entriesPos (t : Upstream.Ordered) (i : Fin 3) : 0 < t.val i := by
  fin_cases i
  · exact t.apos
  · exact t.bpos
  · exact t.cpos

theorem entriesLe (t : Upstream.Ordered) (i : Fin 3) : log (t.val i) ≤ t.H := by
  apply log_le_log (by exact_mod_cast entriesPos t i)
  apply Nat.cast_le.mpr
  fin_cases i
  · exact t.ab.trans t.bc.le
  · exact t.bc.le
  · exact le_rfl

theorem entriesCoprime (t : Upstream.Ordered) :
    Pairwise (fun i j => (t.val i).Coprime (t.val j)) := by
  have hac : t.a.Coprime t.c := by rw [← t.add]; exact Nat.coprime_self_add_right.mpr t.cop
  have hbc : t.b.Coprime t.c := by rw [← t.add]; exact Nat.coprime_add_self_right.mpr t.cop.symm
  intro i j h
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact t.cop
  · exact hac
  · exact t.cop.symm
  · exact (h rfl).elim
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact (h rfl).elim

variable (t : Upstream.Ordered)

def factor (i : Fin 3) : Factors levels (t.val i) :=
  Classical.choice (exists_factors levels_pos (entriesPos t i))

def totalCost : ℝ := ∑ i, ∑ x, log ((factor t i).g x)
def unitCost : ℝ := t.H / digits

theorem digitPos : 0 < (digits:ℝ) := by exact_mod_cast (show 0 < digits by have := digits_large.1; omega)

theorem unitPos : 0 < unitCost t := div_pos t.H_pos digitPos
theorem recoverHeight : (digits:ℝ)*unitCost t = t.H := mul_div_cancel₀ _ digitPos.ne'

theorem group_bound : totalCost t ≤ t.R + 3*t.H/levels := by
  have hc : (t.a * t.b).Coprime t.c :=
    (entriesCoprime t (by decide : (0:Fin 3) ≠ 2)).mul_left
      (entriesCoprime t (by decide : (1:Fin 3) ≠ 2))
  have hr : ∑ i, log (OAI.NumberTheory.ABC.radical (t.val i)) = t.R := by
    rw [Fin.sum_univ_three,OAI.NumberTheory.ABC.Rational.Triple.R,
      log_radical_mul hc,log_radical_mul t.cop]
    rfl
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => (factor t i).overhead.trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right (entriesLe t i) (Nat.cast_nonneg levels)))
  rw [Finset.sum_add_distrib,hr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_div_assoc] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

theorem deficitCost (ht : t.R ≤ (1-1/42)*t.H) :
    totalCost t ≤ (41/42 + 0.000000001)*t.H := by
  have hs : (10:ℝ)^40 ≤ len := by exact_mod_cast len_ge
  have hl : (10:ℝ)^80 ≤ levels := by
    unfold levels
    rw [Nat.cast_pow]
    exact (show (10:ℝ)^80 = (10^40)^2 by ring).le.trans (pow_le_pow_left₀ (by norm_num) hs _)
  have hd : 3 / (levels:ℝ) ≤ 0.000000001 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have he := group_bound t
  rw [mul_div_right_comm] at he
  linarith only [ht,he,mul_le_mul_of_nonneg_right hd t.H_pos.le]

def widths : Slot levels → ℕ
  | .inl (i,x) => ⌊log ((factor t i).g x) / unitCost t⌋₊ + 1
  | .inr _ => digits + 1

theorem widths_ok (i : Slot levels) : 0 < widths t i ∧ widths t i ≤ digits+1 := by
  rcases i with ⟨j,x⟩ | l
  · refine ⟨Nat.succ_pos _,Nat.succ_le_succ (Nat.floor_le_of_le ?_)⟩
    rw [div_le_iff₀ (unitPos t),recoverHeight]
    exact ((factor t j).log_le x).trans (entriesLe t j)
  · exact ⟨Nat.succ_pos _,le_rfl⟩

theorem blockDegree (i : Fin 3) :
    (↑(∑ x, powIdx x * widths t (.inl (i,x))) : ℝ) * unitCost t ≤
      log (t.val i) + (len:ℝ)^4 * unitCost t := by
  rw [Nat.cast_sum,Finset.sum_mul,← (factor t i).sum_log]
  have hsum : (∑ x : Fin levels, (powIdx x : ℝ)) ≤ (len:ℝ)^4 := by
    apply le_trans (Finset.sum_le_sum fun x _ => (Nat.cast_le (α:=ℝ)).mpr (powIdx_le x))
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    unfold levels
    rw [Nat.cast_pow]
    exact le_of_eq (by ring)
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum (unitPos t).le))
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hw := Nat.floor_le (div_nonneg ((factor t i).log_nonneg x) (unitPos t).le)
  rw [le_div_iff₀ (unitPos t)] at hw
  simp only [widths,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (powIdx x) : (0:ℝ) ≤ powIdx x)]

def digitForm : Form (Coord (widths t)) levels where
  g i x := Digits.poly none (fun j : Fin (widths t (.inl (i,x))) => some ⟨.inl (i,x),j⟩)
  n i x := widths t (.inl (i,x))
  K := Finset.univ.sup fun i => ∑ x, powIdx x * widths t (.inl (i,x))
  deg _ _ := Digits.degree _ _
  bound i := Finset.le_sup (f := fun j => ∑ x, powIdx x * widths t (.inl (j,x))) (Finset.mem_univ i)

theorem formK : (digitForm t).K ≤ digits + len^4 := by
  change Finset.univ.sup (fun i => ∑ x, powIdx x * widths t (.inl (i,x))) ≤ _
  apply Finset.sup_le
  intro i _
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [← mul_le_mul_iff_left₀ (unitPos t),Nat.cast_add,Nat.cast_pow,add_mul,recoverHeight]
  exact (blockDegree t i).trans (add_le_add (entriesLe t i) le_rfl)

theorem evalDigit (z : Coord (widths t) → ℤ) (i : Fin 3) (x : Fin levels) :
    eval z ((digitForm t).g i x) = read z (.inl (i,x)) := by
  simp [digitForm,Digits.poly,read]

theorem normDigit (i : Fin 3) (x : Fin levels) :
    ‖(digitForm t).g i x‖ ≤ exp ((digitForm t).n i x) := by
  exact (Digits.norm_le _ _).trans ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans
    (add_one_le_exp _))

end WittABC.H16
