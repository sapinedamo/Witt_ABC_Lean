import WittABC.H16.Groups

/-! Distinguished integral point for the polynomial probe, including
the two signed blocks. Uses the unsigned digit method of ProbesDigits. -/
noncomputable section
namespace WittABC.H16
open Real OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.ABC.Rational.Probes
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Classical OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxHeartbeats 2000000

theorem signedExpansion {n : ℕ} {w : ℝ} (u : ℤ)
    (hu : |(u:ℝ)| < exp (n*w)) :
    ∃ b : Fin n → ℤ, (∀ j, |(b j : ℝ)| ≤ exp w + 1) ∧
      ∑ j, b j * (Digits.base w : ℤ)^j.val = u := by
  have h : (u.natAbs : ℝ) < exp (n*w) := by simpa using hu
  have hu' : u.natAbs < Digits.base w ^ n := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    refine h.trans_le ?_
    rw [exp_nat_mul,Nat.cast_pow]
    exact pow_le_pow_left₀ (exp_pos w).le (Nat.le_ceil _) _
  obtain ⟨c,hc⟩ := finFunctionFinEquiv.surjective (⟨u.natAbs,hu'⟩ : Fin (Digits.base w ^ n))
  have he := congr_arg Fin.val hc
  rw [finFunctionFinEquiv_apply] at he
  have hs : ∑ j, ((c j).val:ℤ) * (Digits.base w : ℤ)^j.val = (u.natAbs:ℤ) := by
    exact_mod_cast he
  have hb (j) : |((c j).val:ℝ)| ≤ exp w + 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (Nat.cast_le.mpr (c j).isLt.le).trans (Digits.base_le _)
  by_cases h0 : 0 ≤ u
  · exact ⟨fun j => (c j).val,hb,hs.trans (by rw [Int.natCast_natAbs,abs_of_nonneg h0])⟩
  · refine ⟨fun j => -((c j).val:ℤ),fun j => by simpa using hb j,?_⟩
    simp only [neg_mul,Finset.sum_neg_distrib,hs,Int.natCast_natAbs,
      abs_of_neg (lt_of_not_ge h0),neg_neg]

variable (t : Upstream.Ordered)

theorem distinguished :
    ∃ z : Coord (widths t) → ℤ, Valid (read z) ∧
      (∀ i x, eval z ((digitForm t).g i x) = ((factor t i).g x : ℤ)) ∧
      (∀ i, entry (read z) i = (t.val i : ℤ)) ∧
      (∀ j, |(z j:ℝ)| ≤ exp (unitCost t) + 1) := by
  obtain ⟨v,hv,hvb⟩ := boundedBezout t
  let value : Slot levels → ℤ := Sum.elim (fun a => (factor t a.1).g a.2) v
  have hsmall (i : Slot levels) : |(value i:ℝ)| < exp (widths t i * unitCost t) := by
    rcases i with ⟨j,x⟩ | l
    · change |(↑(↑((factor t j).g x) : ℤ) : ℝ)| < _
      rw [Int.cast_natCast,abs_of_nonneg (by positivity), ← log_lt_log_iff
        (Nat.cast_pos.mpr ((factor t j).pos x)) (exp_pos _),log_exp,← div_lt_iff₀ (unitPos t)]
      simp only [widths,Nat.cast_add,Nat.cast_one]
      exact Nat.lt_floor_add_one _
    · refine (hvb l).trans_lt ?_
      rw [← log_lt_log_iff (Nat.cast_pos.mpr t.cpos) (exp_pos _),log_exp]
      change t.H < ((digits+1:ℕ):ℝ) * unitCost t
      rw [Nat.cast_add,Nat.cast_one,add_mul,recoverHeight,one_mul]
      exact lt_add_of_pos_right _ (unitPos t)
  choose b hb hr using fun i => signedExpansion (value i) (hsmall i)
  let z : Coord (widths t) → ℤ
    | none => Digits.base (unitCost t)
    | some a => b a.1 a.2
  have hz : read z = value := funext hr
  have ha (i) : entry (read z) i = (t.val i : ℤ) := by
    rw [hz,← (factor t i).prod_pow,Nat.cast_prod]
    simp only [entry,value,Sum.elim_inl,Nat.cast_pow,powIdx]
  refine ⟨z,⟨fun i => by rw [ha]; exact_mod_cast (entriesPos t i).ne',?_,?_⟩,
    fun i x => by rw [evalDigit,hz]; rfl,ha,?_⟩
  · rw [ha,ha,ha]
    exact_mod_cast t.add
  · rw [ha,ha,hz]
    exact hv
  · rintro (_|⟨i,j⟩)
    · change |(↑(↑(Digits.base (unitCost t)):ℤ):ℝ)| ≤ _
      rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
      exact Digits.base_le _
    · exact hb i j

end WittABC.H16
