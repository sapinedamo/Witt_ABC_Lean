import WittABC.H16.PrimitiveDefs

/-! Transport 6.1. Remove the residue prime from the modulus,
then choose a positive representative in a bounded interval. -/
namespace WittABC.H16
set_option maxHeartbeats 1200000

variable {a b c x y d M : ℤ} {p s : ℕ}

theorem copCongr (h : IsCoprime a M) (e : b ≡ a [ZMOD M]) : IsCoprime b M := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp e.symm
  rw [show b = a + M*k by linarith]
  exact h.add_mul_left_left _

theorem dvdCongr (h : M ∣ a) (e : a ≡ b [ZMOD M]) : M ∣ b := by
  simpa using dvd_add (Int.modEq_iff_dvd.mp e) h

theorem avoid (hp : p.Prime) (hs : 0 < s) (hy : 0 < y)
    (hd : IsCoprime d y) (hx : (p:ℤ) ∣ y → IsCoprime x (p:ℤ)) :
    ∃ t : ℤ, IsCoprime (x + (p:ℤ)^s*d*t) y := by
  lift y to ℕ using hy.le
  have hy' : y ≠ 0 := by omega
  have make (q : ℤ) (h : IsCoprime ((p:ℤ)^s*d) q) :
      ∃ t : ℤ, IsCoprime (x + (p:ℤ)^s*d*t) q := by
    obtain ⟨u,v,hu⟩ := h
    refine ⟨u*(1-x),copCongr isCoprime_one_left ?_⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨v*(1-x), by linear_combination (x-1) * hu⟩
  by_cases hpy : (p:ℤ) ∣ (y:ℤ)
  · let q := y / p ^ y.factorization p
    have hq : (q:ℤ) ∣ (y:ℤ) := by exact_mod_cast (Nat.ordCompl_dvd y p)
    have hc : IsCoprime (p:ℤ) (q:ℤ) := (Nat.coprime_ordCompl hp hy').isCoprime
    obtain ⟨t,ht⟩ := make q (hc.pow_left.mul_left (hd.of_isCoprime_of_dvd_right hq))
    have hpt : IsCoprime (x + (p:ℤ)^s*d*t) (p:ℤ) := by
      rw [mul_assoc]
      apply copCongr (hx hpy)
      exact Int.ModEq.of_dvd (dvd_pow_self _ hs.ne') (by
        rw [Int.modEq_iff_dvd]
        exact ⟨-(d*t),by ring⟩)
    have he : (p:ℤ)^y.factorization p * (q:ℤ) = y := by
      exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self y p
    exact ⟨t,he ▸ (hpt.pow_right (n := y.factorization p)).mul_right ht⟩
  · have hpy' : ¬p ∣ y := by exact_mod_cast hpy
    exact make y (((hp.coprime_iff_not_dvd.mpr hpy').isCoprime.pow_left).mul_left hd)

theorem rep (x : ℤ) (hm : 0 < M) :
    ∃ z, z ≡ x [ZMOD M] ∧ M < z ∧ z ≤ 3*M := by
  refine ⟨x % M + M*2,?_,by have := Int.emod_nonneg x hm.ne'; omega,
    by have := Int.emod_lt_of_pos x hm; omega⟩
  exact Int.ModEq.trans (by
    rw [Int.modEq_iff_dvd]; exact ⟨-2,by ring⟩) (Int.mod_modEq x M)

theorem lifted (hp : p.Prime) (hs : 0 < s) (hy : 0 < y) (hd : 0 < d)
    (hdc : IsCoprime d y) (hx : (p:ℤ) ∣ y → IsCoprime x (p:ℤ)) :
    ∃ z, z ≡ x [ZMOD (p:ℤ)^s*d] ∧ IsCoprime z y ∧ y < z ∧ z ≤ 3*((p:ℤ)^s*d*y) := by
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  obtain ⟨t,ht⟩ := avoid hp hs hy hdc hx
  have hm : 0 < (p:ℤ)^s*d := by positivity
  obtain ⟨z,hz,hlo,hhi⟩ := rep (x + (p:ℤ)^s*d*t) (mul_pos hm hy)
  refine ⟨z, (Int.ModEq.of_dvd (dvd_mul_right _ _) hz).trans ?_,
    copCongr ht (Int.ModEq.of_dvd (dvd_mul_left _ _) hz),?_,hhi⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨-t,by ring⟩
  · exact lt_of_le_of_lt (le_mul_of_one_le_left hy.le (show 1 ≤ (p:ℤ)^s*d by omega)) hlo

#print axioms copCongr
#print axioms dvdCongr
#print axioms avoid
#print axioms rep
#print axioms lifted
end WittABC.H16