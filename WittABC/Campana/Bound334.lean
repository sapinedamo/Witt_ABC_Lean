import WittABC.Campana.Jets334
import WittABC.Campana.Determinant334

/-! Campana Theorem 3.1 at (3,3,4). Explicit residual polynomial
membership statement. All three placements are covered. -/
noncomputable section
namespace WittABC.Campana.OneRow
open ArithmeticProofFramework Project11 Real ResidueGeometry
open Determinant

set_option maxHeartbeats 1200000
private theorem cast_cost {b J : ℕ} (h : Fits (b+2) J) : (b:ℝ) ≤ 2 ^ J := by
  have hi : b ≤ 2^J := Nat.le_trans (Nat.le_add_right _ 2) h
  exact_mod_cast hi

theorem log_bound (source : Uniform) (jets : JetMembership)
    {m x : Fin 3 → ℕ} (hm : Signature m) (hf : ∀ i, Full (m i) (x i))
    (hs : x 0 + x 1 = x 2) (hab : Nat.Coprime (x 0) (x 1)) :
    log (x 2) < 2 ^ heightExponent 10 930 := by
  have cost := cast_cost campanaCost
  by_contra! bad
  have hJ : (budget 10 1 2 930 : ℝ) ≤ 72 * log (x 2) :=
    (cost.trans bad).trans (by linarith [log_natCast_nonneg (x 2)])
  obtain ⟨p,hp,havoid,hp',vanish⟩ := (input m x).prime source hm.card (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) (by decide) hJ (oneRow hm hf hs hab)
  obtain ⟨T, hT⟩ := exists_integral_carry hp.out
  let c := T.map (Int.castRingHom (PrimeFieldClosure p))
  have hc := carry_derivative (PrimeFieldClosure p) hp.out.pos hT
  obtain ⟨a,b,d,D,hD⟩ := orders hm hp'
  have member := jets m x hm hf hs p hp' T hT a b d D hD
  have ⟨ha,hb,hd,ht,he,_⟩ := hD
  obtain ⟨A,B,hA,hB,hx,hz,hA',hB',hx',hz',hne⟩ := exists_pair (p := p)
    (m := D-b) (n := D-2*p) (by omega) (by omega) (by omega) (by omega) ha hd c hc
  let f := (input m x).atPoint 2 p
  have hNZ : (x 0 : PrimeFieldClosure p) * x 1 * x 2 ≠ 0 := by
    have h := mt (CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p (input m x).avoid).mp havoid
    simpa [input] using h
  obtain ⟨hxy,hz0⟩ := mul_ne_zero_iff.mp hNZ
  obtain ⟨hx0,hy0⟩ := mul_ne_zero_iff.mp hxy
  have hbase (i : Fin 3) : f (base m p i) = (x i : PrimeFieldClosure p) := base_eval m p hm hf i
  have hy : f (base m p 1) ≠ 0 := by rwa [hbase]
  let z := f (base m p 0) / f (base m p 1)
  have zn : z ≠ 0 := div_ne_zero (by rwa [hbase]) hy
  have zp : z+1 ≠ 0 := by
    unfold z
    rw [div_add_one hy, hbase, hbase, ← Nat.cast_add, hs]
    exact div_ne_zero hz0 hy0
  let L := f (alternating m p) / f (base m p 1)^(2*p)
  have kill (e : ℕ) (he' : e = D ∨ e = D+1) (U V : Polynomial (PrimeFieldClosure p))
      (hu : U.natDegree ≤ e-b) (hv : V.natDegree ≤ e-2*p)
      (h₀ : Polynomial.X^a ∣ U) (h₂ : (Polynomial.X+1)^d ∣ U + c*V) :
      (U.eval z + V.eval z * L)^24 = 0 := by
    have hv' := vanish _ (member e he' U V hu hv h₀ h₂)
    change f (lifted m p e U V ^ 24) = 0 at hv'
    rw [map_pow, eval_lifted m p (by omega : 2*p ≤ e) f hy (by omega : U.natDegree ≤ e) hv,
      mul_pow] at hv'
    exact (mul_eq_zero.mp hv').resolve_right (pow_ne_zero _ (pow_ne_zero _ hy))
  rcases hne z zn zp L with h|h
  · exact h (kill D (.inl rfl) A B hA hB hx hz)
  · exact h (kill (D+1) (.inr rfl) _ _ (by omega : (secondConstant p A B).natDegree ≤ D+1-b)
      (by omega : (secondLinear B).natDegree ≤ D+1-2*p) hx' hz')

theorem campana53449 (source : Uniform) (jets : JetMembership)
    {a b c : ℕ} (hs : PrimitiveSum a b c) (ha : Full 3 a) (hb : Full 3 b) (hc : Full 4 c) :
    ((max (max a b) c : ℕ) : ℝ) < tower 3 53.449 := by
  apply cap334 (by exact_mod_cast (show 0 < max (max a b) c from
    lt_of_lt_of_le hc.1 (le_max_right _ _)))
  obtain ⟨hab,hac,hbc,h|h|h⟩ := hs
  · rw [show max (max a b) c = c by omega]
    apply log_bound source jets (x := ![a,b,c]) (m := ![3,3,4]) (.inl rfl) _ h hab
    intro i; fin_cases i <;> assumption
  · rw [show max (max a b) c = b by omega]
    apply log_bound source jets (x := ![c,a,b]) (m := ![4,3,3]) (.inr rfl) _
      ((Nat.add_comm c a).trans h) hac.symm
    intro i; fin_cases i <;> assumption
  · rw [show max (max a b) c = a by omega]
    apply log_bound source jets (x := ![c,b,a]) (m := ![4,3,3]) (.inr rfl) _
      ((Nat.add_comm c b).trans h) hbc.symm
    intro i; fin_cases i <;> assumption

#print axioms log_bound
#print axioms campana53449
end WittABC.Campana.OneRow
