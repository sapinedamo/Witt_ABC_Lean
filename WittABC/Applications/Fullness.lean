import WittABC.Campana.Hyperbolic
import WittABC.ExcessMultiplicities.Rows
import WittABC.ABC.Effective

/-! Transport §14. Radical saving, including weak fullness and arbitrary order. -/
namespace WittABC.Campana
open Real Finset

theorem Full.radicalPow {m x : ℕ} (h : Full m x) : (radical x)^m ∣ x := by
  unfold radical
  rw [← prod_pow]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization h.1.ne']
  refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  obtain ⟨pr,dvdx,hx⟩ := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow _ ((pr.pow_dvd_iff_le_factorization hx).mp (h.2 p pr dvdx))

theorem Full.logRad {m x c : ℕ} (h : Full m x) (hm : 0 < m) (hc : x ≤ c) :
    log (radical x) ≤ (1 / (m:ℝ)) * log c := by
  have hpos : 0 < (radical x : ℝ) := by
    unfold radical
    exact_mod_cast prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hl := Real.log_le_log (pow_pos hpos m)
    (by exact_mod_cast (Nat.le_of_dvd h.1 h.radicalPow).trans hc : (radical x:ℝ)^m ≤ c)
  rw [Real.log_pow] at hl
  rw [one_div, le_inv_mul_iff₀ (by exact_mod_cast hm : 0 < (m:ℝ))]
  exact hl

theorem anyOrder {u v w : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 2 ≤ w)
    (h : (1:ℝ)/u + 1/v + 1/w < 1) :
    (1:ℝ)/u + 1/v + 1/w ≤ 41/42 := by
  have ordered (a b c : ℕ) (ha : 2 ≤ a) (ab : a ≤ b) (bc : b ≤ c)
      (eq : (1:ℝ)/u + 1/v + 1/w = 1/a + 1/b + 1/c) :
      (1:ℝ)/u + 1/v + 1/w ≤ 41/42 := by
    rw [eq] at h ⊢
    exact deficit (u := a) (v := b) (w := c) ⟨ha,ab,bc,h⟩
  rcases le_total u v with huv|hvu
  · rcases le_total v w with hvw|hwv
    · exact ordered u v w hu huv hvw rfl
    rcases le_total u w with huw|hwu
    · exact ordered u w v hu huw hwv (by ring)
    · exact ordered w u v hw hwu huv (by ring)
  · rcases le_total u w with huw|hwu
    · exact ordered v u w hv hvu huw (by ring)
    rcases le_total v w with hvw|hwv
    · exact ordered v w u hv hvw hwu (by ring)
    · exact ordered w v u hw hwv hvu (by ring)

theorem hyperbolicSaving (t : Triple) {u v w : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hw : 2 ≤ w) (h : (1:ℝ)/u + 1/v + 1/w < 1)
    (ha : Full u t.a) (hb : Full v t.b) (hc : Full w t.c) : t.deficit (1/42) := by
  have ta : t.a ≤ t.c := t.sum ▸ Nat.le_add_right t.a t.b
  have tb : t.b ≤ t.c := t.sum ▸ Nat.le_add_left t.b t.a
  unfold Triple.deficit Triple.H
  rw [Excess.tripleRadical]
  calc
    _ ≤ 1/(u:ℝ)*log t.c + 1/(v:ℝ)*log t.c + 1/(w:ℝ)*log t.c :=
      add_le_add (add_le_add (ha.logRad (by omega) ta) (hb.logRad (by omega) tb))
        (hc.logRad (by omega) le_rfl)
    _ = ((1:ℝ)/u + 1/v + 1/w)*log t.c := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [anyOrder hu hv hw h])
      (Real.log_natCast_nonneg _)

theorem hyperbolic1561 (transfer : Transport.PairTransfer) (t : Triple)
    {u v w : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 2 ≤ w)
    (h : (1:ℝ)/u + 1/v + 1/w < 1)
    (ha : Full u t.a) (hb : Full v t.b) (hc : Full w t.c) :
    (t.c : ℝ) < tower 4 1561 :=
  Transport.abc1561 transfer t (t.deficit42.mp (hyperbolicSaving t hu hv hw h ha hb hc))

#print axioms Full.radicalPow
#print axioms anyOrder
#print axioms hyperbolicSaving
#print axioms hyperbolic1561
end WittABC.Campana
