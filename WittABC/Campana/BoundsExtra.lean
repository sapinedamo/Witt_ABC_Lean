import WittABC.Campana.Closure334
import WittABC.Campana.ClosureExtra

/-!
S. Pineda Montoya, *A one-row Witt transfer and height bounds for weak Campana
sums of type (3, 3, 4)*, 16 December 2026, Theorem 3.1 and §3.4.
Instantiate the arithmetic vanishing theorem of Alpöge, Anonymous and Claude
(Project 11, readable revision 91ea0fd9) with one row and two Witt slots.
The combined export supplies its proof to each of the final applications.
-/
noncomputable section
namespace WittABC.Campana.Extra
open ArithmeticProofFramework Project11 Real ResidueGeometry Determinant
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open OneRow (base lifted alternating eval_lifted)

set_option maxHeartbeats 1600000

/-- The bit counts for k and X in §3.4 compare the actual Project 11 budget
with the two integer exponents checked in IntegerBounds. -/
theorem Row.cost (r : Row) :
    Fits (budget r.dim 1 2 r.k + 2) (heightExponent r.dim r.k) := by
  have he : heightExponent r.dim r.k =
      exponent r.dim 1 2 (bits r.k) (bits (2 * (1000 * r.k^8) + 2)) := by
    cases r <;> decide +kernel
  rw [he]
  exact cost_bound (Fits.bits _) (Fits.bits _)

private theorem cast_cost {b J : ℕ} (h : Fits (b+2) J) : (b:ℝ) ≤ 2 ^ J := by
  have hi : b ≤ 2^J := Nat.le_trans (Nat.le_add_right _ 2) h
  exact_mod_cast hi

private theorem base_eval {r : Row} {m x : Fin 3 → ℕ} (p : ℕ) [Fact p.Prime]
    (hm : Signature r m) (hf : ∀ i, Full (m i) (x i)) (i : Fin 3) :
    (input r m x).atPoint 2 p (base m p i) = (x i : PrimeFieldClosure p) := by
  have eq (a : ℤ) : (a : WittVector p (PrimeFieldClosure p)).coeff 0 =
      (a : PrimeFieldClosure p) := map_intCast WittVector.constantCoeff a
  erw [base, map_prod]
  have h := congrArg (fun n : ℕ => (n : PrimeFieldClosure p))
    (coord_product (hf i) (lt_of_lt_of_le (by decide) (hm.lower i)))
  rw [Nat.cast_prod] at h
  refine Eq.trans (Finset.prod_congr rfl fun j _ => ?_) h
  erw [map_pow, Nat.cast_pow, System.atPoint, ev, MvPolynomial.aeval_X]
  change ((↑(coord (m i) (x i) j) : ℤ) : WittVector p (PrimeFieldClosure p)).coeff 0 ^ _ = _
  rw [eq, Int.cast_natCast]

/-- A single admissible prime annihilating both powers contradicts Lemma 3.2.
This obstruction uses neither the budget nor the height estimate. -/
theorem no_vanishing_family {r : Row} {m x : Fin 3 → ℕ}
    (hm : Signature r m) (hf : ∀ i, Full (m i) (x i))
    (hs : x 0 + x 1 = x 2)
    (family : ∀ (p : ℕ) [Fact p.Prime], OneRow.RingAt m p → Prop)
    (member_of : ∀ {p : ℕ} [Fact p.Prime] {T : Polynomial ℤ},
      (Polynomial.X+1)^p-Polynomial.X^p-1=Polynomial.C (p:ℤ)*T →
      ∀ {a b d D : ℕ}, Orders r m p a b d D → ∀ e, e = D ∨ e = D+1 →
      ∀ U V : Polynomial (PrimeFieldClosure p), U.natDegree ≤ e-b → V.natDegree ≤ e-2*p →
      Polynomial.X^a ∣ U → (Polynomial.X+1)^d ∣ U + T.map (Int.castRingHom _)*V →
      family p (lifted m p e U V ^ r.t)) :
    ¬ ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p:ℤ) ∣ (input r m x).avoid ∧ r.k < p ∧
      ∀ F, family p F → (input r m x).atPoint 2 p F = 0 := by
  rintro ⟨p,hp,havoid,hp',vanish⟩
  obtain ⟨T,hT⟩ := exists_integral_carry hp.out
  let c := T.map (Int.castRingHom (PrimeFieldClosure p))
  have hc := carry_derivative (PrimeFieldClosure p) hp.out.pos hT
  obtain ⟨a,b,d,D,hD⟩ := orders hm hp'
  have member := member_of hT hD
  have ⟨ha,hb,hd,ht,he,_⟩ := hD
  obtain ⟨A,B,hA,hB,hx,hz,hA',hB',hx',hz',hne⟩ := exists_pair (p := p)
    (m := D-b) (n := D-2*p) (by omega) (by omega) (by omega) (by omega) ha hd c hc
  let f := (input r m x).atPoint 2 p
  have hNZ : (x 0 : PrimeFieldClosure p) * x 1 * x 2 ≠ 0 := by
    have h := mt (CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p (input r m x).avoid).mp havoid
    simpa [input] using h
  obtain ⟨hxy,hz0⟩ := mul_ne_zero_iff.mp hNZ
  obtain ⟨hx0,hy0⟩ := mul_ne_zero_iff.mp hxy
  have hbase (i : Fin 3) : f (base m p i) = (x i : PrimeFieldClosure p) := base_eval p hm hf i
  have hy : f (base m p 1) ≠ 0 := by rwa [hbase]
  let z := f (base m p 0) / f (base m p 1)
  have zn : z ≠ 0 := div_ne_zero (by rwa [hbase]) hy
  have zp : z+1 ≠ 0 := by
    unfold z
    rw [div_add_one hy, hbase, hbase, ← Nat.cast_add, hs]
    exact div_ne_zero hz0 hy0
  let L := f (alternating m p) / f (base m p 1)^(2*p)
  -- The old determinant interface asserts nonvanishing after the 24th power.
  -- Vanishing of the actual t-th power implies vanishing of the base in the field.
  have kill (e : ℕ) (he' : e = D ∨ e = D+1) (U V : Polynomial (PrimeFieldClosure p))
      (hu : U.natDegree ≤ e-b) (hv : V.natDegree ≤ e-2*p)
      (h₀ : Polynomial.X^a ∣ U) (h₂ : (Polynomial.X+1)^d ∣ U + c*V) :
      (U.eval z + V.eval z * L)^24 = 0 := by
    have hv' := vanish _ (member e he' U V hu hv h₀ h₂)
    change f (lifted m p e U V ^ r.t) = 0 at hv'
    rw [map_pow, eval_lifted m p (by omega : 2*p ≤ e) f hy (by omega : U.natDegree ≤ e) hv,
      mul_pow] at hv'
    have hzero : U.eval z + V.eval z * L = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hv').resolve_right (pow_ne_zero _ (pow_ne_zero _ hy)))
    rw [hzero, zero_pow (by decide : 24 ≠ 0)]
  rcases hne z zn zp L with h|h
  · exact h (kill D (.inl rfl) A B hA hB hx hz)
  · exact h (kill (D+1) (.inr rfl) _ _ (by omega : (secondConstant p A B).natDegree ≤ D+1-b)
      (by omega : (secondLinear B).natDegree ≤ D+1-2*p) hx' hz')

theorem no_vanishing_prime {r : Row} {m x : Fin 3 → ℕ}
    (hm : Signature r m) (hf : ∀ i, Full (m i) (x i))
    (hs : x 0 + x 1 = x 2) :
    ¬ ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p:ℤ) ∣ (input r m x).avoid ∧ r.k < p ∧
      ∀ F ∈ (input r m x).space 2 r.k 1 p, (input r m x).atPoint 2 p F = 0 :=
  no_vanishing_family hm hf hs (fun p _ F => F ∈ (input r m x).space 2 r.k 1 p)
    (jetMembership hm hf hs)

theorem log_bound (source : Uniform) {r : Row} {m x : Fin 3 → ℕ}
    (hm : Signature r m) (hf : ∀ i, Full (m i) (x i))
    (hs : x 0 + x 1 = x 2) (hab : Nat.Coprime (x 0) (x 1)) :
    log (x 2) < 2 ^ heightExponent r.dim r.k := by
  by_contra! bad
  have hscale : (1:ℝ) ≤ r.scale := by exact_mod_cast r.scale_pos
  have hJ : (budget r.dim 1 2 r.k : ℝ) ≤ r.scale * log (x 2) :=
    ((cast_cost r.cost).trans bad).trans (le_mul_of_one_le_left (log_natCast_nonneg _) hscale)
  exact no_vanishing_prime hm hf hs ((input r m x).prime source hm.card
    (by cases r <;> simp [Row.dim]) (by cases r <;> simp [Row.dim])
    (by cases r <;> decide) (by cases r <;> decide) (by decide)
    (by cases r <;> decide) (by cases r <;> decide) hJ (oneRow hm hf hs hab))

/-- Keep each threshold attached to its integer when choosing the two summands. -/
theorem placements_of_log_bound {r : Row} {u v w J : ℕ}
    (bound : ∀ {m x : Fin 3 → ℕ}, Signature r m → (∀ i, Full (m i) (x i)) →
      x 0 + x 1 = x 2 → Nat.Coprime (x 0) (x 1) → log (x 2) < 2^J)
    (hw : Signature r ![v,u,w]) (hv : Signature r ![w,u,v]) (hu : Signature r ![w,v,u]) :
    Cap u v w J := by
  intro a b c hs ha hb hc
  obtain ⟨hab,hac,hbc,h|h|h⟩ := hs
  · rw [show max (max a b) c = c by omega]
    apply bound (x := ![b,a,c]) hw _ ((Nat.add_comm b a).trans h) hab.symm
    intro i; fin_cases i <;> assumption
  · rw [show max (max a b) c = b by omega]
    apply bound (x := ![c,a,b]) hv _ ((Nat.add_comm c a).trans h) hac.symm
    intro i; fin_cases i <;> assumption
  · rw [show max (max a b) c = a by omega]
    apply bound (x := ![c,b,a]) hu _ ((Nat.add_comm c b).trans h) hbc.symm
    intro i; fin_cases i <;> assumption

theorem placements (source : Uniform) {r : Row} {u v w : ℕ}
    (hw : Signature r ![v,u,w]) (hv : Signature r ![w,u,v]) (hu : Signature r ![w,v,u]) :
    Cap u v w (heightExponent r.dim r.k) :=
  placements_of_log_bound (log_bound source) hw hv hu

theorem campana245 (source : Uniform) {a b c : ℕ}
    (hs : PrimitiveSum a b c) (ha : Full 2 a) (hb : Full 4 b) (hc : Full 5 c) :
    ((max (max a b) c : ℕ) : ℝ) < tower 3 53.754 := by
  apply cap245 (by exact_mod_cast (show 0 < max (max a b) c from
    lt_of_lt_of_le hc.1 (le_max_right _ _)))
  exact placements source (r := .s245) (u := 2) (v := 4) (w := 5)
    (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)) a b c hs ha hb hc

theorem campana237 (source : Uniform) {a b c : ℕ}
    (hs : PrimitiveSum a b c) (ha : Full 2 a) (hb : Full 3 b) (hc : Full 7 c) :
    ((max (max a b) c : ℕ) : ℝ) < tower 3 54.065 := by
  apply cap237 (by exact_mod_cast (show 0 < max (max a b) c from
    lt_of_lt_of_le hc.1 (le_max_right _ _)))
  exact placements source (r := .s237) (u := 2) (v := 3) (w := 7)
    (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)) a b c hs ha hb hc

theorem hyperbolic (source : Uniform)
    {x y z u v w : ℕ} (h : Hyperbolic u v w) (hs : PrimitiveSum x y z)
    (hx : Full u x) (hy : Full v y) (hz : Full w z) :
    ((max (max x y) z : ℕ) : ℝ) < tower 3 54.065 := by
  rcases classify h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact lt_trans (OneRow.campanaClosed source hs (hx.lower a) (hy.lower b) (hz.lower c))
      (tower_strictMono 3 (by norm_num))
  · exact lt_trans (campana245 source hs (hx.lower a) (hy.lower b) (hz.lower c))
      (tower_strictMono 3 (by norm_num))
  · exact campana237 source hs (hx.lower a) (hy.lower b) (hz.lower c)

#print axioms Row.cost
#print axioms log_bound
#print axioms placements
#print axioms campana245
#print axioms campana237
#print axioms hyperbolic
end WittABC.Campana.Extra
