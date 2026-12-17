import WittABC.Project11.Derivative
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Teichmuller

/-!
# Height, adding the independent factor (main.tex, lines 654–683)

The prime-to-`p` root is obtained from the Teichmüller lift and inversion modulo
`p^m` on the principal units, as in Project 11 (91ea0fd9, WittVectorIdentity2).
Working over an algebraic closure of a fraction field lets us take a generic
root instead of proving the density of specializations separately.
-/

noncomputable section
open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry
namespace WittABC.Project11
namespace IndependentFactor

section Roots
variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [CharP L p] [IsAlgClosed L]

private theorem principal_unit_pow (m : ℕ) {v : WittVector p L} (h : v.coeff 0 = 1) :
    WittVector.truncate (m + 1) (v ^ p ^ m) = 1 := by
  have h₁ : (p : WittVector p L) ∣ v - 1 := by
    rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero]
    refine (WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero (n := 1)).mp ?_ 0 (by decide)
    intro j hj
    rw [show j = 0 by omega, h, WittVector.one_coeff_zero]
  have h₂ := dvd_sub_pow_of_dvd_sub h₁ m
  rw [one_pow, ← Ideal.mem_span_singleton,
    WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
    ← WittVector.mem_ker_truncate, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h₂
  exact h₂

private theorem principal_unit_mod (m a : ℕ) {v : WittVector p L} (h : v.coeff 0 = 1) :
    WittVector.truncate (m + 1) (v ^ a) =
      WittVector.truncate (m + 1) (v ^ (a % p ^ m)) := by
  conv_lhs => rw [← Nat.mod_add_div a (p ^ m)]
  rw [pow_add, pow_mul, map_mul, map_pow (WittVector.truncate (m + 1)) (v ^ p ^ m),
    principal_unit_pow m h, one_pow, mul_one]

/-- An `e`-th root through slot `m` of a Witt vector with nonzero base slot. -/
theorem truncated_root (m : ℕ) {e : ℕ} (he : ¬ p ∣ e) (z : WittVector p L)
    (hz : z.coeff 0 ≠ 0) :
    ∃ u : WittVector p L, WittVector.truncate (m + 1) (u ^ e) = WittVector.truncate (m + 1) z := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime e (p ^ m) :=
    Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp).2 he).symm
  obtain ⟨f, -, hef⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hcop (pow_ne_zero _ hp.ne_zero)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (z.coeff 0)
    (n := e) (Nat.pos_of_ne_zero fun h => he (h ▸ dvd_zero p))
  let v := WittVector.teichmuller p (z.coeff 0)⁻¹ * z
  have hv : v.coeff 0 = 1 := by
    unfold v
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, inv_mul_cancel₀ hz]
  have hfac : WittVector.teichmuller p (z.coeff 0) * v = z := by
    unfold v
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hz, map_one, one_mul]
  refine ⟨WittVector.teichmuller p t * v ^ f, ?_⟩
  rw [mul_pow, ← map_pow, ht, ← pow_mul, mul_comm f e, map_mul,
    principal_unit_mod m _ hv, hef, ← principal_unit_mod m 1 hv, pow_one,
    ← map_mul, hfac]

end Roots

section Columns

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

abbrev Idx (m : ℕ) := elimInr (depInProof 3 (m + 1))
abbrev Ring (K : Type) [Field K] (m : ℕ) := MvPolynomial (Idx m) K
abbrev Form (K : Type) [Field K] (m : ℕ) := idealMvPowerSeries K (depInProof 2 (m + 1))

def col (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (i : Fin 3) :
    WittVector p (Ring K m) := aevalIdentity p (depInProof 3 (m + 1)) K i

theorem col_coeff (i : Fin 3) (j : ℕ) (hj : j < m + 1) :
    (col p K m i).coeff j = X (⟨(i,j), hj⟩ : Idx m) := by
  rw [col, aevalIdentity, WittVector.coeff_mk, dite_eq_left hj]
  rfl

private theorem tr_coeff {S : Type} [CommRing S] {a b : WittVector p S}
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b)
    (j : ℕ) (hj : j < m + 1) : a.coeff j = b.coeff j := by
  rw [← WittVector.coeff_truncate a ⟨j,hj⟩, ← WittVector.coeff_truncate b ⟨j,hj⟩, h]

private def replace (i : Fin 3) (u : WittVector p (Ring K m)) : Ring K m →ₐ[K] Ring K m :=
  aeval fun k : Idx m => if k.1.1 = i then u.coeff k.1.2 else X k

omit [Fact p.Prime] in
private theorem replace_X (i : Fin 3) (u : WittVector p (Ring K m)) (k : Idx m) :
    replace i u (X k) = if k.1.1 = i then u.coeff k.1.2 else X k :=
  aeval_X _ _

private theorem replace_col (i j : Fin 3) (u : WittVector p (Ring K m)) :
    WittVector.truncate (m + 1) (WittVector.map (replace i u).toRingHom (col p K m j)) =
    WittVector.truncate (m + 1) (if j = i then u else col p K m j) := by
  apply TruncatedWittVector.ext
  intro k
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
    col_coeff j k k.isLt]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  erw [replace_X]
  split_ifs <;> first | rfl | exact (col_coeff (p := p) (K := K) j k k.isLt).symm

private def insertPower (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m e : ℕ) :
    Ring K m →ₐ[K] Ring K m := replace 2 (col p K m 2 ^ e)

private theorem insert_G (e : ℕ) :
    insertPower p K m e (X (succPos m)) = X (succPos m) := by
  rw [insertPower, replace_X, ite_eq_right (show (succPos m).1.1 ≠ 2 from (by decide : (1 : Fin 3) ≠ 2))]

private def zBase (m : ℕ) : Idx m := ⟨(2, 0), Nat.zero_lt_succ m⟩

/-- A specialization with invertible Z₀ factors through `Z ↦ U^e`. -/
private theorem lift_specialization {L : Type} [Field L] [CharP L p] [IsAlgClosed L]
    {e : ℕ} (he : ¬ p ∣ e) (ψ : Ring K m →+* L) (hz : ψ (X (zBase m)) ≠ 0) :
    ∃ τ : Ring K m →+* L, τ.comp (insertPower p K m e).toRingHom = ψ := by
  have hzero : (WittVector.map ψ (col p K m 2)).coeff 0 ≠ 0 := by
    rw [WittVector.map_coeff, col_coeff 2 0 (Nat.zero_lt_succ m)]
    exact hz
  obtain ⟨u, hu⟩ := truncated_root m he _ hzero
  let f := fun k : Idx m => if k.1.1 = 2 then u.coeff k.1.2 else ψ (X k)
  let τ := eval₂Hom (ψ.comp C) f
  have hτ : WittVector.truncate (m + 1) (WittVector.map τ (col p K m 2)) =
      WittVector.truncate (m + 1) u := by
    apply TruncatedWittVector.ext
    intro j
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
      col_coeff 2 j j.isLt]
    exact (eval₂Hom_X' _ _ _).trans (ite_eq_left rfl)
  have hτe : WittVector.truncate (m + 1) (WittVector.map τ (col p K m 2 ^ e)) =
      WittVector.truncate (m + 1) (WittVector.map ψ (col p K m 2)) := by
    rw [map_pow, map_pow, hτ, ← map_pow, hu]
  refine ⟨τ, MvPolynomial.ringHom_ext ?_ ?_⟩
  · intro r
    change τ (insertPower p K m e (C r)) = ψ (C r)
    rw [insertPower, replace, aeval_C]
    exact eval₂Hom_C _ _ _
  · rintro ⟨⟨i,j⟩,hj⟩
    change τ (insertPower p K m e (X (⟨(i,j), hj⟩ : Idx m))) = _
    erw [insertPower, replace_X]
    by_cases h : i = 2
    · subst i
      rw [ite_eq_left rfl]
      have hc := tr_coeff hτe j hj
      rw [WittVector.map_coeff, WittVector.map_coeff, col_coeff 2 j hj] at hc
      exact hc
    · rw [ite_eq_right h]
      exact (eval₂Hom_X' _ _ _).trans (ite_eq_right h)

end Columns

section Descent

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

/-- The kernel of setting one variable to zero lies in its principal ideal. -/
private theorem specialize_zero {σ : Type} [DecidableEq σ] (t : σ) (P : MvPolynomial σ K) :
    X t ∣ P - aeval (fun k => if k = t then 0 else (X k : MvPolynomial σ K)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hP hQ
  | mul_X P k h =>
    rw [map_mul, aeval_X]
    by_cases hkt : k = t
    · rw [ite_eq_left hkt, hkt, mul_zero, sub_zero]
      exact dvd_mul_left _ _
    · rw [ite_eq_right hkt, ← sub_mul]
      exact h.mul_right _

private theorem reflect_one {e : ℕ} (he : ¬ p ∣ e) {P : Ring K m}
    (h : X (succPos m) ∣ insertPower p K m e P) : X (succPos m) ∣ P := by
  classical
  let ρ : Ring K m →ₐ[K] Ring K m :=
    aeval fun k => if k = succPos m then 0 else (X k : Ring K m)
  let F := FractionRing (Ring K m)
  let L := AlgebraicClosure F
  let ι : Ring K m →+* L := (algebraMap F L).comp (algebraMap (Ring K m) F)
  have hι : Function.Injective ι :=
    (algebraMap F L).injective.comp (IsFractionRing.injective (Ring K m) F)
  let ψ := ι.comp ρ.toRingHom
  have hbase : ρ (X (succPos m)) = 0 := by
    unfold ρ
    rw [aeval_X, ite_eq_left rfl]
  have hz : ψ (X (zBase m)) ≠ 0 := by
    have hdiff : zBase m ≠ succPos m := by
      intro heq
      have := congrArg (fun k : Idx m => k.1.1) heq
      exact (by decide : (2 : Fin 3) ≠ 1) this
    have hfix : ρ (X (zBase m)) = X (zBase m) := by
      unfold ρ
      rw [aeval_X, ite_eq_right hdiff]
    change ι (ρ (X (zBase m))) ≠ 0
    rw [hfix, ← ι.map_zero]
    exact hι.ne (X_ne_zero _)
  obtain ⟨τ, hτ⟩ := lift_specialization he ψ hz
  have hcomp : ∀ Q, τ (insertPower p K m e Q) = ι (ρ Q) :=
    fun Q => DFunLike.congr_fun hτ Q
  have h0 := hcomp (X (succPos m))
  rw [insert_G, hbase, map_zero] at h0
  have hd := map_dvd τ h
  rw [h0, zero_dvd_iff, hcomp, ← ι.map_zero] at hd
  have hρ : ρ P = 0 := hι hd
  have hsub : X (succPos m) ∣ P - ρ P := specialize_zero _ _
  rwa [hρ, sub_zero] at hsub

private theorem reflect_pow {g e : ℕ} (he : ¬ p ∣ e) {P : Ring K m}
    (h : X (succPos m) ^ g ∣ insertPower p K m e P) : X (succPos m) ^ g ∣ P := by
  induction g generalizing P with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ g ih =>
    rw [pow_succ'] at h ⊢
    obtain ⟨Q, rfl⟩ := reflect_one he ((dvd_mul_right _ _).trans h)
    rw [map_mul, insert_G, mul_dvd_mul_iff_left (X_ne_zero _)] at h
    exact mul_dvd_mul_left _ (ih h)

end Descent

section Charts

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

def chart {S : Type} [CommRing S] (v : Fin 3) (a b : WittVector p S) : Fin 2 → WittVector p S :=
  ![![a, b, a - b] v, ![b, a, b] v]

def ordinarySig (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (v : Fin 3) (e : ℕ) :=
  chart v (col p K m 1 ^ e) (col p K m 0)

private theorem move_chart (φ : Ring K m →ₐ[K] Ring K m) (v : Fin 3) (P : Form K m)
    {a b a' b' : WittVector p (Ring K m)}
    (ha : WittVector.truncate (m + 1) (WittVector.map φ.toRingHom a) =
      WittVector.truncate (m + 1) a')
    (hb : WittVector.truncate (m + 1) (WittVector.map φ.toRingHom b) =
      WittVector.truncate (m + 1) b') :
    φ (ev K _ (chart v a b) P) = ev K _ (chart v a' b') P := by
  suffices h : φ.comp (ev K (depInProof 2 (m + 1)) (chart v a b)) =
      ev K _ (chart v a' b') from DFunLike.congr_fun h P
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, ev, aeval_X]
  obtain ⟨⟨i,j⟩,hj⟩ := k
  have h : WittVector.truncate (m + 1) (WittVector.map φ.toRingHom (chart v a b i)) =
      WittVector.truncate (m + 1) (chart v a' b' i) := by
    fin_cases v <;> fin_cases i <;> simp [chart, -AlgHom.toRingHom_eq_coe, ha, hb]
  have hcoeff := tr_coeff h j hj
  rw [WittVector.map_coeff] at hcoeff
  exact hcoeff

private def twist (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) : Ring K m →ₐ[K] Ring K m :=
  replace 1 (col p K m 1 * col p K m 2)

private theorem twist_G :
    twist p K m (X (succPos m)) = X (succPos m) * X (zBase m) := by
  rw [twist, replace_X, ite_eq_left (show (succPos m).1.1 = 1 from rfl)]
  change (col p K m 1 * col p K m 2).coeff 0 = _
  rw [WittVector.mul_coeff_zero, col_coeff 1 0 (Nat.zero_lt_succ m),
    col_coeff 2 0 (Nat.zero_lt_succ m)]
  rfl

/-- Both sides specialize to the chart with first input `(G U)^e`. -/
private theorem specialize_chart (v : Fin 3) (e : ℕ) (P : Form K m) :
    twist p K m (ev K _ (ordinarySig p K m v e) P) =
    insertPower p K m e (ev K _ (sigInProof p K m v e) P) := by
  let G := col p K m 1
  let Y := col p K m 0
  let U := col p K m 2
  trans ev K _ (chart v ((G * U) ^ e) Y) P
  · apply move_chart
    · rw [map_pow, map_pow, twist, replace_col, ite_eq_left rfl, ← map_pow]
    · rw [twist, replace_col, ite_eq_right (by decide : (0 : Fin 3) ≠ 1)]
  · symm
    change insertPower p K m e (ev K _ (chart v (G ^ e * U) Y) P) = _
    apply move_chart
    · unfold G U
      rw [insertPower, map_mul, map_mul, map_pow, map_pow, replace_col,
        ite_eq_right (by decide : (1 : Fin 3) ≠ 2), replace_col, ite_eq_left rfl,
        ← map_pow, ← map_mul, ← mul_pow]
    · unfold Y
      rw [insertPower, replace_col, ite_eq_right (by decide : (0 : Fin 3) ≠ 2)]

/-- Height's independent factor step for the three actual Project 11 charts.
The height application takes `K = PrimeFieldClosure p`, `g = (e-1) * (d*p^m)`. -/
theorem add_independent_factor [CharP K p] {e g : ℕ} (he : ¬ p ∣ e) (v : Fin 3)
    (P : Form K m) (h : X (succPos m) ^ g ∣ ev K _ (ordinarySig p K m v e) P) :
    X (succPos m) ^ g ∣ ev K _ (sigInProof p K m v e) P := by
  have hd := map_dvd (twist p K m) h
  rw [map_pow, twist_G, mul_pow, specialize_chart] at hd
  exact reflect_pow he ((dvd_mul_right _ _).trans hd)

end Charts
end IndependentFactor

open IndependentFactor
open Arithmetic.WittCoordinateVanishing

/-- Apply the ordinary power condition for `e ≥ 2`, leaving the `e=1` bound automatic. -/
theorem sharpForms_of_ordinary {r m d N : ℕ}
    (forms : ∀ (p : ℕ) [Fact p.Prime], r < p → factorialInProof_5 2 m N < p →
      ∃ P : Form (PrimeFieldClosure p) m, P ≠ 0 ∧ P ∈ submoduleDep_2 p _ _ 1 N ∧
        (∀ j : Fin 2, P ∈ submoduleDep p _ _ (valuationLtOne_2 {j}) ((N : ℝ) - d - 1)) ∧
        ∀ (v : Fin 3) (e : ℕ), 2 ≤ e → e ≤ r →
          X (succPos m) ^ ((e-1) * (d * p^m)) ∣
            ev (PrimeFieldClosure p) _ (ordinarySig p (PrimeFieldClosure p) m v e) P) :
    SharpForms r m d N := by
  intro p inst hr hk
  obtain ⟨P, hP, hw, hc, ht⟩ := forms p hr hk
  refine ⟨P, hP, hw, hc, fun v e he her => ?_⟩
  rcases eq_or_lt_of_le he with h | h
  · subst e
    simp
  · have hpe : ¬ p ∣ e := Nat.not_dvd_of_pos_of_lt he (lt_of_le_of_lt her hr)
    exact add_independent_factor hpe v P (ht v e h her)

#print axioms IndependentFactor.truncated_root
#print axioms IndependentFactor.col_coeff
#print axioms IndependentFactor.add_independent_factor
#print axioms sharpForms_of_ordinary

end WittABC.Project11
