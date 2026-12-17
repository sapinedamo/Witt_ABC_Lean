import OAI.NumberTheory.ABC.Residual.HassePower
import OAI.NumberTheory.Transcendence.PolyAction.Coords
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-! # Ordinary truncation, inversion and reassembly

The coefficient convention is Transport §6, thm:bezout, lines 1854–1864
and 2080–2107. These are ordinary jets at a single fixed label. We use
OpenAI's HassePower.dvd_coeff_pow and the finite monomial coordinates.
-/
noncomputable section
namespace WittABC.H16.DecoderJet
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.ABC.Residual
open scoped Classical
variable {σ k : Type} [Field k] {d : ℕ}

theorem mul_coeff_congr (A : MvPolynomial σ k) {B C : MvPolynomial σ k}
    (h : ∀ m : σ →₀ ℕ, m.degree ≤ d → B.coeff m = C.coeff m)
    (m : σ →₀ ℕ) (hm : m.degree ≤ d) :
    (A*B).coeff m = (A*C).coeff m := by
  rw [coeff_mul_apply,coeff_mul_apply]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a,b⟩ hab
  obtain rfl : a + b = m := Finset.mem_antidiagonal.mp hab
  rw [map_add] at hm
  exact congrArg (fun t => A.coeff a * t) (h b ((Nat.le_add_left _ _).trans hm))

/-- No condition on the characteristic or the number of variables. -/
theorem geometric (A : MvPolynomial σ k) (h : constantCoeff A ≠ 0) (d : ℕ) :
    ∃ U : MvPolynomial σ k,
      ∀ m : σ →₀ ℕ, m.degree ≤ d → (A*U).coeff m = (1 : MvPolynomial σ k).coeff m := by
  let c := (constantCoeff A)⁻¹
  let E := 1 - A * C c
  have hE : constantCoeff E = 0 := by simp [E,c,h]
  let V := ∑ j ∈ Finset.range (d+1), E ^ j
  have e : A * (C c * V) = 1 - E^(d+1) := by
    rw [← mul_assoc,mul_comm]
    have eq : A * C c = 1 - E := by simp [E]
    rw [eq]
    exact geom_sum_mul_neg _ _
  refine ⟨C c * V,?_⟩
  intro m hm
  have hz := dvd_coeff_pow E (d+1) m
  rw [hE,zero_pow (by omega : d+1-m.degree ≠ 0),zero_dvd_iff] at hz
  rw [e,coeff_sub_apply,hz,sub_zero]

variable [Finite σ]

/-- Truncate after multiplication by the desired column monomial but
before undoing the translation. This keeps the row degree at most d. -/
theorem ordinary_inverse (A : MvPolynomial σ k) (y : σ → k) (h : eval y A ≠ 0)
    (u : Mon σ d) :
    ∃ Q : MvPolynomial σ k, Q.totalDegree ≤ d ∧
      ∀ v : Mon σ d, (translate y (A*Q)).coeff v.val = if u = v then 1 else 0 := by
  let B := translate y A
  obtain ⟨U,hU⟩ := geometric B (by rwa [show B = translate y A from rfl,constantCoeff_translate]) d
  let X := monomial u.val (1 : k)
  let W := U * X
  let Q := fromCoeffs (coeffVec d W)
  have he (m : σ →₀ ℕ) (hm : m.degree ≤ d) : Q.coeff m = W.coeff m :=
    congrFun (coeffVec_fromCoeffs (coeffVec d W)) ⟨m,hm⟩
  refine ⟨translate (-y) Q, (totalDegree_translate_le ..).trans (totalDegree_fromCoeffs _), ?_⟩
  intro v
  rw [map_mul, translate_translate, add_neg_cancel, translate_zero]
  change (B * Q).coeff _ = _
  rw [mul_coeff_congr B he _ v.le]
  change (B * (U * X)).coeff _ = _
  rw [← mul_assoc, mul_comm _ X, mul_coeff_congr X hU _ v.le, mul_one]
  simp [X, Mon.val_injective.eq_iff]

/-- Coefficient extraction along every row of a Taylor probe. -/
theorem reassemble (A Q : MvPolynomial σ k) (y : σ → k) (hQ : Q.totalDegree ≤ d)
    (v : σ →₀ ℕ) :
    (∑ m : Mon σ d, Q.coeff m.val *
      (translate y (A * monomial m.val (1 : k))).coeff v) =
      (translate y (A*Q)).coeff v := by
  conv_rhs => rw [← fromCoeffs_coeffVec hQ,fromCoeffs_apply,Finset.mul_sum,map_sum,coeff_sum_apply]
  refine Finset.sum_congr rfl ?_
  intro m _
  conv_rhs =>
    rw [coeffVec_apply,← mul_one (Q.coeff m.val), ← C_mul_monomial, mul_left_comm,
      map_mul, translate_C, coeff_C_mul_apply]

#print axioms mul_coeff_congr
#print axioms geometric
#print axioms ordinary_inverse
#print axioms reassemble
end WittABC.H16.DecoderJet
