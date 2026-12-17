import WittABC.AuxiliaryForms.SimultaneousProjection
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
Transport A.3, Step 4. The coefficient at the last residue in a
two-variable linear block. Instead of eliminating over the fraction
field we clear one pivot and cancel it in the coefficient domain.
The separate zero-pivot proof also applies in characteristic two.
-/
namespace WittABC.Generic
noncomputable section
open MvPolynomial
variable {σ R : Type*} [Fintype σ] [CommRing R] {p : ℕ}

theorem vanishBlockPower (hp : 0 < p) (i : σ) (f : MvPolynomial σ R) :
    (X i ^ p * f).coeff (lastResidue p) = 0 := by
  have h : ¬ Finsupp.single i p ≤ lastResidue p := by
    intro h'
    have := h' i
    rw [Finsupp.single_eq_same, lastResidue_apply] at this
    omega
  rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_right h]

/-- The linear change v ↦ w preserves the top coefficient after a
factor u^(p-1) whenever their difference is a multiple of u. -/
theorem changeBlock (hp : 0 < p) (u v w : MvPolynomial σ R)
    (hu : ∀ f, (u^p * f).coeff (lastResidue p) = 0)
    (hv : u ∣ v-w) (g : MvPolynomial σ R) :
    (u^(p-1)*v^(p-1)*g).coeff (lastResidue p) =
      (u^(p-1)*w^(p-1)*g).coeff (lastResidue p) := by
  obtain ⟨t, ht⟩ := hv.trans (sub_dvd_pow_sub_pow v w (p-1))
  apply sub_eq_zero.mp
  rw [← MvPolynomial.coeff_sub, ← sub_mul, ← mul_sub, ht,
    ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp, mul_assoc]
  exact hu _

variable [Fact p.Prime] [CharP R p]

theorem vanishPairPower (i j : σ) (a b : R) (f : MvPolynomial σ R) :
    ((C a*X i + C b*X j)^p * f).coeff (lastResidue p) = 0 := by
  have hp := (Fact.out (p := p.Prime)).pos
  rw [← frobenius_def, map_add, frobenius_def, frobenius_def, mul_pow, mul_pow, add_mul,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_comm (C a ^ p),
    mul_comm (C b ^ p), mul_assoc, mul_assoc,
    vanishBlockPower hp, vanishBlockPower hp, zero_add]

omit [Fintype σ] in
theorem negPowPred (p : ℕ) [Fact p.Prime] [CharP R p] (r : R) : (-r)^(p-1) = r^(p-1) := by
  have hp := (Fact.out (p := p.Prime)).pos
  have h : (-1 : R)^(p-1) = 1 := by
    have he : (-1 : R)^p = -1 := by rw [← frobenius_def, map_neg, map_one]
    have hh : (-1 : R)^(p-1) * -1 = -1 := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
      exact he
    simpa using hh
  rw [← neg_one_mul r, mul_pow, h, one_mul]

variable [IsDomain R]

theorem pairBlockCoeff (p : ℕ) [Fact p.Prime] [CharP R p] (i j : σ) (a b c d : R)
    (f : MvPolynomial σ R) :
    ((C a*X i + C b*X j)^(p-1) * (C c*X i + C d*X j)^(p-1) * f).coeff (lastResidue p) =
      (a*d-b*c)^(p-1) * ((X i * X j)^(p-1) * f).coeff (lastResidue p) := by
  have hp := (Fact.out (p := p.Prime)).pos
  let U : MvPolynomial σ R := C a * X i + C b * X j
  let V : MvPolynomial σ R := C c * X i + C d * X j
  let Δ := a*d-b*c
  have hY : ∀ g : MvPolynomial σ R, (X j ^ p * g).coeff (lastResidue p) = 0 :=
    vanishBlockPower hp j
  by_cases ha : a = 0
  · subst a
    rw [map_zero, zero_mul, zero_add, zero_mul, zero_sub, negPowPred]
    change ((C b * X j)^(p-1)*V^(p-1)*f).coeff (lastResidue p) =
      (b*c)^(p-1)*((X i*X j)^(p-1)*f).coeff (lastResidue p)
    rw [show (C b * X j)^(p-1)*V^(p-1)*f =
      C b ^ (p-1) * (X j^(p-1)*V^(p-1)*f) by rw [mul_pow]; ring,
      ← map_pow, coeff_C_mul]
    have hv : (X j : MvPolynomial σ R) ∣ V - C c * X i := by
      exact ⟨C d, by unfold V; ring⟩
    rw [changeBlock hp (X j) V (C c * X i) hY hv, mul_pow (C c)]
    rw [show X j ^ (p-1) * (C c ^ (p-1) * X i ^ (p-1)) * f =
      C c ^ (p-1) * ((X i * X j)^(p-1) * f) by rw [mul_pow]; ring,
      ← map_pow, coeff_C_mul, mul_pow b, mul_assoc]
  · have h₁ : U ∣ C a * V - C Δ * X j := by
      refine ⟨C c, ?_⟩
      unfold U V Δ
      rw [map_sub, map_mul, map_mul]
      ring
    have h₂ : (X j : MvPolynomial σ R) ∣ U - C a * X i :=
      ⟨C b, by unfold U; ring⟩
    apply mul_left_cancel₀ (pow_ne_zero (p-1) ha)
    change a^(p-1) * (U^(p-1) * V^(p-1) * f).coeff (lastResidue p) =
      a^(p-1) * (Δ^(p-1) * ((X i*X j)^(p-1)*f).coeff (lastResidue p))
    rw [← coeff_C_mul, map_pow, show C a ^ (p-1) * (U ^ (p-1) * V ^ (p-1) * f) =
      U^(p-1)*(C a*V)^(p-1)*f by rw [mul_pow]; ring]
    rw [changeBlock hp U (C a * V) (C Δ * X j) (vanishPairPower i j a b) h₁]
    rw [show U^(p-1)*(C Δ*X j)^(p-1)*f =
      C Δ ^ (p-1) * (X j ^ (p-1)*U^(p-1)*f) by rw [mul_pow]; ring,
      ← map_pow, coeff_C_mul, changeBlock hp (X j) U (C a * X i) hY h₂]
    rw [show X j ^ (p-1) * (C a * X i) ^ (p-1) * f =
      C a ^ (p-1) * ((X i * X j)^(p-1)*f) by rw [mul_pow, mul_pow]; ring,
      ← map_pow, coeff_C_mul, mul_left_comm]

#print axioms vanishBlockPower
#print axioms changeBlock
#print axioms vanishPairPower
#print axioms negPowPred
#print axioms pairBlockCoeff
end
end WittABC.Generic
