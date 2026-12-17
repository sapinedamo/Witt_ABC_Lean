import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sixteen disjoint reflections of Height

S. Pineda Montoya, Height, Zenodo 3.0.0, prop:alt-square and
the leading substitution in prop:fourpairs. We give the secondary
weights as rationals and retain all terms tied for the largest
secondary weight in the displayed top-energy square.
-/
noncomputable section
namespace WittABC.Project11.ReflectionH16
open Finset MvPolynomial
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def indices : Finset ℕ := {1,3,4,5,7,9,11,12,13,15,16,17,19,20,21,23}
def doubles : Finset ℕ := indices.image (2 * ·)

theorem pairs : indices.card = 16 ∧ doubles.card = 16 ∧ Disjoint indices doubles ∧
    ∀ i ∈ indices, 0 < i ∧ 2*i ≤ 46 := by
  decide +kernel

theorem double_iff {j : ℕ} : j ∈ doubles ↔ ∃ i ∈ indices, 2*i = j :=
  mem_image

/-- At a double index j = 2i the penalty equals 2 + i²/46². -/
def weight (j : ℕ) : ℚ :=
  if 46 < j then 10*j+(j:ℚ)^2
  else if j ∈ doubles then 10*j-(2+(j:ℚ)^2/(4*46^2))
  else 10*j-(1+(j:ℚ)^2/(2*46^2))

private theorem upper (j : ℕ) : weight j ≤ 10*j+(j:ℚ)^2 := by
  unfold weight
  split
  · exact le_rfl
  · split <;> linarith only [sq_nonneg (j:ℚ)]

private theorem upper_small {j : ℕ} (hj : j ≤ 46) :
    weight j ≤ 10*j-(1+(j:ℚ)^2/(2*46^2)) := by
  rw [weight, ite_eq_right (not_lt.mpr hj)]
  split
  · have h : (j:ℚ) ≤ 46 := by exact_mod_cast hj
    nlinarith only [h, Nat.cast_nonneg (α := ℚ) j]
  · exact le_rfl

private theorem tie {i : ℕ} (hi : i ∈ indices) : weight i + weight i = weight (i+i) := by
  obtain ⟨_, hi2⟩ := pairs.2.2.2 i hi
  have hni := disjoint_left.mp pairs.2.2.1 hi
  have hd : i+i ∈ doubles := double_iff.mpr ⟨i, hi, two_mul i⟩
  rw [weight, ite_eq_right (by omega), ite_eq_right hni, weight, ite_eq_right (by omega), ite_eq_left hd,
    Nat.cast_add]
  ring

private theorem strict {h l : ℕ} (hh : 0 < h) (hl : 0 < l) (hne : ¬(h = l ∧ h ∈ indices)) :
    weight h + weight l < weight (h+l) := by
  by_cases hj : 46 < h+l
  · rw [weight.eq_def (h+l), ite_eq_left hj, Nat.cast_add]
    have hh' : (0:ℚ) < h := by exact_mod_cast hh
    have hl' : (0:ℚ) < l := by exact_mod_cast hl
    linarith only [upper h, upper l, mul_pos hh' hl']
  have hh' := upper_small (show h ≤ 46 by omega)
  have hl' := upper_small (show l ≤ 46 by omega)
  rw [weight.eq_def (h+l), ite_eq_right hj]
  split
  · next hd =>
      have hn : h ≠ l := by
        obtain ⟨i, hi, heq⟩ := double_iff.mp hd
        intro hhl
        exact hne ⟨hhl, (show h = i by omega).symm ▸ hi⟩
      have hu : (h:ℚ) ≠ l := by exact_mod_cast hn
      rw [Nat.cast_add]
      linarith only [hh', hl', sq_pos_of_ne_zero (sub_ne_zero.mpr hu)]
  · have hv : ((h+l:ℕ):ℚ) ≤ 46 := by exact_mod_cast (not_lt.mp hj)
    rw [Nat.cast_add] at hv ⊢
    nlinarith only [hh', hl', hv, sq_nonneg (h:ℚ), sq_nonneg (l:ℚ),
      Nat.cast_nonneg (α := ℚ) h, Nat.cast_nonneg (α := ℚ) l]

/-- The complete comparison, with no restriction on the sum of the indices. -/
theorem weight_comparison {h l : ℕ} (hh : 0 < h) (hl : 0 < l) :
    weight h + weight l ≤ weight (h+l) ∧
    (weight h + weight l = weight (h+l) ↔ h = l ∧ h ∈ indices) := by
  by_cases he : h = l ∧ h ∈ indices
  · obtain ⟨rfl, hi⟩ := he
    exact ⟨(tie hi).le, iff_of_true (tie hi) ⟨rfl, hi⟩⟩
  · have hs := strict hh hl he
    exact ⟨hs.le, iff_of_false hs.ne he⟩

#print axioms pairs
#print axioms double_iff
#print axioms weight_comparison

/-- Secondary weight of the linear term in slot j. -/
def slotScore (p j : ℕ) : ℚ := (p:ℚ)^j * weight j

/-- Secondary weight of the product Z_h^(p^l) Z_l^(p^h). -/
def productScore (p h l : ℕ) : ℚ :=
  (p:ℚ)^l * slotScore p h + (p:ℚ)^h * slotScore p l

theorem score_comparison {p h l : ℕ} (hp : 0 < p) (hh : 0 < h) (hl : 0 < l) :
    productScore p h l ≤ slotScore p (h+l) ∧
    (productScore p h l = slotScore p (h+l) ↔ h = l ∧ h ∈ indices) := by
  have he : productScore p h l = (p:ℚ)^(h+l)*(weight h + weight l) := by
    unfold productScore slotScore
    rw [pow_add]
    ring
  obtain ⟨hw, ht⟩ := weight_comparison hh hl
  rw [he, slotScore]
  have hpos : (0:ℚ) < (p:ℚ)^(h+l) := by positivity
  exact ⟨mul_le_mul_of_nonneg_left hw hpos.le, (mul_right_inj' hpos.ne').trans ht⟩

variable {R : Type} [CommRing R]

/-- The secondary filtration of the top-energy expression from prop:fourpairs.
The unnormalized slot zero is held fixed. -/
def leading (p : ℕ) (z : ℕ → R) (j : ℕ) : R :=
  if j = 0 then z 0 else
    2*z j + ∑ h ∈ Ico 1 j, if productScore p h (j-h) = slotScore p j then
      (z h)^(p^(j-h)) * (z (j-h))^(p^h) else 0

def shear (p : ℕ) (z : ℕ → R) (j : ℕ) : R :=
  if j = 0 then z 0 else if j ∈ doubles then
    2*z j + (z (j/2))^(2*p^(j/2)) else 2*z j

private theorem survives {p h j : ℕ} (hp : 0 < p) (hh : h ∈ Ico 1 j) :
    productScore p h (j-h) = slotScore p j ↔ h = j-h ∧ h ∈ indices := by
  obtain ⟨hh, hh'⟩ := mem_Ico.mp hh
  have ht := (score_comparison hp hh (Nat.sub_pos_of_lt hh')).2
  rwa [Nat.add_sub_of_le hh'.le] at ht

theorem leading_eq_shear {p : ℕ} (hp : 0 < p) (z : ℕ → R) :
    leading p z = shear p z := by
  funext j
  by_cases hj : j = 0
  · simp [leading, shear, hj]
  rw [leading, shear, ite_eq_right hj, ite_eq_right hj]
  by_cases hd : j ∈ doubles
  · rw [ite_eq_left hd]
    obtain ⟨i, hi, rfl⟩ := double_iff.mp hd
    have hi' := (pairs.2.2.2 i hi).1
    have hm : i ∈ Ico 1 (2*i) := mem_Ico.mpr ⟨hi', by omega⟩
    rw [sum_eq_single_of_mem i hm, ite_eq_left ((survives hp hm).mpr ⟨by omega, hi⟩),
      show 2*i-i=i by omega, show 2*i/2=i by omega, two_mul (p^i), pow_add]
    intro h hh hne
    rw [ite_eq_right (fun hs => hne (by have h' := ((survives hp hh).mp hs).1; omega))]
  · rw [ite_eq_right hd, sum_eq_zero, add_zero]
    intro h hh
    rw [ite_eq_right]
    intro hs
    obtain ⟨ht, hi⟩ := (survives hp hh).mp hs
    have hl := (mem_Ico.mp hh).2
    exact hd (double_iff.mpr ⟨h, hi, by omega⟩)

#print axioms score_comparison
#print axioms leading_eq_shear

/-- In the inverse map every required lower slot is outside the doubled set. -/
def recover (p : ℕ) (u : R) (z : ℕ → R) (j : ℕ) : R :=
  if j = 0 then z 0 else if j ∈ doubles then
    u*(z j-(u*z (j/2))^(2*p^(j/2))) else u*z j

private theorem half {j : ℕ} (hd : j ∈ doubles) : j/2 ≠ 0 ∧ j/2 ∉ doubles := by
  obtain ⟨i, hi, rfl⟩ := double_iff.mp hd
  rw [show 2*i/2 = i by omega]
  exact ⟨(pairs.2.2.2 i hi).1.ne', disjoint_left.mp pairs.2.2.1 hi⟩

private theorem recover_shear (p : ℕ) {u : R} (hu : 2*u = 1) (z : ℕ → R) :
    recover p u (shear p z) = z := by
  have h : ∀ a : R, u*(2*a) = a := by
    intro a
    rw [← mul_assoc, mul_comm u, hu, one_mul]
  funext j
  by_cases hj : j = 0
  · simp [recover, shear, hj]
  by_cases hd : j ∈ doubles
  · obtain ⟨h₀, h₁⟩ := half hd
    simp only [recover, shear, ite_eq_right hj, ite_eq_left hd, ite_eq_right h₀, ite_eq_right h₁,
      h, add_sub_cancel_right]
  · simp only [recover, shear, ite_eq_right hj, ite_eq_right hd, h]

private theorem shear_recover (p : ℕ) {u : R} (hu : 2*u = 1) (z : ℕ → R) :
    shear p (recover p u z) = z := by
  have h : ∀ a : R, 2*(u*a) = a := by intro a; rw [← mul_assoc, hu, one_mul]
  funext j
  by_cases hj : j = 0
  · simp [recover, shear, hj]
  by_cases hd : j ∈ doubles
  · obtain ⟨h₀, h₁⟩ := half hd
    simp only [recover, shear, ite_eq_right hj, ite_eq_left hd, ite_eq_right h₀, ite_eq_right h₁,
      h, sub_add_cancel]
  · simp only [recover, shear, ite_eq_right hj, ite_eq_right hd, h]

/-- Automorphism on normalized slot polynomials, including an inert variable
at zero. Only invertibility of two is needed for the simultaneous inverse. -/
def leadingEquiv {p : ℕ} (hp : 0 < p) {u : R} (hu : 2*u = 1) :
    MvPolynomial ℕ R ≃ₐ[R] MvPolynomial ℕ R :=
  AlgEquiv.ofAlgHom (aeval (leading p X)) (aeval (recover p (C u) X)) (by
    have h2 : 2 * C u = (1 : MvPolynomial ℕ R) := by
      simpa only [map_mul, map_ofNat, map_one] using congrArg (C (σ := ℕ)) hu
    rw [leading_eq_shear hp]
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    have h : aeval (R := R) (shear p (X : ℕ → MvPolynomial ℕ R)) (recover p (C u) X j) =
        recover p (C u) (shear p X) j := by
      by_cases hj : j = 0 <;> by_cases hd : j ∈ doubles <;> simp [recover, hj, hd]
    rw [h, recover_shear p h2]) (by
    have h2 : 2 * C u = (1 : MvPolynomial ℕ R) := by
      simpa only [map_mul, map_ofNat, map_one] using congrArg (C (σ := ℕ)) hu
    rw [leading_eq_shear hp]
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    have h : aeval (R := R) (recover p (C u) (X : ℕ → MvPolynomial ℕ R)) (shear p X j) =
        shear p (recover p (C u) X) j := by
      by_cases hj : j = 0 <;> by_cases hd : j ∈ doubles <;> simp [shear, hj, hd]
    rw [h, shear_recover p h2])

theorem leading_injective {p : ℕ} (hp : 0 < p) {u : R} (hu : 2*u = 1) :
    Function.Injective (aeval (R := R) (leading p (X : ℕ → MvPolynomial ℕ R))) :=
  (leadingEquiv hp hu).injective

#print axioms leadingEquiv
#print axioms leading_injective

theorem leading_pair {p i : ℕ} (hp : 0 < p) (hi : i ∈ indices) (z : ℕ → R) :
    leading p z i = 2*z i ∧
    leading p z (2*i) = 2*z (2*i)+(z i)^(2*p^i) := by
  have hi₀ := (pairs.2.2.2 i hi).1
  have hni := disjoint_left.mp pairs.2.2.1 hi
  have hd : 2*i ∈ doubles := double_iff.mpr ⟨i, hi, rfl⟩
  rw [leading_eq_shear hp]
  simp only [shear, ite_eq_right hi₀.ne', ite_eq_right hni,
    ite_eq_right (show 2*i ≠ 0 by omega), ite_eq_left hd, show 2*i/2=i by omega, and_self]

/-- Substitution in the normalized two-point parameter of a single pair.
This is the affine change used in the polynomial basis argument. -/
theorem leading_ratio {K : Type} [Field K] {p i : ℕ} [Fact p.Prime] [CharP K p]
    (ho : (2:K) ≠ 0) (hi : i ∈ indices) (z : ℕ → K) (hz : z i ≠ 0) :
    leading p z (2*i)/(leading p z i)^(2*p^i) =
    (4:K)⁻¹ + (z (2*i)/(z i)^(2*p^i)) * (2:K)⁻¹ := by
  obtain ⟨h₁, h₂⟩ := leading_pair (Fact.out (p := p.Prime)).pos hi z
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K) = 2*2 by norm_num]
    exact mul_ne_zero ho ho
  have hf : (2:K)^(2*p^i) = 4 := by
    rw [mul_comm 2 (p^i), pow_mul, ← iterateFrobenius_def, map_ofNat]
    norm_num
  rw [h₂, h₁, mul_pow, hf]
  field_simp
  ring

#print axioms leading_pair
#print axioms leading_ratio

/-- The explicit energy-jpʲ polynomial in the normalized square,
before applying the secondary weight. -/
def topSquare (p j : ℕ) : MvPolynomial ℕ R :=
  2*X j + ∑ h ∈ Ico 1 j, X h^(p^(j-h)) * X (j-h)^(p^h)

private theorem linear_homogeneous (p j : ℕ) :
    IsWeightedHomogeneous (slotScore p) (2 * X j : MvPolynomial ℕ R) (slotScore p j) := by
  simpa only [map_ofNat] using (isWeightedHomogeneous_X R (slotScore p) j).C_mul (2:R)

private theorem product_homogeneous (p h l : ℕ) :
    IsWeightedHomogeneous (slotScore p) (X h^(p^l) * X l^(p^h) : MvPolynomial ℕ R)
      (productScore p h l) := by
  simpa only [nsmul_eq_mul, Nat.cast_pow, productScore] using
    ((isWeightedHomogeneous_X R (slotScore p) h).pow (p^l)).mul
      ((isWeightedHomogeneous_X R (slotScore p) l).pow (p^h))

/-- The coefficientwise projection of the complete top-energy polynomial
onto secondary weight pʲwⱼ consists precisely of the simultaneous shears. -/
theorem secondary_component {p j : ℕ} (hp : 0 < p) (hj : 0 < j) :
    weightedHomogeneousComponent (slotScore p) (slotScore p j) (topSquare p j) =
      shear p (X : ℕ → MvPolynomial ℕ R) j := by
  rw [← leading_eq_shear hp, leading, ite_eq_right hj.ne', topSquare, map_add, map_sum,
    weightedHomogeneousComponent_eq_self (linear_homogeneous p j)]
  congr 1
  apply sum_congr rfl
  intro h _
  rw [weightedHomogeneousComponent_of_mem (product_homogeneous p h (j-h))]
  by_cases he : slotScore p j = productScore p h (j-h)
  · rw [ite_eq_left he, ite_eq_left he.symm]
  · rw [ite_eq_right he, ite_eq_right (Ne.symm he)]

/-- No higher secondary weight occurs in this top-energy polynomial. -/
theorem higher_component {p j : ℕ} (hp : 0 < p) {w : ℚ} (hw : slotScore p j < w) :
    weightedHomogeneousComponent (slotScore p) w (topSquare p j : MvPolynomial ℕ R) = 0 := by
  rw [topSquare, map_add, map_sum,
    weightedHomogeneousComponent_of_mem (linear_homogeneous p j), ite_eq_right hw.ne', zero_add]
  apply sum_eq_zero
  intro h hh
  obtain ⟨hh, ht⟩ := mem_Ico.mp hh
  have hv := (score_comparison hp hh (Nat.sub_pos_of_lt ht)).1
  rw [Nat.add_sub_of_le ht.le] at hv
  rw [weightedHomogeneousComponent_of_mem (product_homogeneous p h (j-h)),
    ite_eq_right (hv.trans_lt hw).ne']

#print axioms secondary_component
#print axioms higher_component

end WittABC.Project11.ReflectionH16
