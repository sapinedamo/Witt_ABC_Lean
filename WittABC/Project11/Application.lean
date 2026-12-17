import WittABC.Project11.Vanishing
import WittABC.Project11.Cost
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith

/-! Integer vanishing in the notation of Campana §3.1 and Height §7.2.
The upstream proof of Uniform is applied in the composed kernel export. -/
noncomputable section
namespace WittABC.Project11
open Arithmetic ArithmeticProofFramework MvPolynomial Real
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ResidueGeometry

abbrev Uniform := RationalAbc.UniformCriterionBudget IntegerPrimeVanishingCriterion budget

theorem height_nat {x : ℕ} (hx : 0 < x) : intLogHeight (x : ℤ) = log x := by
  have h : (1 : ℝ) ≤ x := by exact_mod_cast hx
  simp [intLogHeight, abs_of_nonneg, max_eq_right h]

theorem smallCoeffs {ι : Type} {F : MvPolynomial ι ℤ} {k : ℕ}
    (d : F.totalDegree ≤ k) (c : ∀ b, (F.coeff b).natAbs ≤ 1) {J : ℝ}
    (hJ : 0 ≤ J) (Q : ℕ) : CharZeroCondition k Q J F := by
  refine ⟨d, fun b => ?_⟩
  have h : |(F.coeff b : ℝ)| ≤ 1 := by exact_mod_cast (Int.abs_le_one_iff.mpr (by
    have hb := c b
    omega) : |F.coeff b| ≤ 1)
  simpa [intLogHeight, max_eq_left h] using hJ

structure System (ι κ φ : Type) where
  point : ι → ℤ
  rel : κ → MvPolynomial ι ℤ
  col : ℕ → φ → MvPolynomial ι ℤ
  mult : ℕ → φ → ℕ
  weight : ι → ℝ
  cap : ℕ → ℝ
  avoid : ℤ

namespace System
variable {ι κ φ : Type} (d : System ι κ φ)

def space (n k s p : ℕ) [Fact p.Prime] :=
  Arithmetic.null p (PrimeFieldClosure p) n k
    (fun i => aeval (aevalIdentity p (fun _ : ι => n) (PrimeFieldClosure p)) (d.rel i))
    d.weight d.cap (fun j f => grpOver p _ _
      (MvPolynomial.map (Int.castRingHom _) (d.col j f)) ^ d.mult j f) s

def atPoint (n p : ℕ) [Fact p.Prime] :=
  ev (PrimeFieldClosure p) (fun _ : ι => n) (wittVector_2 p (PrimeFieldClosure p) d.point)

structure Valid [Fintype φ] (s k : ℕ) (J : ℝ) : Prop where
  coordinates : ∀ i, intLogHeight (d.point i) ≤ d.weight i * J ∧ d.weight i ≤ 1/4
  relations : ∀ i, (∀ Q, CharZeroCondition k Q J (d.rel i)) ∧ eval d.point (d.rel i) = 0
  columns : ∀ j < s, ∀ i, (∀ Q, CharZeroCondition k Q J (d.col j i)) ∧
    d.mult j i ≤ k ∧ 0 < eval d.point (d.col j i) ∧ intLogHeight (eval d.point (d.col j i)) ≤ J/4
  coprime : ∀ j < s, Pairwise fun f g => IsCoprime (eval d.point (d.col j f)) (eval d.point (d.col j g))
  margin : ∀ j < s, 0 ≤ d.cap j ∧ d.cap j + 1/k ≤
    ∑ f, d.mult j f * (intLogHeight (eval d.point (d.col j f)) / J)
  regular : d.avoid ≠ 0
  height : intLogHeight d.avoid ≤ k * J

theorem prime (source : Uniform) [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k a : ℕ} {J : ℝ} (hi : Fintype.card ι ≤ a) (hr : Fintype.card κ ≤ a)
    (hc : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hsk : s ≤ k) (hJ : (budget a s n k : ℝ) ≤ J) (ok : d.Valid s k J) :
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p:ℤ) ∣ d.avoid ∧ k < p ∧
      ∀ F ∈ d.space n k s p, d.atPoint n p F = 0 := by
  apply source ι κ φ n s a k hi hr hc ha hak hn hnk hsk J d.point d.rel d.col
    d.mult d.weight d.cap d.avoid hJ ok.coordinates _ _ ok.regular ok.height
  · exact fun i => ⟨(ok.relations i).1 _, (ok.relations i).2⟩
  · intro j hj
    exact ⟨fun f => ⟨(ok.columns j hj f).1 _, (ok.columns j hj f).2⟩,
      ok.coprime j hj, ok.margin j hj⟩

end System
#print axioms System.prime
#print axioms smallCoeffs
end WittABC.Project11
