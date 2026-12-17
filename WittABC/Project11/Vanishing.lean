/-
Copyright 2026 Levent Alpöge and Andrew V. Sutherland.
Licensed under Apache 2.0. See References/AAC/Project11/91ea0fd9/LICENSE and NOTICE.
Adapted from Project 11, readable edition 91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14.
Selected definitions only, imports reduced and namespace sections regrouped.
See Reports/Project11Vanishing.md for file locations and scope.
-/
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.WittVector.Basic

/-! The integer vanishing criterion, its uniform version, and derivative elimination.
The conclusion uses the prime field closure and one prime for an entire submodule. -/
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable (p : ℕ) [Fact p.Prime]

abbrev PrimeFieldClosure : Type := AlgebraicClosure (ZMod p)

end ArithmeticProofFramework.ResidueGeometry

namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

def elimInr {ι : Type} (dep : ι → ℕ) : Type := {v : ι × ℕ // v.2 < dep v.1}

abbrev idealMvPowerSeries (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) : Type := MvPolynomial (elimInr dep) K

abbrev ProjectiveVarietiesCondition {ι : Type} (dep : ι → ℕ) : Type := elimInr dep →₀ ℕ

abbrev Pt (p : ℕ) (ι : Type) (S : Type) : Type := ι → WittVector p S

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def natDegreeBound (v : elimInr dep) : ℝ := (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1

def asIdealEqP (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) : ℝ := Finsupp.weight (fun v => ω v.1.1 * natDegreeBound p v) a

section depInProof_152
variable (K : Type) [CommRing K] (dep)

def submoduleDep (ω : ι → ℝ) (γ : ℝ) : Submodule K (idealMvPowerSeries K dep) := restrictSupport K {a | asIdealEqP p ω a ≤ γ}

def submoduleDep_3 (ω : ι → ℝ) (γ : ℝ) : Submodule K (idealMvPowerSeries K dep) := restrictSupport K {a | γ ≤ asIdealEqP p ω a}

def submoduleDep_2 (ω : ι → ℝ) (γ : ℝ) : Submodule K (idealMvPowerSeries K dep) := restrictSupport K {a | asIdealEqP p ω a = γ}

end depInProof_152

variable [Fact p.Prime]

section maps
variable {p} (K : Type) [CommRing K]

def ev (dep : ι → ℕ) {S : Type} [CommRing S] [Algebra K S] (z : Pt p ι S) : idealMvPowerSeries K dep →ₐ[K] S :=
  aeval fun v => (z v.1.1).coeff v.1.2

def Pt.map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : Pt p ι S) : Pt p ι S' :=
  fun l => WittVector.map f (z l)

variable (p dep) in
def aevalIdentity : Pt p ι (idealMvPowerSeries K dep) := fun l =>
  WittVector.mk p fun j => if h : j < dep l then X (⟨(l, j), h⟩ : elimInr dep) else 0

variable (p dep) in
def isRelPrimeBind : idealMvPowerSeries K dep →ₐ[K] idealMvPowerSeries (idealMvPowerSeries K dep) dep :=
  ev K dep (Pt.map (C : idealMvPowerSeries K dep →+* idealMvPowerSeries (idealMvPowerSeries K dep) dep) (aevalIdentity p dep K) + aevalIdentity p dep (idealMvPowerSeries K dep))

variable (p) in
def D (I : ProjectiveVarietiesCondition dep) : Module.End K (idealMvPowerSeries K dep) :=
  ((lcoeff (idealMvPowerSeries K dep) I).restrictScalars K).comp (isRelPrimeBind p dep K).toLinearMap

variable (p) in
def wittVector_2 (y : ι → ℤ) : Pt p ι K := fun l => (y l : WittVector p K)

end maps

section
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

variable (p K dep) in
def grpOver : MvPolynomial ι K →ₐ[K] idealMvPowerSeries K dep := aeval fun l => (aevalIdentity p dep K l).coeff 0 ^ p ^ (dep l - 1)

variable (p) in
def idealDep (c : ℝ) (Q : idealMvPowerSeries K dep) : Ideal (idealMvPowerSeries K dep) := Ideal.span {x | ∃ I : ProjectiveVarietiesCondition dep, asIdealEqP p 1 I ≤ c ∧ x = D p K I Q}

end

abbrev depInProof (d n : ℕ) : Fin d → ℕ := fun _ => n

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def intLogHeight (x : ℤ) : ℝ := Real.log (max 1 |(x : ℝ)|)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
def submoduleInProof_15 (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) : Submodule K (idealMvPowerSeries K fun _ : ι => n) :=
  (submoduleDep_3 p (fun _ : κ => n) K 1 1 ⊓ submoduleDep p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap
def null (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n) :
    ℕ → Submodule K (idealMvPowerSeries K fun _ : ι => n)
  | 0 => ⊥
  | j + 1 => null r τ γ U j ⊔ submoduleDep p _ K 1 k ⊓ submoduleDep p _ K τ (γ j) ⊓
      ⨅ f, (Submodule.span K {U j f} ⊔ submoduleInProof_15 p K n k r ⊔ null r τ γ U j) * submoduleDep p _ K 1 k
end
def CharZeroCondition {ι : Type} (k Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) : Prop := F.totalDegree ≤ k ∧ ∀ a, Q * intLogHeight (F.coeff a) ≤ J

def IntegerPrimeVanishingCriterion (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, intLogHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ i, CharZeroCondition k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, CharZeroCondition k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        intLogHeight (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (intLogHeight (eval z (u j f)) / J)) →
    M ≠ 0 → intLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ null p (ResidueGeometry.PrimeFieldClosure p) n k (fun i => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ i)) τ γ
        (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) F = 0

namespace RationalAbc

def UniformCriterionBudget (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)

end RationalAbc

namespace WittCoordinateVanishing

def factorialInProof_5 (r m N : ℕ) : ℕ := (r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)

def FactorialMvPolynomialCondition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] : Prop :=
  ∀ (r m N : ℕ) (Q : idealMvPowerSeries K (depInProof r (m + 1))) (γ : ℝ), 1 ≤ N → factorialInProof_5 r m N < p → Q ≠ 0 → Q ∈ submoduleDep_2 p _ K 1 γ → γ ≤ N →
    ∃ (h : MvPolynomial (Fin r) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ factorialInProof_5 r m N ∧
      grpOver p _ K h ∈ idealDep p (2 * (r * m) + 1 + r) Q

def MvPolynomialCertIsHomogeneousData : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], FactorialMvPolynomialCondition p K

end WittCoordinateVanishing
end Arithmetic
