import WittABC.Project11.Application
/-! Project 11, readable edition 91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14.
Selected definitions for the full two-row certificate and elimination.
Only the import list and section layout have been adapted.
License and notice in Vendor/Project11. -/
noncomputable section
open MvPolynomial
namespace ArithmeticProofFramework.PrimePowerModules
abbrev Pt (A : Type) := Fin 7 → A
def sig {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → A) : Pt A :=
  ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v, ![z 0, z 1 ^ e * z 2, z 0] v, 0, 0, z 1, z 2, z 1]
namespace WittCoordinatePolynomials
variable {ι : Type}
def valuationLtOne_2 [DecidableEq ι] (T : Finset ι) : ι → ℝ := fun l => if l ∈ T then 1 else 0
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def sigInProof (v : Fin 3) (e : ℕ) : Pt p (Fin 2) (idealMvPowerSeries K (depInProof 3 (m + 1))) :=
  ![sig v e (aevalIdentity p (depInProof 3 (m + 1)) K) 0, sig v e (aevalIdentity p (depInProof 3 (m + 1)) K) 1]

def succPos : elimInr (depInProof 3 (m + 1)) := ⟨(1, 0), Nat.succ_pos m⟩

def submoduleInProof_101 (s : ℝ) : Submodule K (idealMvPowerSeries K (depInProof 3 (m + 1))) := restrictSupport K {a | s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m}

def submoduleInProof_122 (v : Fin 3) (e : ℕ) (g : ℝ) : Submodule K (idealMvPowerSeries K (depInProof 2 (m + 1))) :=
  ⨅ I : ProjectiveVarietiesCondition (depInProof 2 (m + 1)), (submoduleInProof_101 p K m (g - (e + m + 1) * asIdealEqP p 1 I)).comap
    ((ev K _ (sigInProof p K m v e)).toLinearMap ∘ₗ D p K I)
end WittCoordinatePolynomials
end ArithmeticProofFramework.PrimePowerModules

namespace Arithmetic.RationalAbc
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

abbrev EncodingVar (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r
abbrev Place (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

def abcForm (r : ℕ) : Fin 3 → MvPolynomial (EncodingVar r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)]
def factorizationRelation (r : ℕ) (v : Fin 3) : MvPolynomial (EncodingVar r) ℤ :=
  abcForm r v - X (.inr (.inl v)) * ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1)
def stageFactor (r : ℕ) : ℕ → Place r → MvPolynomial (EncodingVar r) ℤ
  | 0, .inl x => X (.inr (.inr x))
  | _ + 1, .inr i => abcForm r i.succ
  | _, _ => 1
def stageMultiplicity (r m D κ : ℕ) : ℕ → Place r → ℕ
  | 0, .inl x => (x.2 : ℕ) * D - 4 * (m + 1) ^ 2 * ((x.2 : ℕ) + 1)
  | _ + 1, .inr _ => 3 * κ + 2
  | _, _ => 0
def stageDegreeBound {r : ℕ} (D N κ : ℕ) (τ : EncodingVar r → ℝ) : ℕ → ℝ
  | 0 => (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
  | _ + 1 => (2 * κ + 1) / 2
section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def submoduleInProof_171 (D N : ℕ) : Submodule K (idealMvPowerSeries K (depInProof 2 (m + 1))) :=
  submoduleDep p _ K 1 N ⊓ (⨅ i : Fin 2, submoduleDep p _ K (valuationLtOne_2 {i}) ((N : ℝ) - D)) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), submoduleInProof_122 p K m v e (((e : ℝ) - 1) * D - (e + m + 1) * (4 * m + 3))
def mvPolynomialInProof_118 : idealMvPowerSeries K (depInProof 2 (m + 1)) →ₐ[K] idealMvPowerSeries K fun _ : EncodingVar r => m + 1 :=
  ev K _ fun i => aevalIdentity p (fun _ : EncodingVar r => m + 1) K (.inl i)
def placeCarrier : Pt p (Fin 3) (idealMvPowerSeries K fun _ : EncodingVar r => m + 1) :=
  fun v => aeval (aevalIdentity p (fun _ : EncodingVar r => m + 1) K) (factorizationRelation r v)
def submoduleInProof_89 (D N κ k : ℕ) (τ : EncodingVar r → ℝ) : ℕ → Submodule K (idealMvPowerSeries K fun _ : EncodingVar r => m + 1) :=
  null p K (m + 1) k (placeCarrier p K r m) τ (stageDegreeBound D N κ τ)
    fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom K) (stageFactor r j f)) ^ stageMultiplicity r m D κ j f
end Prime

def SpacePtsConditionCondition (r m D N κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
    δ ≤ κ ∧ grpOver p _ (PrimeFieldClosure p) h ∈ submoduleInProof_171 p (PrimeFieldClosure p) r m D N * submoduleDep p _ (PrimeFieldClosure p) 1 δ
def PrimePlaceCarrierCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m D N κ k : ℕ) (τ : EncodingVar r → ℝ), SpacePtsConditionCondition r m D N κ →
  1 ≤ m → 2 * D ≤ N → minSize r N κ ≤ k → k < p → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  grpOver p _ (PrimeFieldClosure p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) ∈ submoduleInProof_89 p (PrimeFieldClosure p) r m D N κ k τ 2

end Arithmetic.RationalAbc
