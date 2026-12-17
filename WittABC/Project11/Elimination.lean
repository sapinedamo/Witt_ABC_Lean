import WittABC.Project11.Binary

/-! Binary elimination and homogeneous extraction at the factorial budget.
The three general theorems are applied from the Project 11 proof export.
The remaining premise concerns only characteristic-p polynomials. -/
noncomputable section
namespace WittABC.Project11
open Arithmetic Arithmetic.RationalAbc Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry

def Graded : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} {K : Type} [Field K], (∀ l, 1 ≤ dep l) →
    ∀ {f : MvPolynomial ι K} {δ : ℕ}, f.IsHomogeneous δ →
      grpOver p dep K f ∈ submoduleDep_2 p dep K 1 δ

def Lift : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} {K : Type} [Field K] {c γ δ : ℝ} {Q R : idealMvPowerSeries K dep},
    Q ∈ submoduleDep_2 p dep K 1 γ → R ∈ submoduleDep_2 p dep K 1 δ →
    R ∈ idealDep p c Q →
    R ∈ Submodule.span K {x | ∃ I : ProjectiveVarietiesCondition dep,
      asIdealEqP p 1 I ≤ c ∧ ∃ A ∈ submoduleDep p dep K 1 δ, x = D p K I Q * A}

def LocalForms (r m d N : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], r < p → factorialInProof_5 2 m N < p →
    ∃ Q : idealMvPowerSeries (PrimeFieldClosure p) (depInProof 2 (m+1)),
      Q ≠ 0 ∧ Q ∈ submoduleDep_2 p _ _ 1 N ∧
      ∀ I : ProjectiveVarietiesCondition (depInProof 2 (m+1)), asIdealEqP p 1 I ≤ 4 * m + 3 →
        D p _ I Q ∈ submoduleInProof_171 p _ r m d N

theorem certificate (elim : MvPolynomialCertIsHomogeneousData) (graded : Graded)
    (lift : Lift) {r m d N : ℕ} (hN : 1 ≤ N) (forms : LocalForms r m d N) :
    SpacePtsConditionCondition r m d N (factorialInProof_5 2 m N) := by
  intro p inst hr hκ
  obtain ⟨Q,hQ,hQN,derivs⟩ := forms p hr hκ
  obtain ⟨h,δ,hne,hh,hδ,hI⟩ := elim p (PrimeFieldClosure p) 2 m N Q N hN hκ hQ hQN le_rfl
  refine ⟨h,δ,hne,hh,hδ,?_⟩
  refine Submodule.span_le.2 ?_ (lift hQN (graded (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I,hIc,A,hA,rfl⟩
  refine Submodule.mul_mem_mul (derivs I ?_) hA
  push_cast at hIc
  linarith

#print axioms certificate
end WittABC.Project11
