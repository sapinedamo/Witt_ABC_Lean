import WittABC.Project11.Elimination
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Height §3. Project 11 (91ea0fd9, see Vendor/Project11), adapted from
AuxiliaryBinaryForms/Chart, MatrixWittVector, WittVectorMemMvPolynomial,
WittCoordinatePolynomials/PolynomialMapAlgHom and ExplicitBoundsAssembly/SizeValue.
The sharp hypothesis only uses the original polynomial and finite exponents. -/

noncomputable section
open MvPolynomial
namespace WittVectorDegrees
variable (p : ℕ) [Fact p.Prime] {n : ℕ}

def coeffEqSupport (k : Type*) [CommRing k] (S : Type*) [CommRing S] [Algebra k S] :
    WittVector p k →+* WittVector p S := WittVector.map (algebraMap k S)

def arithmeticActionImpl {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    Fin n → WittVector p S := (B.map (coeffEqSupport p k S)).mulVec z

end WittVectorDegrees
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}
def mapDomainEqDegree [DecidableEq ι] (a : ProjectiveVarietiesCondition dep) (l : ι) : ℕ := Finsupp.weight (fun v : elimInr dep => if v.1.1 = l then p ^ v.1.2 else 0) a

namespace XNeZeroWeightTheory
def matrixInProof_227 (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

def fieldIdentity (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, 1; 0, 1]]

theorem matrixEqOne_39 (A : Type) [CommRing A] (v : Fin 3) : matrixInProof_227 A v * fieldIdentity A v = 1 := by
  fin_cases v
  · simp [matrixInProof_227, fieldIdentity]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matrixInProof_227, fieldIdentity]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [matrixInProof_227, fieldIdentity]

variable {p} [Fact p.Prime] {K : Type} [Field K]

theorem arithmeticActionEqSub {S : Type} [CommRing S] [Algebra K S] (v : Fin 3) (a b : WittVector p S) :
    WittVectorDegrees.arithmeticActionImpl (matrixInProof_227 (WittVector p K) v) ![a, b] = ![![a, b, a - b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [matrixInProof_227, WittVectorDegrees.arithmeticActionImpl, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]

end XNeZeroWeightTheory
end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.XNeZeroWeightTheory
namespace Arithmetic.ChartVanishingPolynomial
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
def supportMatrix (e : ℕ) : Pt p (Fin 2) (idealMvPowerSeries K (depInProof 3 (m + 1))) :=
  ![aevalIdentity p (depInProof 3 (m + 1)) K 1 ^ e * aevalIdentity p (depInProof 3 (m + 1)) K 2, aevalIdentity p (depInProof 3 (m + 1)) K 0]

def PrimeCharPCondition_78 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (e g : ℕ) (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))), B' * B = 1 →
  X (succPos m) ^ g ∣ ev K _ (WittVectorDegrees.arithmeticActionImpl B' (supportMatrix p K m e)) P →
  X (succPos m) ^ g ∣ X (succPos m) ^ ((e + m) * (mapDomainEqDegree p I 0 + mapDomainEqDegree p I 1)) * ev K _ (WittVectorDegrees.arithmeticActionImpl B' (supportMatrix p K m e)) (D p K I P)

end Arithmetic.ChartVanishingPolynomial

namespace WittABC.Project11
open Arithmetic Arithmetic.ChartVanishingPolynomial Arithmetic.WittCoordinateVanishing
open Arithmetic.RationalAbc ArithmeticProofFramework.ResidueGeometry

def DepDerivative : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    {K : Type} [CommRing K] {ω : ι → ℝ} {γ : ℝ} {Q : idealMvPowerSeries K dep}
    [Fintype ι] [DecidableEq ι] (I : ProjectiveVarietiesCondition dep),
    Q ∈ submoduleDep p dep K ω γ → D p K I Q ∈ submoduleDep p dep K ω (γ - asIdealEqP p ω I)

def NonnegativeDegree : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ},
    (∀ l, 0 ≤ ω l) → ∀ a : ProjectiveVarietiesCondition dep, 0 ≤ asIdealEqP p ω a

def JetDerivative : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}
    {P : idealMvPowerSeries K (depInProof 2 (m + 1))} {v : Fin 3} {e : ℕ} {g : ℝ},
    P ∈ submoduleInProof_122 p K m v e g →
    ∀ I : ProjectiveVarietiesCondition (depInProof 2 (m + 1)),
      D p K I P ∈ submoduleInProof_122 p K m v e (g - (e + m + 1) * asIdealEqP p 1 I)

def SharpForms (r m d N : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], r < p → factorialInProof_5 2 m N < p →
    ∃ P : idealMvPowerSeries (PrimeFieldClosure p) (depInProof 2 (m + 1)),
      P ≠ 0 ∧ P ∈ submoduleDep_2 p _ _ 1 N ∧
      (∀ j : Fin 2, P ∈ submoduleDep p _ _ (valuationLtOne_2 {j}) ((N : ℝ) - d - 1)) ∧
      ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r →
        X (succPos m) ^ ((e-1) * (d * p^m)) ∣
          ev (PrimeFieldClosure p) _ (sigInProof p (PrimeFieldClosure p) m v e) P

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem sig_matrix (v : Fin 3) (e : ℕ) :
    sigInProof p K m v e = WittVectorDegrees.arithmeticActionImpl
      (matrixInProof_227 (WittVector p K) v) (supportMatrix p K m e) := by
  rw [supportMatrix, arithmeticActionEqSub]
  rfl

private theorem gLeAdd {σ : Type} {R : MvPolynomial σ K} {u : σ} {g k : ℕ}
    (hdvd : X u ^ g ∣ X u ^ k * R) {b : σ →₀ ℕ} (hb : b ∈ R.support) : g ≤ k + b u := by
  obtain ⟨S, hS⟩ := hdvd
  have hc : (X u ^ k * R).coeff (Finsupp.single u k + b) = R.coeff b := by
    rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_left le_self_add, add_tsub_cancel_left,
      one_mul]
  rw [hS, X_pow_eq_monomial, coeff_monomial_mul'] at hc
  split_ifs at hc with hle
  · simpa using Finsupp.single_le_iff.1 hle
  · exact absurd hc.symm (mem_support_iff.1 hb)

private def wt (p : ℕ) {m : ℕ} (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) : ℕ :=
  Finsupp.weight (fun v : elimInr (depInProof 2 (m + 1)) => p ^ v.1.2) b

private theorem addIdentity_237 (p : ℕ) {m : ℕ} (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    mapDomainEqDegree p b 0 + mapDomainEqDegree p b 1 = wt p b := by
  simp only [mapDomainEqDegree, wt, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib,
    ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

private theorem sumIdentity_14 (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) : asIdealEqP p 1 I = (wt p I : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, wt, natDegreeBound, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp

private theorem jet_of_order (order : PrimeCharPCondition_78) [CharP K p] {d e : ℕ}
    {v : Fin 3} {P : idealMvPowerSeries K (depInProof 2 (m + 1))} (he : 1 ≤ e)
    (h : X (succPos m) ^ ((e-1) * (d * p^m)) ∣ ev K _ (sigInProof p K m v e) P) :
    P ∈ submoduleInProof_122 p K m v e (((e:ℝ) - 1) * d) := by
  simp only [submoduleInProof_122, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  intro I b hb
  rw [sig_matrix] at h hb
  have hd := order p K m (fieldIdentity (WittVector p K) v) (matrixInProof_227 (WittVector p K) v) e _ P I
      (matrixEqOne_39 _ v) h
  have hle := (Nat.cast_le (α := ℝ)).2 (gLeAdd hd hb)
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have hdegImpl : asIdealEqP p 1 I = ((mapDomainEqDegree p I 0 : ℝ) + mapDomainEqDegree p I 1) / (p : ℝ) ^ m := by
    rw [sumIdentity_14, ← addIdentity_237, Nat.cast_add]

  show ((e : ℝ) - 1) * d - (e + m + 1) * asIdealEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m
  rw [le_div_iff₀ hq, sub_mul, hdegImpl, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
  push_cast [Nat.cast_sub he] at hle
  nlinarith

private theorem jet_mono {v : Fin 3} {e : ℕ} {g g' : ℝ}
    {P : idealMvPowerSeries K (depInProof 2 (m + 1))} (h : P ∈ submoduleInProof_122 p K m v e g) (hg : g' ≤ g) :
    P ∈ submoduleInProof_122 p K m v e g' := by
  simp only [submoduleInProof_122, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
  intro I a ha
  exact (sub_le_sub_right hg _).trans (h I ha)

theorem localForms (dep : DepDerivative) (pos : NonnegativeDegree) (jet : JetDerivative)
    (order : PrimeCharPCondition_78) {r m d N : ℕ} (forms : SharpForms r m d N) :
    LocalForms r m d N := by
  intro p inst hr hκ
  obtain ⟨P,hP,hPN,hPj,hPv⟩ := forms p hr hκ
  refine ⟨P,hP,hPN,?_⟩
  intro I hI
  have h1 : 0 ≤ asIdealEqP p 1 I := pos (fun _ => zero_le_one) I
  simp only [submoduleInProof_171, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨⟨?_, fun j => ?_⟩, fun v e he her => ?_⟩
  · have hh : P ∈ submoduleDep p _ _ 1 N := by
      intro a ha
      exact (show asIdealEqP p 1 a = N from hPN ha).le
    have hD := dep I hh
    intro a ha
    exact (show asIdealEqP p 1 a ≤ (N:ℝ) - asIdealEqP p 1 I from hD ha).trans (sub_le_self _ h1)
  · have hj : 0 ≤ asIdealEqP p (valuationLtOne_2 {j}) I := pos
      (fun l => by unfold valuationLtOne_2; split <;> norm_num) I
    have hD := dep I (hPj j)
    intro a ha
    exact (show asIdealEqP p (valuationLtOne_2 {j}) a ≤ (N:ℝ) - d - 1 -
      asIdealEqP p (valuationLtOne_2 {j}) I from hD ha).trans (by linarith)
  · refine jet_mono (jet (jet_of_order order he (hPv v e he her)) I) ?_
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hI (by positivity)) _

#print axioms localForms
end WittABC.Project11
