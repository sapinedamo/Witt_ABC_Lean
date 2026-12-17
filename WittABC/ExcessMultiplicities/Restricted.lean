import WittABC.Project11.Binary
import WittABC.Project11.Specialization
import WittABC.ExcessMultiplicities.PrimeColumns

/-! Height §8, reduced system. Pass the full Project 11 certificate through
the map setting deleted factors to one. The target still contains both
summand variables, the three residuals and both extra columns. -/

noncomputable section
namespace WittABC.Excess.ReducedArray
open MvPolynomial Real Arithmetic.RationalAbc
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry
open WittABC.Project11.Specialization

variable {t : Triple} {r D : ℕ} (z : ReducedArray t r D)

/-- Exponent e in the paper is indexed by e-1 in Project 11. -/
def fullIndex (e : ↥z.E) : Fin r :=
  ⟨e.val-1, by have := Finset.mem_Icc.mp (z.subset e.property); omega⟩

theorem fullIndex_succ (e : ↥z.E) : (z.fullIndex e).val + 1 = e.val := by
  change e.val - 1 + 1 = e.val
  have := Finset.mem_Icc.mp (z.subset e.property)
  omega

def restrictVar : EncodingVar r → Option z.Var
  | .inl i => some (.inl i)
  | .inr (.inl i) => some (.inr (.inl i))
  | .inr (.inr (i,j)) =>
    if h : j.val + 1 ∈ z.E then some (.inr (.inr (i,⟨j.val+1,h⟩))) else none

def keepCol : z.Col → Place r
  | .inl (i,e) => .inl (i, z.fullIndex e)
  | .inr i => .inr i

private theorem kept_variable (i : Fin 3) (e : ↥z.E) :
    z.restrictVar (.inr (.inr (i,z.fullIndex e))) = some (.inr (.inr (i,e))) := by
  simp only [restrictVar, fullIndex_succ, dite_eq_left e.property]

private theorem restrict_summand (i : Fin 3) :
    ordinary z.restrictVar (abcForm r i) = z.summand i := by
  fin_cases i <;> simp [abcForm, summand, ordinary, restrictVar]

theorem restrict_relation (i : Fin 3) :
    ordinary z.restrictVar (factorizationRelation r i) = z.relation i := by
  rw [factorizationRelation, map_sub, restrict_summand, relation, map_mul, map_prod, product]
  have hr : ordinary z.restrictVar (X (.inr (.inl i))) = X (.inr (.inl i)) := by
    rw [ordinary, aeval_X]; rfl
  rw [hr]
  congr 2
  symm
  refine Fintype.prod_of_injective z.fullIndex ?_ _ _ ?_ ?_
  · intro e f h
    exact Subtype.ext ((z.fullIndex_succ e).symm.trans
      ((congrArg (fun x : Fin r => x.val+1) h).trans (z.fullIndex_succ f)))
  · intro j hj
    have h : j.val + 1 ∉ z.E := fun h => hj ⟨⟨_,h⟩, Fin.ext (Nat.add_sub_cancel j.val 1)⟩
    simp [map_pow, ordinary, restrictVar, h]
  · intro e
    rw [map_pow, ordinary, aeval_X, kept_variable, fullIndex_succ, Option.elim_some]

theorem restrict_column (j : ℕ) (f : z.Col) :
    ordinary z.restrictVar (stageFactor r j (z.keepCol f)) = z.column j f := by
  rcases f with ⟨i,e⟩ | i <;> cases j <;>
    simp [stageFactor, keepCol, column, restrict_summand]
  rw [ordinary, aeval_X, kept_variable, Option.elim_some]

theorem restrict_multiplicity (m d κ j : ℕ) (f : z.Col) :
    stageMultiplicity r m d κ j (z.keepCol f) = z.multiplicity d (m+1) κ j f := by
  rcases f with ⟨i,e⟩ | i <;> cases j <;>
    simp [stageMultiplicity, keepCol, multiplicity, fullIndex_succ]
  rfl

/-- We extend the weights of deleted factors by 1/4. -/
def fullWeight (t : Triple) (r : ℕ) : EncodingVar r → ℝ
  | .inl i => log (entry t i.castSucc) / (4*t.H)
  | .inr _ => 1/4

theorem fullWeight_bounds (t : Triple) (i : EncodingVar r) :
    0 ≤ fullWeight t r i ∧ fullWeight t r i ≤ 1/4 := by
  rcases i with j | j
  · have h := entry_bounds t j.castSucc
    have hc : 0 < t.H := log_pos (by
      exact_mod_cast (show 1 < t.c by rw [← t.sum]; have := t.a_pos; have := t.b_pos; omega))
    have hlog : log (entry t j.castSucc) ≤ t.H :=
      log_le_log (by exact_mod_cast h.1) (by exact_mod_cast h.2)
    rw [fullWeight]
    exact ⟨div_nonneg (log_natCast_nonneg _) (by positivity),
      (div_le_iff₀ (by positivity : 0 < 4*t.H)).mpr (by linarith)⟩
  · rw [fullWeight]; norm_num

private theorem restrict_weight (i : EncodingVar r) (j : z.Var) (h : z.restrictVar i = some j) :
    z.weight j = fullWeight t r i := by
  rcases i with l | l | ⟨l,b⟩
  · cases h; rfl
  · cases h; rfl
  · rw [restrictVar] at h
    split at h
    · cases h; rfl
    · contradiction

private theorem restrict_cap (t : Triple) (r d N κ : ℕ) :
    stageDegreeBound d N κ (fullWeight t r) = cap (t := t) d N κ := by
  funext j
  cases j with
  | zero =>
    change (_ + _) * (d:ℝ) + _ = _
    rw [mul_comm]
    rfl
  | succ j => rfl

set_option maxHeartbeats 800000

/-- The actual certificate of Height, with its original multiplicity, is
in the reduced space. All prime and degree hypotheses are explicit. -/
theorem restricted_membership {m d N κ k p : ℕ} [Fact p.Prime]
    (hmem : PrimePlaceCarrierCondition_3) (hcert : SpacePtsConditionCondition r m d N κ)
    (hm : 1 ≤ m) (hd : 2*d ≤ N) (hsize : minSize r N κ ≤ k) (hp : k < p) :
    grpOver p _ (PrimeFieldClosure p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) ∈
      (z.system d (m+1) N κ).space (m+1) k 2 p := by
  let K := PrimeFieldClosure p
  have hfull := hmem p r m d N κ k (fullWeight t r) hcert hm hd hsize hp (fullWeight_bounds t)
  have hmap := specialize_null_all (p := p) (K := PrimeFieldClosure p) (k := k)
    (Nat.succ_pos m) z.restrictVar z.keepCol (factorizationRelation r) (stageFactor r)
    (stageMultiplicity r m d κ) (fun i => (fullWeight_bounds t i).1) z.restrict_weight
    (stageDegreeBound d N κ (fullWeight t r)) 2
  conv_rhs at hmap => rw [restrict_cap]
  simp only [restrict_relation, restrict_column, restrict_multiplicity] at hmap
  have hpoly : slots K (m+1) z.restrictVar
      (grpOver p (fun _ : EncodingVar r => m+1) K
        ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1))) =
      grpOver p (fun _ : z.Var => m+1) K
        ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) := by
    have fixed (i : Fin 2) : slots K (m+1) z.restrictVar
        (grpOver p (fun _ : EncodingVar r => m+1) K (X (.inl i))) =
        grpOver p (fun _ : z.Var => m+1) K (X (.inl i)) := by
      rw [grpOver, grpOver, aeval_X, aeval_X, map_pow]
      simp only [aevalIdentity, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]
      erw [slots, aeval_X]
      rfl
    simp only [map_pow, map_mul, map_add, fixed]
  exact hmap ⟨_,hfull,hpoly⟩

#print axioms restrict_relation
#print axioms restrict_column
#print axioms restrict_multiplicity
#print axioms restricted_membership

end WittABC.Excess.ReducedArray
