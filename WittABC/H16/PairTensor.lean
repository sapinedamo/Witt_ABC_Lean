import WittABC.Project11.TwoPointH16
import WittABC.Project11.ReflectionH16

/-! Height §§5–6, leading square after fixing the unpaired exponents
and the sixteen pair invariants. Work in the product of the sixteen
coefficient boxes, so that extracting an initial coefficient never
requires a tie-breaking order inside an energy level. -/
noncomputable section
namespace WittABC.H16.PairTensor
open WittABC.Project11.TwoPoint WittABC.Project11.ReflectionH16
open Polynomial Finset Module
open scoped Classical
set_option maxHeartbeats 1000000

abbrev I := ↥indices
abbrev Box (M : I → ℕ) := ∀ i, Fin (M i + 1)

variable {K : Type} [Field K] {M : I → ℕ} {p : ℕ}

def wt (p : ℕ) (h : Box M) := ∑ i, p^(2*i.val) * (h i).val

def flip (h : Box M) : Box M := fun i => ⟨M i - (h i).val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

theorem flip_flip (h : Box M) : flip (flip h) = h := by
  funext i
  apply Fin.ext
  exact Nat.sub_sub_self (Nat.le_of_lt_succ (h i).isLt)

theorem strict (hp : 0 < p) {h g : Box M} (hle : ∀ i, h i ≤ g i) (hne : h ≠ g) :
    wt p h < wt p g := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  refine sum_lt_sum (fun j _ => Nat.mul_le_mul_left _ (hle j)) ⟨i,mem_univ i,?_⟩
  exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (hle i) (Fin.val_injective.ne hi)) (by positivity)

/-- A column of the tensor product matrix in the ordinary monomial coordinates. -/
def column (P : ∀ i, Fin (M i+1) → K[X]) (h x : Box M) : K :=
  ∏ i, (P i (h i)).coeff (x i).val

theorem below {P : ∀ i, Fin (M i+1) → K[X]} {h d x : Box M}
    (ho : ∀ i, Order (P i (h i)) (d i).val) (hc : column P h x ≠ 0) : ∀ i, d i ≤ x i := by
  intro i
  by_contra! hi
  apply hc
  exact prod_eq_zero (mem_univ i) (X_pow_dvd_iff.mp (ho i).1 _ hi)

theorem pivot {P : ∀ i, Fin (M i+1) → K[X]} {h d : Box M}
    (ho : ∀ i, Order (P i (h i)) (d i).val) : column P h d ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => (ho i).2

/-- The least active weight survives in each initial column, including ties.
The target predicate can be an arbitrary truncation containing the pivots. -/
theorem independent_rows {J : Type} [Fintype J] (hp : 0 < p)
    (P : ∀ i, Fin (M i+1) → K[X]) (h d : J → Box M) (hd : Function.Injective d)
    (ho : ∀ j i, Order (P i (h j i)) (d j i).val)
    (keep : Box M → Prop) (hk : ∀ j, keep (d j)) :
    LinearIndependent K (fun j => fun x : Subtype keep => column P (h j) x.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hz (n : ℕ) : ∀ j, wt p (d j) = n → c j = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j hj
      let x : Subtype keep := ⟨d j,hk j⟩
      have he := congrFun hc x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
      rw [sum_eq_single j] at he
      · exact (mul_eq_zero.mp he).resolve_right (pivot (ho j))
      · intro a _ ha
        by_cases hh : column P (h a) (d j) = 0
        · exact mul_eq_zero_of_right _ hh
        have hl := strict hp (below (ho a) hh) (hd.ne ha)
        rw [hj] at hl
        exact mul_eq_zero_of_left (ih _ hl a rfl) _
      · simp
  exact fun j => hz _ j rfl

def source (K : Type) [Field K] (M : I → ℕ) (i : I) := item (M := M i) K
def target (K : Type) [Field K] (M : I → ℕ) (i : I) (h : Fin (M i + 1)) :=
  change (2:K)⁻¹ (item K h)

/-- The products of the two-point polynomials give a basis of the entire box. -/
theorem input_independent (ho : (2:K) ≠ 0) (M : I → ℕ) :
    LinearIndependent K (column (source K M)) := by
  have h := independent_rows (by decide : 0 < 2) (source K M) id id Function.injective_id
    (fun j i => order_input ho (j i)) (fun _ => True) (fun _ => trivial)
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply (Fintype.linearIndependent_iff.mp h) c
  funext x
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, id] using congrFun hc x.val

def tensorBasis (ho : (2:K) ≠ 0) (M : I → ℕ) : Basis (Box M) K (Box M → K) :=
  basisOfLinearIndependentOfCardEqFinrank' _ (input_independent ho M) (finrank_pi K).symm

def shear (ho : (2:K) ≠ 0) (M : I → ℕ) : (Box M → K) →ₗ[K] (Box M → K) :=
  (tensorBasis ho M).constr K (column (target K M))

theorem shear_column (ho : (2:K) ≠ 0) (h : Box M) :
    shear ho M (column (source K M) h) = column (target K M) h := by
  have he : tensorBasis ho M h = column (source K M) h := by
    rw [tensorBasis, coe_basisOfLinearIndependentOfCardEqFinrank']
  rw [← he, shear, Basis.constr_basis]

def restrict (K : Type) [Field K] (M : I → ℕ) (p t : ℕ) :
    (Box M → K) →ₗ[K] ({x : Box M // wt p x < t} → K) where
  toFun f x := f x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rows (ho : (2:K) ≠ 0) (M : I → ℕ) (p l t : ℕ) :=
  (restrict K M p t).comp ((shear ho M).comp (LinearMap.ker (restrict K M p l)).subtype)

/-- The full sixteen-pair leading block at fixed energy. The cutoffs are
the fixed invariant minus the input and output weight bounds. -/
theorem tensor_rank (ho : (2:K) ≠ 0) (hp : 0 < p) (M : I → ℕ) (l t : ℕ) :
    Fintype.card {h : Box M // l ≤ wt p h ∧ wt p (flip h) < t} ≤
      finrank K (LinearMap.range (rows ho M p l t)) := by
  let J := {h : Box M // l ≤ wt p h ∧ wt p (flip h) < t}
  have hin (j : J) : column (source K M) j.val ∈ LinearMap.ker (restrict K M p l) := by
    rw [LinearMap.mem_ker]
    funext x
    change column (source K M) j.val x.val = 0
    by_contra hn
    have hle : ∀ i, j.val i ≤ x.val i := below (fun i => order_input ho (j.val i)) hn
    have hw : wt p j.val ≤ wt p x.val :=
      sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hle i))
    exact (not_le.mpr x.property) (j.property.1.trans hw)
  let f : J → ↥(LinearMap.ker (restrict K M p l)) := fun j => ⟨_,hin j⟩
  let A := rows ho M p l t
  let v : J → ↥(LinearMap.range A) := fun j => ⟨A (f j), f j, rfl⟩
  suffices hv : LinearIndependent K v from hv.fintype_card_le_finrank
  apply LinearIndependent.of_comp (LinearMap.range A).subtype
  have he : (LinearMap.range A).subtype ∘ v =
      (fun j : J => fun x : {x : Box M // wt p x < t} =>
        column (target K M) j.val x.val) := by
    funext j x
    change shear ho M (column (source K M) j.val) x.val = _
    rw [shear_column]
  rw [he]
  refine independent_rows hp (target K M) (fun j : J => j.val) (fun j => flip j.val)
    ?_ (fun j i => order_output ho (inv_ne_zero ho) (j.val i))
    (fun x => wt p x < t) (fun j => j.property.2)
  intro a b hab
  apply Subtype.ext
  exact (flip_flip a.val).symm.trans ((congrArg flip hab).trans (flip_flip b.val))

#print axioms tensorBasis
#print axioms tensor_rank
end WittABC.H16.PairTensor
