import WittABC.Project11.Application
import WittABC.ABC.HeightCutoff
import Mathlib.Tactic.FinCases

/-!
S. Pineda Montoya, Height §§7.2 and 8.2, reduced two-row system.
All coordinates are positive integers. The single residual factor per
entry is separate from the columns, which carry only the retained factors.
-/
noncomputable section
namespace WittABC.Excess.ReducedArray
open MvPolynomial Real Finset

variable {t : Triple} {r D : ℕ} (z : ReducedArray t r D)

abbrev Var := Fin 2 ⊕ Fin 3 ⊕ (Fin 3 × ↥z.E)
abbrev Col := (Fin 3 × ↥z.E) ⊕ Fin 2

theorem card_var : Fintype.card z.Var = 3*(r-D)+5 := by
  simp only [Var, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, z.cardinality]
  omega

theorem card_col : Fintype.card z.Col = 3*(r-D)+2 := by
  simp only [Col, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, z.cardinality]

def entry (t : Triple) : Fin 3 → ℕ
  | 0 => t.a
  | 1 => t.b
  | 2 => t.c

def groups : (i : Fin 3) → ThinFactors (entry t i) z.E
  | 0 => z.a
  | 1 => z.b
  | 2 => z.c

theorem entry_bounds (t : Triple) (i : Fin 3) :
    0 < entry t i ∧ entry t i ≤ t.c := by
  have ha := t.a_pos
  have hb := t.b_pos
  have hc := t.sum
  fin_cases i <;> change 0 < _ ∧ _ ≤ t.c <;> simp [entry] <;> omega

def input : z.Var → ℕ
  | .inl j => entry t j.castSucc
  | .inr (.inl i) => (z.groups i).rest
  | .inr (.inr (i,e)) => (z.groups i).block e.val

def point (v : z.Var) : ℤ := z.input v

theorem input_bounds (v : z.Var) : 0 < z.input v ∧ z.input v ≤ t.c := by
  rcases v with j | i | ⟨i,e⟩
  · exact entry_bounds t j.castSucc
  · refine ⟨(z.groups i).rest_pos, le_trans ?_ (entry_bounds t i).2⟩
    apply Nat.le_of_dvd (entry_bounds t i).1
    exact (z.groups i).decomp.symm ▸ dvd_mul_right _ _
  · refine ⟨(z.groups i).block_pos e.val e.property, le_trans ?_ (entry_bounds t i).2⟩
    apply Nat.le_of_dvd (entry_bounds t i).1
    conv_rhs => rw [(z.groups i).decomp]
    refine dvd_mul_of_dvd_right ?_ _
    have he := (mem_Icc.mp (z.subset e.property)).1
    exact dvd_trans (dvd_pow_self _ (by omega : e.val ≠ 0))
      (dvd_prod_of_mem (fun a => (z.groups i).block a ^ a) e.property)

def summand : Fin 3 → MvPolynomial z.Var ℤ
  | 0 => X (.inl 0)
  | 1 => X (.inl 1)
  | 2 => X (.inl 0) + X (.inl 1)

def product (i : Fin 3) : MvPolynomial z.Var ℤ :=
  X (.inr (.inl i)) * ∏ e : ↥z.E, X (.inr (.inr (i,e))) ^ e.val

def relation (i : Fin 3) := z.summand i - z.product i

def column (j : ℕ) : z.Col → MvPolynomial z.Var ℤ
  | .inl ie => if j = 0 then X (.inr (.inr ie)) else 1
  | .inr l => if j = 0 then 1 else z.summand l.succ

def multiplicity (d s κ j : ℕ) : z.Col → ℕ
  | .inl ie => if j = 0 then (ie.2.val - 1)*d - 4*s^2*ie.2.val else 0
  | .inr _ => if j = 0 then 0 else 3*κ+2

def weight : z.Var → ℝ
  | .inl j => log (entry t j.castSucc) / (4*t.H)
  | .inr _ => 1/4

def cap (d N κ j : ℕ) : ℝ :=
  if j = 0 then
    d * (log t.a / (4*t.H) + log t.b / (4*t.H)) + ((N : ℝ) - 2*d)/4
  else (2*(κ : ℝ)+1)/2

def system (d s N κ : ℕ) : Project11.System z.Var (Fin 3) z.Col where
  point := z.point
  rel := z.relation
  col := z.column
  mult := z.multiplicity d s κ
  weight := z.weight
  cap := cap (t := t) d N κ
  avoid := ((t.b * t.c : ℕ) : ℤ)

theorem eval_summand (i : Fin 3) : eval z.point (z.summand i) = (entry t i : ℤ) := by
  fin_cases i <;> simp [summand, point, input, entry, ← t.sum]

theorem eval_relation (i : Fin 3) : eval z.point (z.relation i) = 0 := by
  rw [relation, map_sub, eval_summand, product, map_mul, map_prod, eval_X, sub_eq_zero]
  simp only [map_pow, eval_X, point, input]
  simp only [← Nat.cast_pow, ← Nat.cast_prod, ← Nat.cast_mul]
  rw [Finset.prod_coe_sort z.E (fun e => (z.groups i).block e ^ e),
    ← (z.groups i).decomp]

theorem degree_summand (i : Fin 3) : (z.summand i).totalDegree ≤ 1 := by
  fin_cases i
  · simp [summand]
  · simp [summand]
  · exact (totalDegree_add ..).trans (by simp)

theorem degree_relation (i : Fin 3) : (z.relation i).totalDegree ≤ r^2+1 := by
  have he : (∑ e : ↥z.E, e.val) ≤ r^2 := by
    calc
      _ ≤ ∑ _ : ↥z.E, r := sum_le_sum fun e _ => (mem_Icc.mp (z.subset e.property)).2
      _ = (r-D)*r := by simp [z.cardinality]
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right r (Nat.sub_le _ _)
  refine (totalDegree_sub ..).trans (max_le ((z.degree_summand i).trans (by omega)) ?_)
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_X, Nat.add_comm]
  apply Nat.add_le_add_right
  exact (totalDegree_finsetProd ..).trans (by simpa only [totalDegree_X_pow] using he)

private theorem coeff_summand (i : Fin 3) (b : z.Var →₀ ℕ) :
    (z.summand i).coeff b = 0 ∨ (z.summand i).coeff b = 1 := by
  have h : Finsupp.single (.inl 0 : z.Var) (1 : ℕ) ≠ Finsupp.single (.inl 1) 1 := by
    intro he
    have hv := congrArg (fun a : z.Var →₀ ℕ => a (.inl 0)) he
    simp at hv
  fin_cases i <;> simp only [summand, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, coeff_X]
  all_goals split_ifs <;> first | decide | grind

private theorem coeff_product (i : Fin 3) (b : z.Var →₀ ℕ) :
    (z.product i).coeff b = 0 ∨ (z.product i).coeff b = 1 := by
  simp only [product, X, monomial_pow, one_pow, ← monomial_sum_one, monomial_mul_monomial,
    one_mul, coeff_monomial]
  split <;> decide

theorem coeff_relation (i : Fin 3) (b : z.Var →₀ ℕ) :
    ((z.relation i).coeff b).natAbs ≤ 1 := by
  rw [relation, coeff_sub]
  rcases z.coeff_summand i b with hs|hs <;>
    rcases z.coeff_product i b with hp|hp <;> rw [hs,hp] <;> decide

theorem degree_column (j : ℕ) (f : z.Col) : (z.column j f).totalDegree ≤ 1 := by
  rcases f with ie|l <;> simp only [column] <;> split
  · simp
  · simp
  · simp
  · exact z.degree_summand _

theorem coeff_column (j : ℕ) (f : z.Col) (b : z.Var →₀ ℕ) :
    ((z.column j f).coeff b).natAbs ≤ 1 := by
  rcases f with ie|l <;> simp only [column] <;> split
  · rw [coeff_X]; split <;> decide
  · rw [coeff_one]; split <;> decide
  · rw [coeff_one]; split <;> decide
  · rcases z.coeff_summand l.succ b with h|h <;> rw [h] <;> decide

#print axioms card_var
#print axioms card_col
#print axioms input_bounds
#print axioms eval_summand
#print axioms eval_relation
#print axioms degree_summand
#print axioms degree_relation
#print axioms coeff_relation
#print axioms degree_column
#print axioms coeff_column

end WittABC.Excess.ReducedArray
