import WittABC.Project11.SquareFactors

/-!
Height, prop:alt-square. The tensor product is taken directly inside
the multivariate polynomial algebra. Its normalized pivot is a single
monomial with coefficient one.
-/
noncomputable section
namespace WittABC.Project11.SquareH16
open MvPolynomial Finset ReflectionH16
open scoped Classical

variable {p : ℕ} {K : Type} [Field K]

theorem product_column {ι : Type} (U : Finset ι) (i : ι → ℕ) (a : ι → ℕ)
    {t : K} (ht : 2*t=1) (hp : 0 < p) (hz : ∀ j, i j = 0 → a j = 0) :
    Column p (∏ j ∈ U, factor p (i j) (a j) t)
      (monomial (∑ j ∈ U, peak p (i j) (a j)) 1)
      (∑ j ∈ U, a j • E p (i j)) (∑ j ∈ U, a j • slotScore p (i j))
      (∑ j ∈ U, reflectedTerm p (i j) (a j)) := by
  induction U using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty, ← C_apply, map_one]
    exact ⟨isWeightedHomogeneous_one .., isWeightedHomogeneous_one .., by rw [map_one]; exact init_one _⟩
  | @insert j U hj ih =>
    simp only [prod_insert hj, sum_insert hj]
    have h := factor_column ht hp (i j) (a j) (hz j)
    refine ⟨h.energy.mul ih.energy, h.score.mul ih.score, ?_⟩
    have hl := h.pivot.mul ih.pivot
    rw [monomial_mul_monomial, one_mul] at hl
    rw [map_mul]
    exact hl

theorem pivot_independent {ι : Type} [Fintype ι] {m : ι → ℕ →₀ ℕ} (h : Function.Injective m) :
    LinearIndependent K (fun i => monomial (m i) (1:K)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have he := congrArg (fun f : MvPolynomial ℕ K => f.coeff (m i)) hc
  simp only [coeff_sum, coeff_smul, smul_eq_mul, coeff_monomial] at he
  rw [sum_eq_single_of_mem i (mem_univ _)] at he
  · simpa using he
  intro j _ hj
  simp [h.ne hj]

#print axioms product_column
#print axioms pivot_independent
end WittABC.Project11.SquareH16
