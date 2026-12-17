import WittABC.AuxiliaryForms.SimultaneousBasis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Transport A.3, Step 4. A positive integral gap below the largest
weight kills all unwanted residue classes. No polynomial function
identity over a finite field is used. -/
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt MvPolynomial Finset
noncomputable section
variable {σ R K : Type*} [CommRing R] {w : σ → ℝ} {d e : ℝ}
  {f f' g g' : MvPolynomial σ R}

/-- A bounded approximation of f at its highest possible weight. -/
def Lead (w : σ → ℝ) (d : ℝ) (f g : MvPolynomial σ R) : Prop :=
  Deg w d g ∧ Deg w (d-1) (f-g)

theorem Lead.deg (hf : Lead w d f f') : Deg w d f := by
  have h := (hf.2.mono (by linarith : d-1 ≤ d)).add hf.1
  rwa [sub_add_cancel] at h

theorem Lead.mul (hf : Lead w d f f') (hg : Lead w e g g') :
    Lead w (d+e) (f*g) (f'*g') := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  rw [show f*g-f'*g' = (f-f')*g + f'*(g-g') by ring]
  exact ((hf.2.mul hg.deg).mono (by linarith)).add ((hf.1.mul hg.2).mono (by linarith))

theorem Lead.pow (hf : Lead w d f f') (k : ℕ) :
    Lead w (k*d) (f^k) (f'^k) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, pow_zero, pow_zero]
    exact ⟨Deg.one le_rfl, by rw [sub_self]; exact Deg.zero⟩
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ, pow_succ]
    exact ih.mul hf

theorem Lead.prod {ι : Type*} {T : Finset ι} {F G : ι → MvPolynomial σ R}
    {D : ι → ℝ} (h : ∀ i ∈ T, Lead w (D i) (F i) (G i)) :
    Lead w (∑ i ∈ T, D i) (∏ i ∈ T, F i) (∏ i ∈ T, G i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [sum_empty, prod_empty, prod_empty]
    exact ⟨Deg.one le_rfl, by rw [sub_self]; exact Deg.zero⟩
  | @insert i T hi ih =>
    rw [sum_insert hi, prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem strictWeight (hw : ∀ i, 0 < w i) {m n : σ →₀ ℕ} (hle : m ≤ n) (hne : m ≠ n) :
    Finsupp.weight w m < Finsupp.weight w n := by
  obtain ⟨k, rfl⟩ := le_iff_exists_add.mp hle
  have hk : k ≠ 0 := by intro h; apply hne; rw [h, add_zero]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hk
  have hp := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have h₁ := nsmul_le_weight (fun j => (hw j).le) k i
  rw [nsmul_eq_mul] at h₁
  rw [map_add]
  exact lt_add_of_pos_right _ ((mul_pos (by positivity) (hw i)).trans_le h₁)

variable [Fintype σ] {p : ℕ}

theorem monomialFull (I : σ →₀ ℕ) :
    (monomial I 1 : MvPolynomial σ R) = ∏ i, X i ^ I i := by
  rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (by simp)]

theorem projectBound (p : ℕ) (hw : ∀ i, 0 < w i)
    (h : Deg w (Finsupp.weight w (lastResidue p)) f) :
    project p (lastResidue p) f = C (f.coeff (lastResidue p)) := by
  classical
  ext m
  rw [projectCoeff, coeff_C]
  by_cases hm : m = 0
  · subst m
    simp
  · have hlt : Finsupp.weight w (lastResidue p) < Finsupp.weight w (lastResidue p + m) :=
      strictWeight hw le_self_add (by simpa [eq_comm] using hm)
    simp [h.coeff_eq_zero hlt, Ne.symm hm]

variable [Field K] [Algebra K R] [Fact p.Prime] [CharP K p] [CharP R p] [IsDomain R]

theorem covariantLeading (hw : ∀ i, 0 < w i)
    (ψ : MvPolynomial σ K →ₐ[K] MvPolynomial σ R) (L : σ → MvPolynomial σ R)
    (hl : ∀ i, Lead w (w i) (ψ (X i)) (L i)) (Δ : R)
    (hd : (∏ i, L i ^ (p-1)).coeff (lastResidue p) = Δ) :
    Covariant p ψ.toRingHom (C Δ) := by
  classical
  apply covariantBasis
  intro I hi
  have hb : I ≤ lastResidue p := fun i => by
    rw [lastResidue_apply]
    exact Nat.le_sub_one_of_lt (hi i)
  have hwle := weight_monotone (fun i => (hw i).le) hb
  have hL : Lead w (Finsupp.weight w I) (ψ (monomial I 1)) (∏ i, L i ^ I i) := by
    rw [monomialFull, map_prod, Finsupp.weight_eq_sum]
    simp only [map_pow, nsmul_eq_mul]
    exact Lead.prod (D := fun i => I i * w i) (fun i _ => (hl i).pow (I i))
  have hM : Deg w (Finsupp.weight w I) (monomial I (1 : K)) := Deg.monomial le_rfl
  rw [projectBound p hw (hL.deg.mono hwle), projectBound p hw (hM.mono hwle)]
  by_cases hi' : I = lastResidue p
  · subst I
    have he := hL.2.coeff_eq_zero (m := lastResidue p) (by linarith)
    rw [MvPolynomial.coeff_sub, sub_eq_zero] at he
    simp only [lastResidue_apply] at he
    rw [he, hd, coeff_monomial, ite_eq_left rfl, map_one, map_one, mul_one]
  · have hlt := strictWeight hw hb hi'
    rw [hL.deg.coeff_eq_zero hlt, hM.coeff_eq_zero hlt, map_zero, map_zero, map_zero, mul_zero]

#print axioms Lead.deg
#print axioms Lead.mul
#print axioms Lead.pow
#print axioms Lead.prod
#print axioms strictWeight
#print axioms monomialFull
#print axioms projectBound
#print axioms covariantLeading
end
end WittABC.Generic
