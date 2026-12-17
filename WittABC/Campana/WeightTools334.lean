import WittABC.Campana.Jets334

/-! Campana, Lemma 3.3. Calculus of the two upper weight constraints
in Project 11's polynomial spaces. -/
noncomputable section
namespace WittABC.Campana.OneRow
open MvPolynomial Finset
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {ι K : Type} [Field K] {dep : ι → ℕ}
abbrev Wt (p : ℕ) (ω : ι → ℝ) (r : ℝ) (f : idealMvPowerSeries K dep) : Prop :=
  f ∈ submoduleDep p dep K ω r

namespace Wt
variable {p : ℕ} {ω : ι → ℝ} {x y z : ℝ} {A B : idealMvPowerSeries K dep}

theorem mono (h : Wt p ω x A) (hxy : x ≤ y) : Wt p ω y A := by
  intro a ha
  exact le_trans (show asIdealEqP p ω a ≤ x from h ha) hxy

theorem mul (ha : Wt p ω x A) (hb : Wt p ω y B) : Wt p ω (x+y) (A * B) := by
  classical
  intro d hd
  obtain ⟨a,ha',b,hb',rfl⟩ := Finset.mem_add.mp (support_mul A B hd)
  change asIdealEqP p ω (a+b) ≤ x+y
  rw [asIdealEqP, map_add]
  exact add_le_add (show asIdealEqP p ω a ≤ x from ha ha') (show asIdealEqP p ω b ≤ y from hb hb')

theorem add (ha : Wt p ω x A) (hb : Wt p ω x B) : Wt p ω x (A + B) :=
  Submodule.add_mem _ ha hb

theorem sub (ha : Wt p ω x A) (hb : Wt p ω x B) : Wt p ω x (A - B) :=
  Submodule.sub_mem _ ha hb

theorem C (c : K) : Wt p ω 0 (MvPolynomial.C c : idealMvPowerSeries K dep) := by
  rw [Wt, C_apply, submoduleDep, monomial_mem_restrictSupport]
  exact Or.inl (show asIdealEqP p ω _ ≤ 0 from (map_zero _).le)

theorem one : Wt p ω 0 (1 : idealMvPowerSeries K dep) := by
  simpa using (C (p := p) (ω := ω) (dep := dep) (1 : K))

theorem pow (ha : Wt p ω x A) (n : ℕ) : Wt p ω (n*x) (A^n) := by
  induction n with
  | zero => simpa using (one (p := p) (ω := ω) (K := K) (dep := dep))
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul ha

theorem sum {α : Type} (s : Finset α) {f : α → idealMvPowerSeries K dep}
    (h : ∀ j ∈ s, Wt p ω x (f j)) : Wt p ω x (∑ j ∈ s, f j) :=
  Submodule.sum_mem _ h

theorem prod {α : Type} (s : Finset α) {f : α → idealMvPowerSeries K dep}
    {r : α → ℝ} (h : ∀ j ∈ s, Wt p ω (r j) (f j)) :
    Wt p ω (∑ j ∈ s, r j) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (one (p := p) (ω := ω) (K := K) (dep := dep))
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem var (v : elimInr dep) : Wt p ω (ω v.1.1 * natDegreeBound p v)
    (X v : idealMvPowerSeries K dep) := by
  rw [← pow_one (X v), X_pow_eq_monomial, Wt, submoduleDep, monomial_mem_restrictSupport]
  left
  change asIdealEqP p ω _ ≤ _
  rw [asIdealEqP, Finsupp.weight_single, one_smul]

theorem X₀ (i : ι) : Wt p ω (ω i / p)
    (X (⟨(i,0), by exact Nat.lt_succ_of_le (by simp)⟩ : elimInr (fun _ : ι => 2)) : idealMvPowerSeries K (fun _ : ι => 2)) := by
  refine (var (p := p) (ω := ω) (K := K) (dep := fun _ : ι => 2) ⟨(i,0), Nat.zero_lt_succ 1⟩).mono ?_
  change ω i * ((p:ℝ)^1 / (p:ℝ)^2) ≤ _
  rw [pow_one]
  by_cases hp : (p : ℝ) = 0
  · simp [hp]
  · field_simp
    exact le_rfl

theorem X₁ (i : ι) (hp : 0 < p) : Wt p ω (ω i)
    (X (⟨(i,1), by exact Nat.lt_succ_of_le (by simp)⟩ : elimInr (fun _ : ι => 2)) : idealMvPowerSeries K (fun _ : ι => 2)) := by
  refine (var (p := p) (ω := ω) (K := K) (dep := fun _ : ι => 2) ⟨(i,1), Nat.lt_succ_self 1⟩).mono ?_
  change ω i * ((p:ℝ)^2 / (p:ℝ)^2) ≤ _
  simp [show (p:ℝ) ≠ 0 by positivity]

theorem homog_bound (ha : Wt p ω x A) (hb : Wt p ω y B) (n : ℕ) (P : Polynomial K)
    (hh : ∀ i j : ℕ, i+j = n → P.coeff i ≠ 0 → i*x + j*y ≤ z) :
    Wt p ω z (aeval ![A,B] (P.homogenize n)) := by
  rw [Polynomial.homogenize, map_sum]
  apply Wt.sum
  rintro ⟨i,j⟩ hij
  have hij' : i+j = n := mem_antidiagonal.mp hij
  dsimp only
  by_cases hc : P.coeff i = 0
  · rw [hc, map_zero, map_zero]
    exact Submodule.zero_mem _
  have hi : i ≤ n := by omega
  rw [show j = n-i by omega, ← Polynomial.homogenize_monomial hi,
    ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.homogenize_C_mul,
    Polynomial.homogenize_X_pow hi, map_mul, map_mul, map_pow, map_pow, aeval_C,
    aeval_X, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, show n-i = j by omega]
  exact ((C (P.coeff i)).mul ((ha.pow i).mul (hb.pow j))).mono (by simpa using hh i j hij' hc)

theorem homog (ha : Wt p ω x A) (hb : Wt p ω x B) (n : ℕ) (P : Polynomial K) :
    Wt p ω (n*x) (aeval ![A,B] (P.homogenize n)) := by
  refine homog_bound ha hb n P fun i j hij _ => ?_
  rw [← hij, Nat.cast_add, add_mul]

end Wt
end WittABC.Campana.OneRow
