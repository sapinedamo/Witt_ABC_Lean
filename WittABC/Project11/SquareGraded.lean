import WittABC.Project11.SquareEnergy

/-!
# Passage to the graded square

Height, prop:fourpairs and prop:alt-square. Project an arbitrary bounded
polynomial first at its energy cutoff, then at a secondary cutoff on
that piece. This computes the corresponding component of the actual
substitution and transfers the output support restriction.
-/
noncomputable section
namespace WittABC.Project11.SquareH16
open OAI.NumberTheory.ABC.Witt MvPolynomial Finset ReflectionH16
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {R : Type} [CommRing R]

section Initial
variable {M : Type} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]
variable {w : ℕ → M} {d e : M} {f g x y : MvPolynomial ℕ R}

def Cap (w : ℕ → M) (d : M) (f : MvPolynomial ℕ R) :=
  OnSupp (fun a => Finsupp.weight w a ≤ d) f

structure Initial (w : ℕ → M) (d : M) (f x : MvPolynomial ℕ R) : Prop where
  hom : IsWeightedHomogeneous w x d
  rest : OnSupp (fun a => Finsupp.weight w a < d) (f-x)

omit [IsOrderedAddMonoid M] in
theorem Initial.cap (h : Initial w d f x) : Cap w d f := by
  have hs : Cap w d (f-x) := fun a ha => (h.rest a ha).le
  have ht : Cap w d x := fun _ ha => (h.hom (mem_support_iff.mp ha)).le
  rw [← sub_add_cancel f x]
  exact OnSupp.add hs ht

omit [IsOrderedAddMonoid M] in
theorem Initial.project (h : Initial w d f x) : weightedHomogeneousComponent w d f = x := by
  have hz : weightedHomogeneousComponent w d (f-x) = 0 :=
    weightedHomogeneousComponent_eq_zero' d _ fun a ha => (h.rest a ha).ne
  rw [map_sub, weightedHomogeneousComponent_eq_self h.hom] at hz
  exact sub_eq_zero.mp hz

omit [IsOrderedAddMonoid M] in
theorem initial (h : Cap w d f) : Initial w d f (weightedHomogeneousComponent w d f) := by
  refine ⟨weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  intro a ha
  have hn := mem_support_iff.mp ha
  rw [coeff_sub, coeff_weightedHomogeneousComponent] at hn
  split at hn
  · exact False.elim (hn (sub_self _))
  · next hne =>
    rw [sub_zero] at hn
    exact lt_of_le_of_ne (h _ (mem_support_iff.mpr hn)) hne

theorem Initial.mul (h : Initial w d f x) (k : Initial w e g y) :
    Initial w (d+e) (f*g) (x*y) := by
  refine ⟨h.hom.mul k.hom, ?_⟩
  rw [show f*g-x*y = (f-x)*g+x*(g-y) by ring]
  apply OnSupp.add
  · refine OnSupp.mul h.rest k.cap ?_
    intro a b ha hb
    rw [map_add]
    exact add_lt_add_of_lt_of_le ha hb
  · have hx : Cap w d x := fun _ ha => (h.hom (mem_support_iff.mp ha)).le
    refine OnSupp.mul hx k.rest ?_
    intro a b ha hb
    rw [map_add]
    exact add_lt_add_of_le_of_lt ha hb

omit [IsOrderedAddMonoid M] in
theorem init_one (w : ℕ → M) : Initial w 0 (1 : MvPolynomial ℕ R) 1 := by
  exact ⟨isWeightedHomogeneous_one .., by rw [sub_self]; exact OnSupp.zero⟩

theorem Initial.pow (h : Initial w d f x) (n : ℕ) :
    Initial w (n • d) (f^n) (x^n) := by
  induction n with
  | zero => simpa using (init_one (R := R) w)
  | succ n ih =>
    rw [succ_nsmul, pow_succ, pow_succ]
    exact ih.mul h

omit [IsOrderedAddMonoid M] in
theorem Initial.scale (h : Initial w d f x) (a : R) :
    Initial w d (C a*f) (C a*x) := by
  refine ⟨h.hom.C_mul a, ?_⟩
  rw [← mul_sub]
  exact h.rest.C_mul a

private theorem init_monomial {u v : ℕ → MvPolynomial ℕ R}
    (hu : ∀ i, Initial w (w i) (u i) (v i)) (m : ℕ →₀ ℕ) :
    Initial w (Finsupp.weight w m) (aeval u (monomial m (1:R)))
      (aeval v (monomial m (1:R))) := by
  induction m using Finsupp.induction_linear with
  | zero =>
    rw [← C_apply, map_one, map_one, map_one, map_zero]
    exact init_one _
  | single i n =>
    rw [← X_pow_eq_monomial, map_pow, map_pow, aeval_X, aeval_X, Finsupp.weight_single]
    exact (hu i).pow n
  | add a b ha hb =>
    have he : monomial (a+b) (1:R) = monomial a 1 * monomial b 1 := by
      rw [monomial_mul_monomial, one_mul]
    rw [he, map_mul, map_mul, map_add]
    exact ha.mul hb

/-- Taking a highest component commutes with a substitution bounded by
the variable weights, after taking each variable's highest component. -/
theorem graded_eval {u v : ℕ → MvPolynomial ℕ R}
    (hf : Cap w d f) (hu : ∀ i, Cap w (w i) (u i))
    (hv : ∀ i, weightedHomogeneousComponent w (w i) (u i) = v i) :
    weightedHomogeneousComponent w d (aeval u f) =
      aeval v (weightedHomogeneousComponent w d f) := by
  have hs (i : ℕ) : Initial w (w i) (u i) (v i) := by
    rw [← hv i]
    exact initial (hu i)
  conv_lhs => rw [f.as_sum]
  rw [weightedHomogeneousComponent_apply d f, map_sum, map_sum, map_sum, sum_filter]
  apply sum_congr rfl
  intro m hm
  have he := (init_monomial hs m).scale (f.coeff m)
  have hmul : C (f.coeff m) * monomial m 1 = monomial m (f.coeff m) := by
    rw [C_mul_monomial, mul_one]
  rw [← hmul, map_mul (aeval u), map_mul (aeval v), aeval_C, aeval_C, algebraMap_eq]
  split
  · next hm' => rw [← hm']; exact he.project
  · next hm' =>
    apply weightedHomogeneousComponent_eq_zero'
    intro a ha
    exact ((he.cap a ha).trans_lt (lt_of_le_of_ne (hf m hm) hm')).ne

end Initial
#print axioms graded_eval
variable {p : ℕ} [Fact p.Prime] [CharP R p]

omit [CharP R p] in
theorem firstPart_cap (j : ℕ) :
    Cap (slotScore p) (slotScore p j) (firstPart p j : MvPolynomial ℕ R) := by
  intro a ha
  by_cases hj : j = 0
  · subst j
    rw [firstPart, ite_eq_left rfl] at ha
    exact ((isWeightedHomogeneous_X R (slotScore p) 0) (mem_support_iff.mp ha)).le
  rw [firstPart, ite_eq_right hj] at ha
  by_contra! hw
  have he := higher_component (R := R) (Fact.out (p := p.Prime)).pos hw
  have hc := congrArg (fun g : MvPolynomial ℕ R => g.coeff a) he
  dsimp at hc
  rw [coeff_weightedHomogeneousComponent, ite_eq_left rfl] at hc
  exact mem_support_iff.mp ha hc

omit [CharP R p] in
theorem firstPart_shear (j : ℕ) :
    weightedHomogeneousComponent (slotScore p) (slotScore p j) (firstPart p j) =
      shear p (X : ℕ → MvPolynomial ℕ R) j := by
  by_cases hj : j = 0
  · subst j
    rw [firstPart, shear, ite_eq_left rfl, ite_eq_left rfl,
      weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_X ..)]
  rw [firstPart, ite_eq_right hj]
  exact secondary_component (Fact.out (p := p.Prime)).pos (Nat.pos_of_ne_zero hj)

def grade (p : ℕ) (d : ℝ) (e : ℚ) (f : MvPolynomial ℕ R) :=
  weightedHomogeneousComponent (slotScore p) e (weightedHomogeneousComponent (E p) d f)

/-- Both thresholds apply to a general polynomial. The second bound is
required only on the leading energy piece. -/
theorem square_grade {d : ℝ} {e : ℚ} {f : MvPolynomial ℕ R}
    (hd : Deg (E p) d f)
    (he : Cap (slotScore p) e (weightedHomogeneousComponent (E p) d f)) :
    grade p d e (aeval (psi p : ℕ → MvPolynomial ℕ R) f) = aeval (shear p (X : ℕ → MvPolynomial ℕ R)) (grade p d e f) := by
  unfold grade
  rw [graded_eval (w := E p) (d := d) (f := f) hd (psi_energy (p := p) (R := R)) (psi_part (p := p) (R := R))]
  exact graded_eval he firstPart_cap firstPart_shear

/-- The leading image inherits the original output support restriction,
including the upper bound on positive-slot weight. -/
theorem square_grade_support {d : ℝ} {e : ℚ} {f : MvPolynomial ℕ R}
    (hd : Deg (E p) d f)
    (he : Cap (slotScore p) e (weightedHomogeneousComponent (E p) d f))
    {P : (ℕ →₀ ℕ) → Prop} (h : OnSupp P (aeval (psi p : ℕ → MvPolynomial ℕ R) f)) :
    OnSupp P (aeval (shear p (X : ℕ → MvPolynomial ℕ R)) (grade p d e f)) := by
  rw [← square_grade hd he]
  intro a ha
  rw [grade, support_weightedHomogeneousComponent, support_weightedHomogeneousComponent] at ha
  exact h a (mem_filter.mp (mem_filter.mp ha).1).1

#print axioms Initial.cap
#print axioms Initial.project
#print axioms initial
#print axioms Initial.mul
#print axioms init_one
#print axioms Initial.pow
#print axioms Initial.scale
#print axioms firstPart_cap
#print axioms firstPart_shear
#print axioms square_grade
#print axioms square_grade_support

end WittABC.Project11.SquareH16
