import WittABC.Project11.Vanishing

/-! Height §8.2. Omitted coordinates go to the Witt vector one, and every
retained column uses its original multiplicity. Formal relation weights
are imposed before the substitution. -/

noncomputable section
namespace WittABC.Project11.Specialization
open MvPolynomial Arithmetic
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {ι ι' κ φ φ' : Type} {K : Type} [Field K] {n k p : ℕ}

abbrev Slots (K ι : Type) [Field K] (n : ℕ) :=
  idealMvPowerSeries K (fun _ : ι => n)

/-- An omitted factor is specialized to the integer one. -/
def ordinary (e : ι → Option ι') : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial ι' ℤ :=
  aeval fun i => (e i).elim 1 X

/-- On slots the image of a deleted variable is (1,0,…,0). -/
def slots (K : Type) [Field K] (n : ℕ) (e : ι → Option ι') :
    Slots K ι n →ₐ[K] Slots K ι' n :=
  aeval fun v => (e v.1.1).elim (if v.1.2 = 0 then 1 else 0)
    fun i => X (⟨(i,v.1.2),v.2⟩ : elimInr (fun _ : ι' => n))

private theorem bound_mul {ω : ι → ℝ} {x y : ℝ} {A B : Slots K ι n}
    (ha : A ∈ submoduleDep p _ K ω x) (hb : B ∈ submoduleDep p _ K ω y) :
    A * B ∈ submoduleDep p _ K ω (x+y) := by
  classical
  intro d hd
  obtain ⟨a,ha',b,hb',rfl⟩ := Finset.mem_add.mp (support_mul A B hd)
  change asIdealEqP p ω (a+b) ≤ x+y
  rw [asIdealEqP, map_add]
  exact add_le_add (show asIdealEqP p ω a ≤ x from ha ha') (show asIdealEqP p ω b ≤ y from hb hb')

private theorem bound_one {ω : ι → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    (1 : Slots K ι n) ∈ submoduleDep p _ K ω x := by
  rw [← map_one (C : K →+* _), C_apply, submoduleDep, monomial_mem_restrictSupport]
  exact Or.inl (show asIdealEqP p ω _ ≤ x from (map_zero _).trans_le hx)

private theorem bound_monomial (e : ι → Option ι') {ω : ι → ℝ} {ω' : ι' → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (he : ∀ i j, e i = some j → ω' j = ω i)
    (d : ProjectiveVarietiesCondition (fun _ : ι => n)) :
    slots K n e (monomial d 1) ∈ submoduleDep p _ K ω' (asIdealEqP p ω d) := by
  induction d using Finsupp.induction_linear with
  | zero =>
    rw [← C_apply, map_one, map_one]
    exact bound_one (map_zero _).ge
  | add a b ha hb =>
    have prod : monomial (a+b) (1:K) = monomial a 1 * monomial b 1 := by
      rw [monomial_mul_monomial, one_mul]
    rw [prod, map_mul, asIdealEqP, map_add]
    exact bound_mul ha hb
  | single v j =>
    rw [← X_pow_eq_monomial, map_pow, slots, aeval_X]
    cases hv : e v.1.1 with
    | some l =>
      erw [Option.elim_some, X_pow_eq_monomial, submoduleDep, monomial_mem_restrictSupport]
      left
      change asIdealEqP p ω' _ ≤ asIdealEqP p ω _
      erw [asIdealEqP, asIdealEqP, Finsupp.weight_single, Finsupp.weight_single]
      change j • (ω' l * natDegreeBound p v) ≤ j • (ω v.1.1 * natDegreeBound p v)
      rw [he _ _ hv]
    | none =>
      have h : 0 ≤ asIdealEqP p ω (Finsupp.single v j) := by
        rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hω _) (by unfold natDegreeBound; positivity))
      simp only [Option.elim_none]
      split
      · rw [one_pow]
        exact bound_one h
      · cases j with
        | zero => rw [pow_zero]; exact bound_one h
        | succ => rw [zero_pow (Nat.succ_ne_zero _)]; exact Submodule.zero_mem _

/-- Both the unit-weight and the height-weight cutoffs survive specialization. -/
theorem map_weight (e : ι → Option ι') {ω : ι → ℝ} {ω' : ι' → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (he : ∀ i j, e i = some j → ω' j = ω i) (x : ℝ) :
    (submoduleDep p _ K ω x).map (slots K n e).toLinearMap ≤ submoduleDep p _ K ω' x := by
  rw [Submodule.map_le_iff_le_comap, submoduleDep, restrictSupport_eq_span, Submodule.span_le]
  rintro _ ⟨d,hd,rfl⟩
  have hd' : asIdealEqP p ω d ≤ x := hd
  have lower := bound_monomial (K := K) (p := p) e hω he d
  change slots K n e (monomial d 1) ∈ submoduleDep p _ K ω' x
  intro a ha
  exact le_trans (show asIdealEqP p ω' a ≤ asIdealEqP p ω d from lower ha) hd'

variable [Fact p.Prime]

private theorem map_identity (hn : 0 < n) (e : ι → Option ι') (i : ι) :
    WittVector.map (slots K n e).toRingHom (aevalIdentity p (fun _ : ι => n) K i) =
      (e i).elim 1 (aevalIdentity p (fun _ : ι' => n) K) := by
  apply WittVector.ext
  intro j
  rw [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [aevalIdentity, WittVector.coeff_mk]
  by_cases hj : j < n
  · erw [dite_eq_left hj, slots, aeval_X]
    cases e i with
    | some l => simp [aevalIdentity, hj]
    | none =>
      cases j with
      | zero => simp
      | succ j => simp
  · rw [dite_eq_right hj, map_zero]
    cases e i with
    | some l => simp [aevalIdentity, hj]
    | none =>
      rw [Option.elim_none, WittVector.one_coeff_eq_of_pos]
      exact hn.trans_le (le_of_not_gt hj)

/-- Integer relations first evaluated in Witt vectors give the same result
as specializing the ordinary polynomial before Witt evaluation. -/
theorem map_relation (hn : 0 < n) (e : ι → Option ι') (P : MvPolynomial ι ℤ) :
    WittVector.map (slots K n e).toRingHom
      (aeval (aevalIdentity p (fun _ : ι => n) K) P) =
      aeval (aevalIdentity p (fun _ : ι' => n) K) (ordinary e P) := by
  let L : MvPolynomial ι ℤ →+* WittVector p (Slots K ι' n) :=
    (WittVector.map (slots K n e).toRingHom).comp
      (aeval (aevalIdentity p (fun _ : ι => n) K)).toRingHom
  let R : MvPolynomial ι ℤ →+* WittVector p (Slots K ι' n) :=
    (aeval (aevalIdentity p (fun _ : ι' => n) K)).toRingHom.comp (ordinary e).toRingHom
  have eq : L = R := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro i
    simp only [L, R, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      ordinary, aeval_X]
    erw [map_identity hn e]
    cases e i <;> simp
  exact DFunLike.congr_fun eq P

omit [Fact p.Prime] in
/-- The column substitution X ↦ X₀^(p^(n-1)) commutes with deletion. -/
theorem map_column (hn : 0 < n) (e : ι → Option ι') (P : MvPolynomial ι ℤ) :
    slots K n e (grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) P)) =
      grpOver p (fun _ : ι' => n) K (MvPolynomial.map (Int.castRingHom K) (ordinary e P)) := by
  let L : MvPolynomial ι ℤ →+* Slots K ι' n :=
    (slots K n e).toRingHom.comp
      ((grpOver p (fun _ : ι => n) K).toRingHom.comp (MvPolynomial.map (Int.castRingHom K)))
  let R : MvPolynomial ι ℤ →+* Slots K ι' n :=
    (grpOver p (fun _ : ι' => n) K).toRingHom.comp
      ((MvPolynomial.map (Int.castRingHom K)).comp (ordinary e).toRingHom)
  have eq : L = R := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro i
    simp only [L, R, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      ordinary, aeval_X, MvPolynomial.map_X, grpOver, map_pow, aevalIdentity, WittVector.coeff_mk,
      dite_eq_left hn]
    erw [slots, aeval_X]
    cases e i <;> simp
  exact DFunLike.congr_fun eq P

private theorem formal_image (hn : 0 < n) (e : ι → Option ι') (P : κ → MvPolynomial ι ℤ) :
    (submoduleInProof_15 p K n k
      (fun i => aeval (aevalIdentity p (fun _ : ι => n) K) (P i))).map
      (slots K n e).toLinearMap ≤
    submoduleInProof_15 p K n k
      (fun i => aeval (aevalIdentity p (fun _ : ι' => n) K) (ordinary e (P i))) := by
  have eq : (slots K n e).comp
      (ev K (fun _ : κ => n) (fun i => aeval (aevalIdentity p (fun _ : ι => n) K) (P i))) =
      ev K (fun _ : κ => n) (fun i => aeval (aevalIdentity p (fun _ : ι' => n) K)
        (ordinary e (P i))) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, ev, ev, aeval_X, aeval_X, ← map_relation hn e, WittVector.map_coeff]
    rfl
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨z,hz,(DFunLike.congr_fun eq z).symm⟩

/-- The exact null submodule from Project 11, with ordinary relation and
column polynomials left as explicit inputs. -/
def system (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (P : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (j : ℕ) : Submodule K (Slots K ι n) :=
  Arithmetic.null p K n k (fun i => aeval (aevalIdentity p (fun _ : ι => n) K) (P i)) τ γ
    (fun m f => grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) (u m f)) ^ g m f) j

/-- Height, specialization of the transfer spaces. The argument works
at every stage of the recursion, in particular at both arithmetic rows.
Each retained column is read from the corresponding original column. -/
theorem specialize_null_all (hn : 0 < n) (e : ι → Option ι') (keep : φ' → φ)
    (P : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    {τ : ι → ℝ} {τ' : ι' → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (he : ∀ i j, e i = some j → τ' j = τ i) (γ : ℕ → ℝ) (j : ℕ) :
    (system p K n k P u g τ γ j).map (slots K n e).toLinearMap ≤
      system p K n k (fun i => ordinary e (P i)) (fun m f => ordinary e (u m (keep f)))
        (fun m f => g m (keep f)) τ' γ j := by
  have h1 := map_weight (K := K) (n := n) (p := p) (ω := 1) (ω' := 1)
    e (fun _ => zero_le_one) (fun _ _ _ => rfl) (k : ℝ)
  unfold system
  induction j with
  | zero => rw [Arithmetic.null, Arithmetic.null, Submodule.map_bot]
  | succ j ih =>
    rw [Arithmetic.null, Arithmetic.null, Submodule.map_sup]
    refine sup_le_sup ih ((Submodule.map_inf_le _).trans (inf_le_inf ?_ ?_))
    · exact (Submodule.map_inf_le _).trans
        (inf_le_inf h1 (map_weight e hτ he (γ j)))
    · apply le_iInf
      intro f
      refine (Submodule.map_mono (iInf_le _ (keep f))).trans ?_
      rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup]
      refine mul_le_mul' (sup_le_sup (sup_le_sup ?_ (formal_image hn e P)) ih) h1
      rw [Submodule.map_span, Set.image_singleton]
      simp only [AlgHom.toLinearMap_apply, map_pow, map_column hn e]
      exact le_rfl

#print axioms map_weight
#print axioms map_relation
#print axioms map_column
#print axioms specialize_null_all

end WittABC.Project11.Specialization
