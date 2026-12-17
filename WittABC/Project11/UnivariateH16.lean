import WittABC.H16.FormsFiniteDistribution

/-!
# Exact univariate bracket in Height's H16 count

A profile fixes the exponents of all positive slots. The missing exponent
of the first base slot is the remaining ordinary weight. Every second-vector
exponent is zero. The resulting monomials give all coefficient coordinates
at each energy cutoff.
-/

noncomputable section
namespace WittABC.Project11
open WittABC.H16 OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count
open MvPolynomial Module Finset Real
open scoped Classical
set_option maxHeartbeats 1200000

namespace UniH16
variable {p s k : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

def mass (p : ℕ) (u : Profile s k) := ∑ i, (u i).val*p^i.val

def decode (p : ℕ) (u : Profile s k) : Fin 2 × Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i =>
    if i.1 = 0 then (u i.2).val + (if i.2 = 0 then k - mass p u else 0) else 0

omit [Fact p.Prime] in
theorem mass_cast (u : Profile s k) : (mass p u : ℝ) = heightWeight p u := by
  simp [mass, heightWeight]

omit [Fact p.Prime] in
theorem base_zero (u : Profile s k) : (u 0).val = 0 := by
  have h := (u 0).isLt
  have h : (u 0).val < 1 := h.trans_le (by simp)
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)

omit [Fact p.Prime] in
theorem unique_profile : Function.Injective (decode (s := s) (k := k) p) := by
  intro u v huv
  funext i
  apply Fin.ext
  by_cases h : i = 0
  · subst i; rw [base_zero, base_zero]
  · have ht := DFunLike.congr_fun huv (0,i)
    simpa [decode, h] using ht

omit [Fact p.Prime] in
theorem decode_weight (u : Profile s k) (hu : heightWeight p u ≤ k) :
    slotWeight p (decode p u) = k ∧ Finsupp.weight (xWt p) (decode p u) = (k:ℝ) := by
  have h : mass p u ≤ k := Nat.cast_le (α := ℝ) |>.mp (by rw [mass_cast]; exact hu)
  have hw : slotWeight p (decode p u) = k := by
    rw [slotWeight, Finsupp.weight_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two]
    simpa [decode, nsmul_eq_mul, add_mul, sum_add_distrib, mass] using
      Nat.add_sub_of_le h
  refine ⟨hw, ?_⟩
  refine Eq.trans ?_ (congrArg Nat.cast hw)
  rw [slotWeight_cast, first_weight, Finsupp.weight_eq_sum,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [decode, wt, nsmul_eq_mul]

omit [Fact p.Prime] in
theorem decode_energy (u : Profile s k) :
    indexEnergy p (decode p u) = profileEnergy p u := by
  rw [indexEnergy,Finsupp.weight_eq_sum,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp [decode, cost, profileEnergy, add_mul, sum_add_distrib]

omit [Fact p.Prime] in
theorem energy_le {u : Profile s k} (hu : heightWeight p u ≤ k) :
    profileEnergy p u ≤ s*k := by
  have h : mass p u ≤ k := Nat.cast_le (α := ℝ) |>.mp (by rw [mass_cast]; exact hu)
  apply le_trans _ (Nat.mul_le_mul_left s h)
  rw [mass, mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm (u i).val]
  exact Nat.mul_le_mul_right _ i.isLt.le

theorem cover (a : Fin 2 × Fin s →₀ ℕ) (hw : slotWeight p a = k)
    (hx : (k:ℝ) ≤ Finsupp.weight (xWt p) a) :
    ∃ u : Profile s k, heightWeight p u ≤ k ∧ decode p u = a := by
  have ht : Finsupp.weight (wt p) a = (k : ℝ) := by rw [← slotWeight_cast, hw]
  rw [first_weight] at hx
  rw [Finsupp.weight_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two] at ht
  simp only [wt,nsmul_eq_mul] at ht
  have hnon : ∀ i ∈ univ, 0 ≤ (a (1,i):ℝ) * (p:ℝ)^i.val :=
    fun i _ => by positivity
  have hy : ∑ i : Fin s, (a (1,i):ℝ) * (p:ℝ)^i.val = 0 :=
    le_antisymm (by linarith only [hx,ht]) (sum_nonneg hnon)
  have hz (i : Fin s) : a (1,i) = 0 := by
    have hp := (Fact.out (p := p.Prime)).pos
    have h := (sum_eq_zero_iff_of_nonneg hnon).mp hy i (mem_univ i)
    exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))
  let b := fun i : Fin s => if i = 0 then 0 else a (0,i)
  have hb : (∑ i, (b i:ℝ)*(p:ℝ)^i.val) + (a (0,0):ℝ) = k := by
    rw [hy, add_zero] at ht
    rw [← add_sum_erase _ _ (mem_univ (0:Fin s))]
    rw [← add_sum_erase _ _ (mem_univ (0:Fin s))] at ht
    have hsum : ∑ i ∈ univ.erase (0:Fin s), (b i:ℝ)*(p:ℝ)^i.val =
        ∑ i ∈ univ.erase (0:Fin s), (a (0,i):ℝ)*(p:ℝ)^i.val :=
      sum_congr rfl fun i hi => by simp [b,(mem_erase.mp hi).1]
    rw [hsum]
    simpa [b, add_comm] using ht
  have hk : (k:ℝ) ≤ (s:ℝ)^2*k := by
    have hs := NeZero.pos s
    exact_mod_cast Nat.le_mul_of_pos_left k (pow_pos hs 2)
  obtain ⟨u,hu⟩ := profile_covers p hk b (by simp [b]) (by linarith only [hb, Nat.cast_nonneg (α := ℝ) (a (0,0))])
  have hb' : heightWeight p u + (a (0,0):ℝ) = k := by
    simpa only [heightWeight,hu] using hb
  refine ⟨u,by linarith only [hb', Nat.cast_nonneg (α := ℝ) (a (0,0))], ?_⟩
  rw [← mass_cast] at hb'
  have hbase : k - mass p u = a (0,0) :=
    Nat.sub_eq_of_eq_add (by rw [add_comm]; exact_mod_cast hb'.symm)
  ext ⟨i,j⟩
  fin_cases i
  · by_cases h : j = 0 <;> simp [decode, hu,b,h,hbase]
  · simp [decode, hz]

private theorem dimension (p s k : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K]
    (l : ℕ) :
    cumulative (filtration p s k K) (univariate p s k K) l =
      ∑ u : Profile s k, if heightWeight p u ≤ k ∧ profileEnergy p u < l then (1:ℝ) else 0 := by
  cases l with
  | zero =>
    simp [cumulative,filtration]
    erw [inf_bot_eq]
    exact finrank_bot K (forms p s k K)
  | succ l =>
    let M := {u : Profile s k // heightWeight p u ≤ k ∧ profileEnergy p u < l+1}
    let _ : Fintype M := inferInstanceAs
      (Fintype {u : Profile s k // heightWeight p u ≤ k ∧ profileEnergy p u < l+1})
    let A := univariate p s k K ⊓ energySpace p s k K l
    let ψ : A →ₗ[K] (M → K) := LinearMap.pi fun u =>
      (lcoeff K (decode p u.val)).comp ((forms p s k K).subtype.comp A.subtype)
    have hinj : Function.Injective ψ := by
      apply (injective_iff_map_eq_zero _).mpr
      intro f hf
      apply Subtype.ext
      apply Subtype.ext
      ext a
      change f.val.val.coeff a = (0 : WP (Fin 2) s K).coeff a
      by_cases h : a ∈ f.val.val.support
      · have hw : slotWeight p a = k := f.val.property (mem_support_iff.mp h)
        have hx := (univariate_iff f.val).mp f.property.1 a h
        obtain ⟨u,hu,rfl⟩ := cover a hw hx
        have he : Deg (energy p) l f.val.val := f.property.2
        have hl : profileEnergy p u < l+1 := Nat.lt_succ_of_le
          (Nat.cast_le (α := ℝ) |>.mp (by rw [← decode_energy,indexEnergy_cast]; exact he _ h))
        have hh := congrFun hf (⟨u,hu,hl⟩ : M)
        simpa using (show f.val.val.coeff (decode p u) = 0 from hh)
      · simp [notMem_support_iff.mp h]
    have hsurj : Function.Surjective ψ := by
      intro z
      have hm (u : M) : monomial (decode p u.val) (z u) ∈ forms p s k K := by
        exact isWeightedHomogeneous_monomial _ _ _ (decode_weight u.val u.property.1).1
      let x := fun u : M => (⟨_, hm u⟩ : forms p s k K)
      have hx (u : M) : x u ∈ A := by
        refine ⟨(univariate_iff _).mpr (Low.monomial (decode_weight u.val u.property.1).2.ge), ?_⟩
        change Deg (energy p) l (monomial (decode p u.val) (z u))
        apply Deg.monomial
        rw [← indexEnergy_cast, decode_energy]
        exact Nat.cast_le.mpr (Nat.le_of_lt_succ u.property.2)
      let y := fun u : M => (⟨_, hx u⟩ : A)
      refine ⟨∑ u, y u, ?_⟩
      rw [map_sum]
      funext u
      rw [Finset.sum_apply, sum_eq_single u]
      · change (monomial (decode p u.val) (z u)).coeff (decode p u.val) = z u
        simp
      · intro v _ hv
        change (monomial (decode p v.val) (z v)).coeff (decode p u.val) = 0
        have hne : decode p v.val ≠ decode p u.val := fun h => hv (Subtype.ext (unique_profile h))
        simp [coeff_monomial, hne]
      · simp
    have hr := (LinearEquiv.ofBijective ψ ⟨hinj,hsurj⟩).finrank_eq
    rw [Module.finrank_pi] at hr
    have hc : Fintype.card M =
        (univ.filter (fun u : Profile s k => heightWeight p u ≤ k ∧ profileEnergy p u < l+1)).card :=
      Fintype.card_subtype _
    rw [hc] at hr
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact congrArg Nat.cast hr

end UniH16

/-- The exact univariate term in the signed intersection count. -/
theorem univariate_h16 (p s N k : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K] :
    rawBlock p s N K none k / partition p s (bed s N) = distribution p s k (bed s N) k := by
  unfold distribution rawBlock levelBlock
  congr 1
  have hd := funext (UniH16.dimension p s k K)
  rw [hd, bracket_sum]
  apply sum_congr rfl
  intro u _
  by_cases h : heightWeight p u ≤ k
  · simp only [h, true_and, ite_true]
    rw [bracket_jump _ _ (Nat.lt_succ_of_le (UniH16.energy_le h)), mul_one]
  · simp [h, bracket]

#print axioms UniH16.mass_cast
#print axioms UniH16.base_zero
#print axioms UniH16.unique_profile
#print axioms UniH16.decode_weight
#print axioms UniH16.decode_energy
#print axioms UniH16.energy_le
#print axioms UniH16.cover
#print axioms univariate_h16

end WittABC.Project11
