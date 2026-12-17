import WittABC.H16.FormsCount

/-! A.1 ambient energy count for H16. No equation ranks enter here.
A degree-N monomial is encoded by all exponents except the final base
exponent, which its total weight determines. -/
noncomputable section
namespace WittABC.H16
open OAI.NumberTheory.ABC.Witt MvPolynomial Module Finset Real
open scoped Classical
set_option maxHeartbeats 1000000

variable {p s N : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

abbrev Terms (p s N : ℕ) := {m : Fin 2 × Fin s →₀ ℕ // slotWeight p m = N}

def cost (p : ℕ) (i : Fin 2 × Fin s) := i.2.val * p^i.2.val

def indexEnergy (p : ℕ) (m : Fin 2 × Fin s →₀ ℕ) := Finsupp.weight (cost p) m

omit [NeZero s] [Fact p.Prime] in
theorem indexEnergy_cast (m : Fin 2 × Fin s →₀ ℕ) :
    (indexEnergy p m : ℝ) = Finsupp.weight (energy p) m := by
  simp [indexEnergy, Finsupp.weight_apply, Finsupp.sum, cost, energy, wt, nsmul_eq_mul]

abbrev termsFinite (p s N : ℕ) [Fact p.Prime] : Fintype (Terms p s N) :=
  (Finsupp.finite_of_nat_weight_eq (fun i : Fin 2 × Fin s => p ^ i.2.val)
    (fun _ => pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero) N).fintype

omit [NeZero s] [Fact p.Prime] in
theorem dim_le [Fintype (Terms p s N)] (K : Type) [Field K] (l : ℕ) :
    (finrank K (filtration p s N K l) : ℝ) ≤
      ∑ m : Terms p s N, if indexEnergy p m.val < l then (1:ℝ) else 0 := by
  cases l with
  | zero =>
    simp [filtration]
    exact finrank_bot K (forms p s N K)
  | succ l =>
    let M := {m : Terms p s N // indexEnergy p m.val < l+1}
    let _ : Fintype M := inferInstanceAs (Fintype {m : Terms p s N // indexEnergy p m.val < l+1})
    let φ : energySpace p s N K l →ₗ[K] (M → K) :=
      LinearMap.pi fun m => (lcoeff K m.val.val).comp
        ((forms p s N K).subtype.comp (energySpace p s N K l).subtype)
    have hi : Function.Injective φ := by
      apply (injective_iff_map_eq_zero _).mpr
      intro f hf
      apply Subtype.ext
      apply Subtype.ext
      ext m
      by_cases h : m ∈ f.val.val.support
      · have hw : slotWeight p m = N := f.val.property (mem_support_iff.mp h)
        have he : Deg (energy p) l f.val.val := f.property
        have hl : indexEnergy p m < l + 1 := Nat.lt_succ_of_le
          (Nat.cast_le (α := ℝ) |>.mp (by rw [indexEnergy_cast]; exact he m h))
        have hx := congrFun hf (⟨⟨m,hw⟩,hl⟩ : M)
        change f.val.val.coeff m = (0 : WP (Fin 2) s K).coeff m
        simpa using (show f.val.val.coeff m = 0 from hx)
      · simp [notMem_support_iff.mp h]
    have hr := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi] at hr
    have hc : Fintype.card M =
        (univ.filter (fun m : Terms p s N => indexEnergy p m.val < l+1)).card :=
      Fintype.card_subtype _
    rw [hc] at hr
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr hr

theorem bracket_step (q : ℝ) (hq : 0 ≤ q) (m k : ℕ) :
    bracket q m (fun l => if k < l then 1 else 0) ≤ q^k := by
  have he (l : ℕ) : q^l * ((if k < l+1 then 1 else 0) - (if k < l then 1 else 0)) =
      if l = k then q^k else 0 := by
    by_cases hl : l = k
    · subst l; simp
    · have he : k < l + 1 ↔ k < l := by omega
      simp [he,hl]
  unfold bracket
  simp_rw [he]
  rw [sum_ite_eq']
  split
  · exact le_rfl
  · exact pow_nonneg hq _

omit [NeZero s] [Fact p.Prime] in
theorem ambient_le [Fintype (Terms p s N)] (K : Type) [Field K] {q : ℝ}
    (hq : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) :
    bracket q m (fun l => finrank K (filtration p s N K l)) ≤
      ∑ x : Terms p s N, q^(indexEnergy p x.val) := by
  let u (l : ℕ) := ∑ x : Terms p s N, if indexEnergy p x.val < l then (1:ℝ) else 0
  apply le_trans (bracket_mono (v := u) hq h1
    (by simp [filtration,u]; exact finrank_bot K (forms p s N K)) (dim_le K) m)
  unfold bracket u
  simp only [← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  exact sum_le_sum (fun x _ => bracket_step q hq m (indexEnergy p x.val))

def bound (N : ℕ) (i : Fin 2 × Fin s) : ℕ := if i = (1,0) then 1 else N+1

abbrev Box (s N : ℕ) [NeZero s] := ∀ i : Fin 2 × Fin s, Fin (bound N i)

omit [NeZero s] in
theorem entry_bound (m : Terms p s N) (i : Fin 2 × Fin s) : m.val i ≤ N := by
  have hp := (Fact.out (p := p.Prime)).pos
  have h := nsmul_le_weight (w := fun i : Fin 2 × Fin s => p^i.2.val)
    (fun _ => Nat.zero_le _) m.val i
  rw [smul_eq_mul] at h
  exact (Nat.le_mul_of_pos_right _ (pow_pos hp _)).trans (h.trans m.property.le)

def encode (m : Terms p s N) : Box s N := fun i =>
  ⟨if i = (1,0) then 0 else m.val i, by
    unfold bound
    split
    · exact Nat.zero_lt_one
    · exact Nat.lt_succ_of_le (entry_bound m i)⟩

theorem encode_injective : Function.Injective (encode (p := p) (s := s) (N := N)) := by
  intro x y h
  have he (i : Fin 2 × Fin s) (hi : i ≠ (1,0)) : x.val i = y.val i := by
    have hh := congrArg Fin.val (congrFun h i)
    simpa [encode,hi] using hh
  apply Subtype.ext
  ext i
  by_cases hi : i = (1,0)
  · subst i
    have hh : Finsupp.weight (fun i : Fin 2 × Fin s => p^i.2.val) x.val =
        Finsupp.weight (fun i : Fin 2 × Fin s => p^i.2.val) y.val :=
      x.property.trans y.property.symm
    rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,
      ← add_sum_erase _ _ (mem_univ ((1,0) : Fin 2 × Fin s)),
      ← add_sum_erase _ _ (mem_univ ((1,0) : Fin 2 × Fin s))] at hh
    have hsum : ∑ i ∈ univ.erase ((1,0) : Fin 2 × Fin s), x.val i • p^i.2.val =
        ∑ i ∈ univ.erase ((1,0) : Fin 2 × Fin s), y.val i • p^i.2.val := by
      apply sum_congr rfl
      intro j hj
      rw [he _ (mem_erase.mp hj).1]
    rw [hsum] at hh
    simpa using hh
  · exact he i hi

theorem encode_cost (m : Terms p s N) :
    (∑ i, (encode m i).val * cost p i) = indexEnergy p m.val := by
  rw [indexEnergy,Finsupp.weight_eq_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i = (1,0)
  · subst i
    simp [cost]
  · simp [encode,hi]

theorem box_sum [Fintype (Terms p s N)] {q : ℝ} (hq : 0 ≤ q) :
    (∑ x : Terms p s N, q^(indexEnergy p x.val)) ≤
      ∏ i : Fin 2 × Fin s, ∑ j : Fin (bound N i), (q^(cost p i))^j.val := by
  rw [Fintype.prod_sum]
  let u (x : Box s N) := ∏ i, (q^(cost p i))^(x i).val
  have he (x : Terms p s N) : q^(indexEnergy p x.val) = u (encode x) := by
    unfold u
    rw [← encode_cost x, ← prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro i _
    rw [← pow_mul, mul_comm]
  simp_rw [he]
  rw [← sum_image (encode_injective.injOn)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by unfold u; positivity)

#print axioms indexEnergy_cast
#print axioms dim_le
#print axioms bracket_step
#print axioms ambient_le
#print axioms entry_bound
#print axioms encode_injective
#print axioms encode_cost
#print axioms box_sum
end WittABC.H16
