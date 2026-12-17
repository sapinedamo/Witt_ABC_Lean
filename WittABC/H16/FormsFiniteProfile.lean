import WittABC.H16.FormsFiniteRows

/-! Transport A.1, conversion of coefficient ranks into a geometric tail.
A row is determined by its power and positive X-slot exponents. -/
noncomputable section
namespace WittABC.H16
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial
open Module Finset Real
open scoped Classical
set_option maxHeartbeats 1200000

variable {p s N k : ℕ} [Fact p.Prime] [NeZero s] {j : Fin 3}

abbrev Profile (s k : ℕ) [NeZero s] := ∀ i : Fin s, Fin (if i = 0 then 1 else s^2*k+1)

def profile (r : Bad p s N k j) : Profile s k := fun i =>
  ⟨if i = 0 then 0 else r.2.val.val (0,i), by
    by_cases h : i = 0
    · simp [h]
    rw [ite_eq_right h, ite_eq_right h]
    exact Nat.lt_succ_of_le ((entry_bound r.2.val _).trans
      (Nat.mul_le_mul_right k (mem_Ico.mp r.1.property).2.le))⟩

def heightWeight (p : ℕ) (u : Profile s k) : ℝ :=
  ∑ i : Fin s, ((u i).val : ℝ)*(p:ℝ)^i.val

def profileEnergy (p : ℕ) (u : Profile s k) : ℕ :=
  ∑ i : Fin s, (u i).val*(i.val * p^i.val)

omit [Fact p.Prime] [NeZero s] in
theorem first_weight (m : Fin 2 × Fin s →₀ ℕ) :
    Finsupp.weight (xWt p) m = ∑ i : Fin s, (m (0,i) : ℝ)*(p:ℝ)^i.val := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [xWt,wt,nsmul_eq_mul]

omit [Fact p.Prime] in
theorem first_base (m : Fin 2 × Fin s →₀ ℕ) :
    Finsupp.weight xBase m = (m (0,0) : ℝ) := by
  rw [Finsupp.weight_eq_sum]
  simp [xBase,nsmul_eq_mul]

theorem no_second (r : Bad p s N k j) (i : Fin s) : r.2.val.val (1,i) = 0 := by
  let m := r.2.val.val
  have h : Finsupp.weight (wt p) m = Finsupp.weight (xWt p) m := by
    rw [← slotWeight_cast]
    exact (congrArg Nat.cast r.2.val.property).trans r.2.property.1.symm
  rw [first_weight, Finsupp.weight_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two] at h
  simp only [wt,nsmul_eq_mul] at h
  have hy : ∑ i : Fin s, (m (1,i):ℝ) * (p:ℝ)^i.val = 0 := by linarith only [h]
  have hnon : ∀ a ∈ univ, 0 ≤ (m (1,a):ℝ) * (p:ℝ)^a.val := fun a _ => by positivity
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hy i (mem_univ i)
  have hp := (Fact.out (p := p.Prime)).pos
  exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity))

theorem profile_energy (r : Bad p s N k j) :
    profileEnergy p (profile r) = indexEnergy p r.2.val.val := by
  rw [indexEnergy,Finsupp.weight_eq_sum,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [no_second, zero_smul, sum_const_zero, add_zero, nsmul_eq_mul, cost, profileEnergy]
  apply sum_congr rfl
  intro i _
  by_cases h : i = 0 <;> simp [profile,h]

theorem reconstruct (r : Bad p s N k j) :
    heightWeight p (profile r) + (r.2.val.val (0,0):ℝ) = ((r.1.val*k:ℕ):ℝ) := by
  refine Eq.trans ?_ r.2.property.1
  rw [first_weight,heightWeight,
    ← add_sum_erase _ _ (mem_univ (0:Fin s)),
    ← add_sum_erase _ (fun i : Fin s => (r.2.val.val (0,i):ℝ)*(p:ℝ)^i.val) (mem_univ (0:Fin s))]
  have h : (∑ i ∈ univ.erase (0:Fin s), ((profile r i).val:ℝ)*(p:ℝ)^i.val) =
      ∑ i ∈ univ.erase (0:Fin s), (r.2.val.val (0,i):ℝ)*(p:ℝ)^i.val := by
    apply sum_congr rfl
    intro i hi
    simp [profile,(mem_erase.mp hi).1]
  rw [h]
  simp [profile, add_comm]

theorem profile_injective : Function.Injective
    (fun r : Bad p s N k j => (r.1,profile r)) := by
  rintro ⟨n,x⟩ ⟨n',y⟩ h
  obtain ⟨rfl,hp⟩ := Prod.mk.inj h
  have h₁ := reconstruct (p := p) (N := N) (j := j) (k := k) ⟨n,x⟩
  have h₂ := reconstruct (p := p) (N := N) (j := j) (k := k) ⟨n,y⟩
  rw [hp] at h₁
  suffices x = y by rw [this]
  apply Subtype.ext
  apply Subtype.ext
  ext ⟨a,i⟩
  fin_cases a
  · by_cases hi : i = 0
    · subst i
      exact Nat.cast_injective (R := ℝ) (add_left_cancel (h₁.trans h₂.symm))
    · have he := congrArg Fin.val (congrFun hp i)
      simpa [profile,hi] using he
  · exact (no_second (p := p) (N := N) (j := j) (k := k) ⟨n,x⟩ i).trans
      (no_second (p := p) (N := N) (j := j) (k := k) ⟨n,y⟩ i).symm

/-- The finite upper cost enlarged by dropping the base nonnegativity
restriction. The exponent box includes every possible output profile. -/
def tailSum (p s N k : ℕ) [NeZero s] (j : Fin 3) : ℝ :=
  ∑ n : ↥(Ico 2 (s^2)), ∑ u : Profile s k,
    if ((n.val*k:ℕ):ℝ) - test s N 0 j n.val < heightWeight p u then
      exp (-1/bed s N)^(profileEnergy p u) else 0

theorem row_tail {j : Fin 3} (hs : 10^5 ≤ s)
    (hk : dir s N 0 j ≤ k) (hk' : k ≤ N) (hb : 0 < bed s N)
    (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    rawBlock p s N K none k - rawBlock p s N K (some j) k ≤ tailSum p s N k j := by
  let _ := badFinite p s N k j
  apply le_trans (weighted_bad hs hk hk' hb K)
  let B := ↥(Ico 2 (s^2)) × Profile s k
  let u (x : B) := if ((x.1.val*k:ℕ):ℝ) - test s N 0 j x.1.val < heightWeight p x.2 then
      exp (-1/bed s N)^(profileEnergy p x.2) else 0
  let a (r : Bad p s N k j) : B := (r.1,profile r)
  have h (r : Bad p s N k j) : exp (-1/bed s N)^(indexEnergy p r.2.val.val) = u (a r) := by
    have ht := r.2.property.2
    rw [first_base] at ht
    have h' : ((r.1.val*k:ℕ):ℝ) - test s N 0 j r.1.val < heightWeight p (profile r) := by
      linarith only [ht,reconstruct r]
    unfold u a
    simp only [h',ite_true,profile_energy]
  have he : tailSum p s N k j = ∑ x : B, u x := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [he]
  simp_rw [h]
  have hi : Function.Injective a := profile_injective
  rw [← sum_image hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by
    unfold u
    split <;> positivity)

#print axioms first_weight
#print axioms first_base
#print axioms no_second
#print axioms profile_energy
#print axioms reconstruct
#print axioms profile_injective
#print axioms row_tail
end WittABC.H16
