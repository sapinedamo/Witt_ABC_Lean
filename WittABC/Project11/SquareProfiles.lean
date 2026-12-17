import WittABC.Project11.SquareFactors
import WittABC.Project11.SquareComparison

/-! Height, prop:alt-square. Distinct reflected pivots for all profiles. -/
noncomputable section
namespace WittABC.Project11.SquareH16
open OAI.NumberTheory.ABC.Witt MvPolynomial Finset ReflectionH16 WittABC.H16 Signed
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {p s k : ℕ} [NeZero s] {K : Type} [Field K]

def outputIndex (p : ℕ) (u : Profile s k) := ∑ j : Fin s, peak p j.val (u j).val

private theorem peak_double {i : ℕ} (h : i ∈ indices) (p j a : ℕ) :
    peak p j a (2*i) = if i=j then a / q p i else 0 := by
  have hd : 2*i ∈ doubles := double_iff.mpr ⟨i,h,rfl⟩
  have hn := disjoint_left.mp pairs.2.2.1
  by_cases hj : j = i
  · subst j
    have hi := (pairs.2.2.2 i h).1
    simp [peak,h, show i ≠ 2*i by omega]
  by_cases hj' : j ∈ indices
  · have hne : j ≠ 2*i := fun he => hn hj' (he.symm ▸ hd)
    simp [peak, hj', hne, Ne.symm hj]
  by_cases hh : j ∈ doubles
  · obtain ⟨l,hl,rfl⟩ := double_iff.mp hh
    have hne : l ≠ 2*i := fun he => hn hl (he.symm ▸ hd)
    simp [peak,hj',hh,show 2*l/2=l by omega,hne,Ne.symm hj]
  have hne : j ≠ 2*i := fun he => hh (he.symm ▸ hd)
  simp [peak, hj',hh,hne,Ne.symm hj]

private theorem peak_single {i : ℕ} (h : i ∈ indices) (p j a : ℕ) :
    peak p j a i = (if i=j then a % q p i else 0) +
      (if 2*i=j then q p i*a else 0) := by
  have hd : 2*i ∈ doubles := double_iff.mpr ⟨i,h,rfl⟩
  have hn := disjoint_left.mp pairs.2.2.1
  have hi := (pairs.2.2.2 i h).1
  by_cases hj : j = i
  · subst j
    simp [peak,h,show 2*i ≠ i by omega]
  by_cases hj' : j ∈ indices
  · have hne : 2*i ≠ j := fun he => hn hj' (he ▸ hd)
    have hne' : 2*j ≠ i := fun he => hn h (double_iff.mpr ⟨j,hj',he⟩)
    simp [peak, hj', hne, hne', Ne.symm hj]
  by_cases hh : j ∈ doubles
  · obtain ⟨l,hl,rfl⟩ := double_iff.mp hh
    by_cases he : l=i
    · subst l; simp [peak,hj',hh,show 2*i/2=i by omega,Ne.symm hj]
    simp [peak,hj',hh,show 2*l/2=l by omega,Ne.symm he,Ne.symm hj]
  have hne : 2*i ≠ j := fun he => hh (he ▸ hd)
  simp [peak, hj',hh,hne,Ne.symm hj]

omit [NeZero s] in
private theorem lookup (v : Fin s → ℕ) (i : Fin s) :
    (∑ j : Fin s, if i.val = j.val then v j else 0) = v i := by
  rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left rfl]
  exact fun j _ hj => ite_eq_right fun h => hj (Fin.ext h.symm)

private theorem out_pair (u : Profile s k) (i j : Fin s) (hi : i.val ∈ indices)
    (hj : 2*i.val = j.val) (p : ℕ) :
    outputIndex p u j.val = (u i).val / q p i.val ∧
    outputIndex p u i.val = (u i).val % q p i.val + q p i.val*(u j).val := by
  simp only [outputIndex, Finsupp.finsetSum_apply, ← hj, peak_double hi, peak_single hi,
    sum_add_distrib]
  rw [lookup (fun a => (u a).val / q p i.val) i,
    lookup (fun a => (u a).val % q p i.val) i, hj,
    lookup (fun a => q p i.val * (u a).val) j]
  exact ⟨rfl,rfl⟩

private theorem out_free (u : Profile s k) (i : Fin s)
    (hi : i.val ∉ indices) (hd : i.val ∉ doubles) (p : ℕ) :
    outputIndex p u i.val = (u i).val := by
  rw [outputIndex,Finsupp.finsetSum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · simp [peak,hi,hd]
  intro j _ hj
  have hn := Fin.val_injective.ne hj
  by_cases h : j.val ∈ indices
  · have hne : 2*j.val ≠ i.val := fun he => hd (double_iff.mpr ⟨_,h,he⟩)
    simp [peak,h,hn,hne]
  by_cases h' : j.val ∈ doubles
  · obtain ⟨l,hl,he⟩ := double_iff.mp h'
    have hne : j.val/2 ≠ i.val := by
      intro hv
      exact hi ((show l=i.val by omega) ▸ hl)
    simp [peak,h,h',hne]
  simp [peak,h,h',hn]

theorem output_injective (hp : 0 < p) (hs : 46 < s) :
    Function.Injective (outputIndex (s := s) (k := k) p) := by
  intro u v he
  have pair (i j : Fin s) (hi : i.val ∈ indices) (hj : 2*i.val = j.val) :
      (u i).val = (v i).val ∧ (u j).val = (v j).val := by
    obtain ⟨a,b⟩ := out_pair u i j hi hj p
    obtain ⟨c,d⟩ := out_pair v i j hi hj p
    rw [he,c] at a
    rw [he,d] at b
    have hq : 0 < q p i.val := by unfold q; positivity
    have h1 := congrArg (fun n => n % q p i.val) b
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.mod_mod] at h1
    have h2 := congrArg (fun n => n / q p i.val) b
    rw [Nat.add_mul_div_left _ _ hq, Nat.add_mul_div_left _ _ hq,
      Nat.div_eq_of_lt (Nat.mod_lt _ hq), Nat.div_eq_of_lt (Nat.mod_lt _ hq), zero_add, zero_add] at h2
    refine ⟨?_,h2.symm⟩
    exact (Nat.mod_add_div _ (q p i.val)).symm.trans
      (by rw [← h1, ← a, Nat.mod_add_div])
  funext i
  apply Fin.ext
  by_cases hi : i.val ∈ indices
  · exact (pair i ⟨2*i.val,lt_of_le_of_lt (pairs.2.2.2 _ hi).2 hs⟩ hi rfl).1
  by_cases hd : i.val ∈ doubles
  · obtain ⟨j,hj,he⟩ := double_iff.mp hd
    exact (pair ⟨j,by omega⟩ i hj he).2
  rw [← out_free u i hi hd p, ← out_free v i hi hd p, he]

omit [NeZero s] in
private theorem select (I : Finset ℕ) (hI : ∀ i ∈ I, i < s) (v : ℕ → ℝ) :
    ∑ j : Fin s, (if j.val ∈ I then v j.val else 0) = ∑ i ∈ I, v i := by
  rw [← sum_filter]
  apply sum_bij (fun i _ => i.val)
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ _ _ _ h => Fin.ext h
  · exact fun i hi => ⟨⟨i,hI i hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  · exact fun _ _ => rfl

theorem sum_reflected (p : ℕ) (hs : 46 < s) (u : Profile s k) :
    (∑ j : Fin s, reflectedTerm p j.val (u j).val) = reflected p u := by
  have hd : ∀ i ∈ doubles, i < s := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := double_iff.mp hi
    exact lt_of_le_of_lt (pairs.2.2.2 _ hj).2 hs
  have hs' : ∀ i ∈ indices, i < s := by
    intro i hi
    have := (pairs.2.2.2 _ hi).2
    omega
  have h1 := select doubles hd (fun i => (entry u i:ℝ)*(p:ℝ)^i)
  have h2 := select indices hs' (fun i => ((entry u i / q p i : ℕ):ℝ)*(p:ℝ)^(2*i))
  have hj (j : Fin s) : entry u j.val = (u j).val := by simp [entry]
  simp only [hj] at h1 h2
  rw [doubles, sum_image (by intro i _ j _ h; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)] at h1
  simp only [reflectedTerm, sum_sub_distrib, sum_add_distrib]
  rw [doubles, h1, h2, reflected, heightWeight, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold q
  ring

#print axioms sum_reflected

#print axioms output_injective
end WittABC.Project11.SquareH16
