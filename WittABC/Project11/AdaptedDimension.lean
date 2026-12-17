import WittABC.Project11.AdaptedSlices
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The bidegree count in Height. A row at a chosen pivot is a solution
on the other vector with the remaining energy. Interpolating the pivot
and multiplying by that row proves simultaneous surjectivity. -/
noncomputable section
namespace WittABC.Project11.Adapted
open WittABC.H16 WittABC.Project11.InitialH16
open OAI.NumberTheory.ABC.Witt MvPolynomial Module Finset
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {p s N l : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K] {z : Bool}

abbrev Rows (S : ℕ → Finset (Ex s)) (N : ℕ) := Σ k : Fin (N+1), ↥(S k.val)

abbrev Target (p s N l : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K]
    (z : Bool) (S : ℕ → Finset (Ex s)) (i : Rows S N) :=
  ↥(block p s N K (side z) (N-i.1.val) ⊓
    filtration p s (N-i.1.val) K (l-price p i.2.val) :
    Submodule K (forms p s (N-i.1.val) K))

abbrev Source (p s N l : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K] (z : Bool) :=
  ↥(space p s N K z ⊓ filtration p s N K l : Submodule K (forms p s N K))

def good (p s N : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K] (S : ℕ → Finset (Ex s)) :=
  ∀ k, Pivots (proj p s k K) (price p) (filtration p s k K) (block p s N K (some 0) k) (S k)

variable {S : ℕ → Finset (Ex s)}

theorem good.weight (h : good p s N K S) (i : Rows S N) : gram p i.2.val = i.1.val := by
  obtain ⟨f,_,hf⟩ := (h i.1.val).active _ i.2.property
  exact degree_of_coeff (a := i.2.val) (f := f) hf

theorem good.bound (h : good p s N K S) (k) (a) (ha : a ∈ S k) : price p a ≤ s*k := by
  obtain ⟨f,hf,hc⟩ := (h k).active _ ha
  have ht : f ∈ filtration p s k K (s*k+1) := by rw [filtration_full]; trivial
  exact Nat.le_of_lt_succ ((unary_level (block_iff.mp hf).1 _).mp ht a hc)

theorem row_exists (h : good p s N K S) [CharP K p] (i : Rows S N)
    (f : Source p s N l K z) :
    ∃ y : Target p s N l K z S i, y.val.val = slice i.2.val (swap s K f.val.val) := by
  have hs := energy_act (charts p s K 1) l f.property.2
  have he : (act (charts p s K 1) f.val).val = swap s K f.val.val := swap_eq _ _
  have hv := (space_iff.mp f.property.1).2
  rw [← he] at hv
  have hk : N - i.1.val + gram p i.2.val = N := by rw [h.weight i]; omega
  obtain ⟨g,hg,hu,hg'⟩ := slice_block hv hs hk
  exact ⟨⟨g,hu,hg'⟩,by rw [hg,he]⟩

theorem dimension_injective (h : good p s N K S)
    (φ : Source p s N l K z →ₗ[K] ∀ i, Target p s N l K z S i)
    (hc : ∀ f i a, (φ f i).val.val.coeff (embed a) = f.val.val.coeff (mix i.2.val a)) :
    Function.Injective φ := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply Subtype.ext
  apply Subtype.ext
  ext m
  change f.val.val.coeff m = 0
  obtain ⟨a,b,rfl⟩ := mix_all m
  by_contra hn
  have hw : slotWeight p (mix a b) = N := f.val.property hn
  rw [mix_weight] at hw
  obtain ⟨x,hx,hb,_⟩ := slice_block (space_iff.mp f.property.1).1 f.property.2 hw
  have hz : x = 0 := by
    apply (h _).detects _ hb
    intro u hu
    let i : Rows S N := ⟨⟨gram p a,by omega⟩,u,hu⟩
    have hc' := hc f i b
    rw [hf] at hc'
    change x.val.coeff (embed u) = 0
    rw [hx,slice_coeff]
    exact hc'.symm
  apply hn
  have hp := slice_coeff a b f.val.val
  rw [← hx,hz] at hp
  exact hp.symm

theorem dimension_surjective (h : good p s N K S)
    (φ : Source p s N l K z →ₗ[K] ∀ i, Target p s N l K z S i)
    (hc : ∀ f i a, (φ f i).val.val.coeff (embed a) = f.val.val.coeff (mix i.2.val a)) :
    Function.Surjective φ := by
  intro y
  have exists_one (i : Rows S N) : ∃ F : Source p s N l K z,
      (∀ b, F.val.val.coeff (mix i.2.val b) = (y i).val.val.coeff (embed b)) ∧
      ∀ j : Rows S N, i ≠ j → ∀ b, F.val.val.coeff (mix j.2.val b) = 0 := by
    obtain ⟨x,hx,he,hδ⟩ := (h i.1.val).interpolate
      (fun _ hm => unary_level (block_iff.mp hm).1) i.2.val
    have hw : i.1.val + (N-i.1.val) = N := by omega
    obtain ⟨F,hF,hF',hprod⟩ := assemble hw hx (y i).property.1 he (y i).property.2
    refine ⟨⟨F,hF,hF'⟩,?_,?_⟩
    · intro b
      have ht : x.val.coeff (embed i.2.val) = 1 :=
        (hδ _ i.2.property).trans (ite_eq_left rfl)
      exact (hprod _ b).trans (by rw [ht,one_mul])
    · intro j hij b
      have hz : x.val.coeff (embed j.2.val) = 0 := by
        by_contra hn
        have heq : j.1.val = i.1.val := (h.weight j).symm.trans (degree_of_coeff hn)
        apply hij
        rcases i with ⟨i,a⟩
        rcases j with ⟨j,c⟩
        change j.val = i.val at heq
        obtain rfl := Fin.ext heq
        have ha : a.val = c.val := by
          by_contra hne
          exact hn ((hδ _ c.property).trans (ite_eq_right hne))
        rw [show a = c from Subtype.ext ha]
      exact (hprod _ b).trans (by rw [hz,zero_mul])
  choose f hf h0 using exists_one
  refine ⟨∑ i, f i, ?_⟩
  rw [map_sum]
  funext j
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply unary_detect (Submodule.sub_mem _
    (block_iff.mp ((∑ i, φ (f i)) j).property.1).1
    (block_iff.mp (y j).property.1).1)
  intro a
  let t : Target p s N l K z S j →ₗ[K] K :=
    (proj p s (N-j.1.val) K a).comp (Submodule.subtype _)
  change ((proj p s (N-j.1.val) K a) (((∑ i, φ (f i)) j).val - (y j).val)) = 0
  rw [map_sub,sub_eq_zero]
  change t ((∑ i, φ (f i)) j) = t (y j)
  rw [Finset.sum_apply,map_sum,sum_eq_single j]
  · exact (hc _ _ _).trans (hf j a)
  · exact fun i _ hij => (hc _ _ _).trans (h0 i j hij a)
  · simp

variable [CharP K p]

theorem dimension (h : good p s N K S) :
    finrank K (Source p s N l K z) = ∑ i, finrank K (Target p s N l K z S i) := by
  choose g hg using (fun (i : Rows S N) (f : Source p s N l K z) => row_exists h i f)
  let φ : Source p s N l K z →ₗ[K] ∀ i, Target p s N l K z S i :=
    { toFun := fun f i => g i f
      map_add' := by
        intro f u
        funext i
        apply Subtype.ext
        apply Subtype.ext
        change (g i (f+u)).val.val = (g i f).val.val + (g i u).val.val
        rw [hg,hg,hg]
        simp only [Submodule.coe_add,map_add]
      map_smul' := by
        intro c f
        funext i
        apply Subtype.ext
        apply Subtype.ext
        change (g i (c • f)).val.val = c • (g i f).val.val
        rw [hg,hg]
        simp only [Submodule.coe_smul,map_smul] }
  have hc (f) (i) (a) : (φ f i).val.val.coeff (embed a) = f.val.val.coeff (mix i.2.val a) := by
    change (g i f).val.val.coeff (embed a) = _
    rw [hg]
    exact (slice_coeff _ _ _).trans (swap_coeff _ _ _)
  have hr := (LinearEquiv.ofBijective φ
    ⟨dimension_injective h φ hc, dimension_surjective h φ hc⟩).finrank_eq
  have hfree : ∀ i : Rows S N, Module.Free K (Target p s N l K z S i) :=
    fun i => Module.Free.of_divisionRing K (Target p s N l K z S i)
  exact hr.trans (Module.finrank_pi_fintype (R := K) (M := fun i : Rows S N => Target p s N l K z S i))

omit [CharP K p] in
theorem level_zero (p s N k : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K] (z : Bool) :
    levelBlock p s N K (side z) k 0 = 0 := by
  change ((finrank K (block p s N K (side z) k ⊓ filtration p s k K 0 :
    Submodule K (forms p s k K))) : ℝ) = 0
  rw [filtration,inf_bot_eq,finrank_bot,Nat.cast_zero]

omit [CharP K p] in
theorem level_top (p s N k : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K] (z : Bool)
    (l : ℕ) (hl : s*k+1 ≤ l) :
    levelBlock p s N K (side z) k l = levelBlock p s N K (side z) k (s*k+1) := by
  have he : filtration p s k K l = ⊤ := top_unique
    ((filtration_full p s k K).symm.le.trans (filtration_mono p s k K hl))
  unfold levelBlock cumulative
  rw [he,filtration_full]

theorem standard (p s N : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K] [CharP K p]
    (z : Bool) :
    cumulative (filtration p s N K) (space p s N K z) = jointLevels p s N K (side z) := by
  choose T h using fun k => basis_choice p s N k K
  have hT : good p s N K T := h
  funext l
  change (finrank K (Source p s N l K z) : ℝ) = _
  rw [dimension hT, Fintype.sum_sigma,Nat.cast_sum]
  unfold jointLevels
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [joint_pivots (price p) (T k.val) (u := levelBlock p s N K (some 0) k.val)
    (v := levelBlock p s N K (side z) (N-k.val))
    (fun i => congrArg Nat.cast ((h k.val).rank i)) (hT.bound k.val)
    (level_zero p s N _ K z) (level_top p s N _ K z),Nat.cast_sum]
  exact Finset.sum_attach _ (fun a =>
    levelBlock p s N K (side z) (N-k.val) (l - price p a))

/-- Height, signed count, the three filtration identities of the two fixed-coordinate
power kernels at the Project 11 charts. -/
theorem concrete (p s N : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K] [CharP K p]
    (i : Fin 3) : adapted (charts p s K) N i :=
  of_standard i (standard p s N K false) (standard p s N K true)

#print axioms dimension
#print axioms standard
#print axioms concrete
end WittABC.Project11.Adapted
