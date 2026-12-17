import WittABC.Project11.AdaptedCharts
import WittABC.Project11.AdaptedCoefficients
import WittABC.Project11.AdaptedJoint

/-! Height. Taking one vector's coefficients identifies a filtered block
for the other vector, including all its pure-power rows. -/
noncomputable section
namespace WittABC.Project11.Adapted
open WittABC.H16 WittABC.Generic WittABC.Project11.InitialH16
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.XNeZeroWeightTheory
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial Module
open scoped Classical
set_option maxHeartbeats 1000000

variable {p s N k l : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

def block (p s N : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K] (t : Option (Fin 3))
    (k : ℕ) : Submodule K (forms p s k K) :=
  match t with
  | none => univariate p s k K
  | some j => powerBlock p s N k K j

def valid (p s N : ℕ) [Fact p.Prime] [NeZero s] (t : Option (Fin 3)) (f : B s K) : Prop :=
  ∀ j, t = some j → testAt p s N j f

def proj (p s k : ℕ) (K : Type) [Field K] (a : Ex s) : forms p s k K →ₗ[K] K :=
  (lcoeff K (embed a)).comp (forms p s k K).subtype

theorem block_iff {t : Option (Fin 3)} {f : forms p s k K} :
    f ∈ block p s N K t k ↔ f ∈ univariate p s k K ∧ valid p s N t f.val := by
  cases t with
  | none => simp [block,valid]
  | some j =>
    simp only [block,valid, Option.some.injEq, forall_eq', testAt]
    rcases le_or_gt (dir s N 0 j) (k:ℝ) with h|h
    · rw [powerBlock_iff h]
      exact ⟨fun hx => ⟨hx.1, ((univariate_iff _).mp hx.1).mono h,hx.2⟩,
        fun hx => ⟨hx.1,hx.2.2⟩⟩
    · rw [powerBlock,ite_eq_left h,Submodule.mem_bot]
      constructor
      · rintro rfl
        exact ⟨Submodule.zero_mem _,Low.zero,fun n _ => by simp only [Submodule.coe_zero,map_zero]; exact Low.zero⟩
      · intro hx
        apply unary_detect hx.1
        intro a
        by_contra ha
        have hk := degree_of_coeff ha
        have hd : dir s N 0 j ≤ Finsupp.weight (xWt p) (embed a) :=
          hx.2.1 _ (mem_support_iff.mpr ha)
        rw [← mix_zero,mix_direction,hk] at hd
        exact not_le.mpr h hd

omit [Fact p.Prime] [NeZero s] in
theorem level_iff {f : forms p s k K} :
    f ∈ filtration p s k K l ↔ ∀ m ∈ f.val.support, indexEnergy p m < l := by
  cases l with
  | zero =>
    rw [filtration,Submodule.mem_bot]
    constructor
    · rintro rfl; simp
    · intro h
      apply Subtype.ext
      apply MvPolynomial.ext
      intro m
      change f.val.coeff m = 0
      by_contra hm
      exact Nat.not_lt_zero _ (h m (mem_support_iff.mpr hm))
  | succ l =>
    change Deg (energy p) l f.val ↔ _
    simp only [Deg, OnSupp, ← indexEnergy_cast, Nat.cast_le,Nat.lt_succ_iff]

omit [NeZero s] in
theorem unary_level {f : forms p s k K} (hf : f ∈ univariate p s k K) (l : ℕ) :
    f ∈ filtration p s k K l ↔ ∀ i, proj p s k K i f ≠ 0 → price p i < l := by
  rw [level_iff]
  have he (i : Ex s) : indexEnergy p (embed i) = price p i := by
    rw [← mix_zero,mix_energy]
    simp [price]
  constructor
  · exact fun h i hi => (he i) ▸ h (embed i) (mem_support_iff.mpr hi)
  · intro h m hm
    obtain ⟨a,rfl,_⟩ := unary_terms hf hm
    rw [he]
    exact h a (mem_support_iff.mp hm)

theorem basis_choice (p s N k : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K] :
    ∃ S, Pivots (proj p s k K) (price p) (filtration p s k K) (block p s N K (some 0) k) S :=
  pivots _ _ _ _ (s*k) (by rw [filtration_full]; exact le_top)
    (fun _ hf => unary_detect (block_iff.mp hf).1)
    (fun _ hf => unary_level (block_iff.mp hf).1)

theorem slice_block {a : Ex s} {t : Option (Fin 3)} {F : forms p s N K}
    (hf : valid p s N t F.val) (he : F ∈ filtration p s N K l)
    (hka : k + gram p a = N) :
    ∃ f : forms p s k K, f.val = slice a F.val ∧ f ∈ block p s N K t k ∧
      f ∈ filtration p s k K (l - price p a) := by
  have hw (b : Ex s) (hm : mix b a ∈ F.val.support) : gram p b = k := by
    have ht : slotWeight p (mix b a) = N := F.property (mem_support_iff.mp hm)
    rw [mix_weight] at ht
    exact Nat.add_right_cancel (ht.trans hka.symm)
  have hh : slice a F.val ∈ forms p s k K := by
    intro m hm
    obtain ⟨b,hb,rfl⟩ := slice_terms _ _ (mem_support_iff.mpr hm)
    change slotWeight p (embed b) = k
    rw [← mix_zero,mix_weight,hw b hb]
    simp [gram]
  refine ⟨⟨_,hh⟩,rfl,block_iff.mpr ⟨(univariate_iff _).mpr ?_,?_⟩,level_iff.mpr ?_⟩
  · intro m hm
    obtain ⟨b,hb,rfl⟩ := slice_terms a F.val hm
    rw [← mix_zero,mix_direction,hw b hb]
  · intro j hj
    refine ⟨?_,fun n hn => slice_comparison n a F.val ((hf j hj).2 _ hn)⟩
    intro m hm
    obtain ⟨b,hb,rfl⟩ := slice_terms a F.val hm
    rw [← mix_zero,mix_direction,← mix_direction p b a]
    exact (hf j hj).1 _ hb
  · intro m hm
    obtain ⟨b,hb,rfl⟩ := slice_terms a F.val hm
    have ht := level_iff.mp he _ hb
    rw [mix_energy] at ht
    rw [← mix_zero,mix_energy,show price p (0:Ex s) = 0 by simp [price]]
    omega

def side (z : Bool) : Option (Fin 3) := if z then some 1 else none
def space (p s N : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K] (z : Bool) :=
  let Γ := charts p s K
  if z then oneChart Γ N 0 0 ⊓ oneChart Γ N 0 1 else oneChart Γ N 0 0

omit [NeZero s] in
theorem swap_eq (p : ℕ) [Fact p.Prime] (f : B s K) :
    pull (charts p s K 1) f = swap s K f := by
  suffices h : pull (charts p s K 1) = swap s K from DFunLike.congr_fun h _
  apply MvPolynomial.algHom_ext
  rintro ⟨i,j⟩
  rw [pull,waeval_X,swap,rename_X]
  fin_cases i <;> simp [charts,matrixInProof_227,Matrix.mulVec,dotProduct]

theorem space_iff {z : Bool} {F : forms p s N K} :
    F ∈ space p s N K z ↔ valid p s N (some 0) F.val ∧ valid p s N (side z) (swap s K F.val) := by
  cases z <;> simp [space,side,Submodule.mem_inf,oneChart_iff,valid,testAt,swap_eq,
    show charts p s K 0 = 1 from rfl]

theorem valid_mul {t : Option (Fin 3)} {f : B s K} (h : valid p s N t f) (g : B s K) :
    valid p s N t (f*g) := by
  intro j hj
  refine ⟨(h j hj).1.mul_right (fun i => by unfold xWt wt; split <;> positivity), ?_⟩
  intro n hn
  rw [map_mul]
  exact ((h j hj).2 n hn).mul_right (fun i => by unfold xBase; split <;> norm_num)

theorem assemble {z : Bool} {j : ℕ} (hk : k + j = N)
    {f : forms p s k K} {g : forms p s j K}
    (hf : f ∈ block p s N K (some 0) k) (hg : g ∈ block p s N K (side z) j)
    {i : ℕ} (hfe : f ∈ filtration p s k K (i+1)) (hge : g ∈ filtration p s j K (l-i)) :
    ∃ F : forms p s N K, F ∈ space p s N K z ∧ F ∈ filtration p s N K l ∧
      ∀ a b, F.val.coeff (mix a b) = f.val.coeff (embed a) * g.val.coeff (embed b) := by
  obtain ⟨hfu,hfv⟩ := block_iff.mp hf
  obtain ⟨hgu,hgv⟩ := block_iff.mp hg
  let H := f.val * swap s K g.val
  have hc (a b) (h : H.coeff (mix a b) ≠ 0) :
      proj p s k K a f ≠ 0 ∧ proj p s j K b g ≠ 0 := by
    exact not_or.mp (mt mul_eq_zero.mpr (fun he => h ((product_coeff hfu hgu a b).trans he)))
  have hm : H ∈ forms p s N K := by
    intro m h
    obtain ⟨a,b,rfl⟩ := mix_all m
    obtain ⟨ha,hb⟩ := hc a b h
    change slotWeight p (mix a b) = N
    rw [mix_weight,degree_of_coeff (f := f) (a := a) ha,degree_of_coeff (f := g) (a := b) hb,hk]
  refine ⟨⟨H,hm⟩,space_iff.mpr ⟨valid_mul hfv _,?_⟩,level_iff.mpr ?_,product_coeff hfu hgu⟩
  · change valid _ _ _ _ (swap s K (f.val * swap s K g.val))
    rw [map_mul,swap_twice,mul_comm]
    exact valid_mul hgv _
  · intro m h
    obtain ⟨a,b,rfl⟩ := mix_all m
    obtain ⟨ha,hb⟩ := hc a b (mem_support_iff.mp h)
    have hl := (unary_level hfu _).mp hfe a ha
    have hr := (unary_level hgu _).mp hge b hb
    rw [mix_energy]
    omega

#print axioms block_iff
#print axioms basis_choice
#print axioms slice_block
#print axioms assemble
end WittABC.Project11.Adapted
