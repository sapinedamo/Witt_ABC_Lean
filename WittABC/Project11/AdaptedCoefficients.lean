import WittABC.H16.FormsFiniteDistribution
import OAI.NumberTheory.ABC.Witt.WeightsCoeffL

/-! Height, extraction of the complementary vector for the pure power tests. -/
noncomputable section
namespace WittABC.Project11.Adapted
open WittABC.H16 OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count
open MvPolynomial Module Finset
set_option maxHeartbeats 800000

abbrev Ex (s : ℕ) := Fin s →₀ ℕ
abbrev B (s : ℕ) (K : Type) [Field K] := WP (Fin 2) s K
abbrev Both (s : ℕ) := Fin 2 × Fin s →₀ ℕ
variable {p s : ℕ} {K : Type} [Field K]

def join (s : ℕ) : Fin s ⊕ Fin s ≃ Fin 2 × Fin s where
  toFun := Sum.elim (Prod.mk 1) (Prod.mk 0)
  invFun i := if i.1 = 0 then .inr i.2 else .inl i.2
  left_inv i := by cases i <;> simp
  right_inv := by rintro ⟨i,j⟩; fin_cases i <;> simp

def mix (a b : Ex s) : Both s := Finsupp.mapDomain (join s) (b.sumElim a)
def embed (a : Ex s) : Both s := Finsupp.mapDomain (Prod.mk 0) a

theorem mix_fst (a b : Ex s) (i : Fin s) : mix a b (0,i) = a i := by
  change Finsupp.mapDomain (join s) (b.sumElim a) (join s (.inr i)) = _
  rw [Finsupp.mapDomain_apply_of_injective (join s).injective]
  simp

theorem mix_snd (a b : Ex s) (i : Fin s) : mix a b (1,i) = b i := by
  change Finsupp.mapDomain (join s) (b.sumElim a) (join s (.inl i)) = _
  rw [Finsupp.mapDomain_apply_of_injective (join s).injective]
  simp

theorem mix_all (m : Both s) : ∃ a b, mix a b = m := by
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i => m (0,i)),
    Finsupp.equivFunOnFinite.symm (fun i => m (1,i)), ?_⟩
  ext ⟨i,j⟩
  fin_cases i <;> simp [mix_fst,mix_snd]

theorem xinj : Function.Injective (Prod.mk (0:Fin 2) : Fin s → Fin 2 × Fin s) :=
  fun _ _ h => (Prod.mk.inj h).2

theorem mix_zero (a : Ex s) : mix a 0 = embed a := by
  ext ⟨i,j⟩
  fin_cases i
  · exact (mix_fst _ _ _).trans (Finsupp.mapDomain_apply_of_injective xinj _ _).symm
  · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, mix_snd, embed,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp [Set.mem_range])]
    rfl

def gram (p : ℕ) (a : Ex s) := ∑ i, a i * p^i.val
def price (p : ℕ) (a : Ex s) := ∑ i, a i * (i.val*p^i.val)

theorem mix_weight (p : ℕ) (a b : Ex s) : slotWeight p (mix a b) = gram p a + gram p b := by
  rw [slotWeight,Finsupp.weight_eq_sum,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp [mix_fst,mix_snd,gram]

theorem mix_energy (p : ℕ) (a b : Ex s) : indexEnergy p (mix a b) = price p a + price p b := by
  rw [indexEnergy,Finsupp.weight_eq_sum,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp [mix_fst,mix_snd,cost,price]

theorem mix_direction (p : ℕ) (a b : Ex s) :
    Finsupp.weight (xWt p) (mix a b) = (gram p a : ℝ) := by
  rw [first_weight]
  simp [mix_fst,gram]

theorem mix_base [NeZero s] (a b : Ex s) : Finsupp.weight xBase (mix a b) = (a 0:ℝ) := by
  rw [first_base,mix_fst]

theorem gram_zero [Fact p.Prime] (a : Ex s) (ha : gram p a = 0) : a = 0 := by
  ext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Nat.zero_le (a j * p^j.val))).mp ha i (mem_univ i)
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)

def split (s : ℕ) (K : Type) [Field K] : B s K →ₐ[K] MvPolynomial (Fin s) (MvPolynomial (Fin s) K) :=
  (sumAlgEquiv K (Fin s) (Fin s)).toAlgHom.comp (rename (join s).symm)

def slice (b : Ex s) : B s K →ₗ[K] B s K :=
  (rename (Prod.mk (0:Fin 2))).toLinearMap.comp
    ((coeffL b).comp (rename (join s).symm).toLinearMap)

theorem slice_apply (b : Ex s) (f : B s K) :
    slice b f = rename (Prod.mk (0:Fin 2)) ((split s K f).coeff b) := rfl

theorem slice_coeff (a b : Ex s) (f : B s K) :
    (slice b f).coeff (embed a) = f.coeff (mix a b) := by
  refine Eq.trans (coeff_rename_mapDomain _ xinj ((split s K f).coeff b) a) ?_
  change (coeffL b (rename (join s).symm f)).coeff a = _
  refine Eq.trans (coeff_coeffL b a (rename (join s).symm f)) ?_
  have h := coeff_rename_mapDomain _ (join s).injective (rename (join s).symm f) (b.sumElim a)
  rw [rename_rename, (join s).self_comp_symm, rename_id] at h
  exact h.symm

theorem slice_terms (b : Ex s) (f : B s K) {m : Both s} (h : m ∈ (slice b f).support) :
    ∃ a, mix a b ∈ f.support ∧ m = embed a := by
  have h' := h
  rw [slice_apply,support_rename_of_injective xinj] at h'
  obtain ⟨a,_,rfl⟩ := mem_image.mp h'
  exact ⟨a, mem_support_iff.mpr (fun hz => mem_support_iff.mp h ((slice_coeff a b f).trans hz)),rfl⟩

theorem split_X (i : Fin 2) (j : Fin s) :
    split s K (X (i,j)) = if i = 0 then C (X j) else X j := by
  fin_cases i <;> simp [split,join]


def bundle (s : ℕ) (K : Type) [Field K] : B s K →+* MvPolynomial (Fin s) (B s K) :=
  (MvPolynomial.map (rename (Prod.mk (0:Fin 2))).toRingHom).comp (split s K).toRingHom

theorem bundle_coeff (f : B s K) (b : Ex s) : (bundle s K f).coeff b = slice b f := by
  exact coeff_map (rename (Prod.mk (0:Fin 2))).toRingHom (split s K f) b

theorem bundle_C (c : K) : bundle s K (C c) = C (C c) := by
  simp [bundle,split]

theorem bundle_X (i : Fin 2) (j : Fin s) :
    bundle s K (X (i,j)) = if i = 0 then C (X (0,j)) else X j := by
  simp only [bundle,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  rw [split_X]
  split <;> simp

theorem slice_pow [Fact p.Prime] (n : ℕ) (b : Ex s) (f : B s K) :
    slice b (powX p n f) = powX p n (slice b f) := by
  let φ := (powX (s := s) (R := K) p n).toRingHom
  have hh : (bundle s K).comp φ = (MvPolynomial.map φ).comp (bundle s K) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, bundle_C,map_C]
      have h : φ (C c) = C c := by change powX p n (C c) = _; rw [powX,waeval_C]; rfl
      rw [h,bundle_C]
    · rintro ⟨i,j⟩
      rw [RingHom.comp_apply, RingHom.comp_apply, bundle_X]
      change bundle s K (powX p n (X (i,j))) = _
      rw [powX,waeval_X]
      fin_cases i
      · change bundle s K ((wx (p := p) 0 ^ n).slot j) = MvPolynomial.map φ (C (X (0,j)))
        rw [map_C]
        have h : W.map (bundle s K) (wx (p := p) 0) =
            W.map (C : B s K →+* MvPolynomial (Fin s) (B s K)) (wx 0) := by
          ext i
          simp only [W.slot_map, slot_wx, bundle_X, ite_true]
        rw [← W.slot_map, map_pow,h, ← map_pow, W.slot_map]
        change _ = C (powX p n (X (0,j)))
        rw [powX,waeval_X]
        rfl
      · change bundle s K (X (1,j)) = MvPolynomial.map φ (X j)
        simp [bundle_X]
  have h := congrArg (fun g : B s K →+* MvPolynomial (Fin s) (B s K) =>
    (g f).coeff b) hh
  simp only [RingHom.comp_apply,coeff_map,bundle_coeff] at h
  exact h

theorem slice_comparison [NeZero s] [Fact p.Prime] (n : ℕ) (b : Ex s) (f : B s K)
    {d : ℝ} (h : Low xBase d (powX p n f)) :
    Low xBase d (powX p n (slice b f)) := by
  rw [← slice_pow]
  intro m hm
  obtain ⟨a,ha,rfl⟩ := slice_terms _ _ hm
  have hl : d ≤ Finsupp.weight xBase (mix a b) := h _ ha
  rw [← mix_zero,mix_base]
  rwa [mix_base] at hl

def swap (s : ℕ) (K : Type) [Field K] : B s K →ₐ[K] B s K :=
  rename fun k => (Fin.rev k.1,k.2)

theorem swap_twice (f : B s K) : swap s K (swap s K f) = f := by
  rw [swap, rename_rename]
  simp [Function.comp_def]
  exact DFunLike.congr_fun rename_id f

theorem swap_coeff (a b : Ex s) (f : B s K) :
    (swap s K f).coeff (mix a b) = f.coeff (mix b a) := by
  let r := fun k : Fin 2 × Fin s => (Fin.rev k.1,k.2)
  have hi : Function.Injective r := fun _ _ h =>
    Prod.ext (Fin.rev_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have he : mix a b = Finsupp.mapDomain r (mix b a) := by
    ext ⟨i,j⟩
    have h₀ := Finsupp.mapDomain_apply_of_injective hi (mix b a) (0,j)
    have h₁ := Finsupp.mapDomain_apply_of_injective hi (mix b a) (1,j)
    fin_cases i
    · exact (mix_fst a b j).trans ((mix_snd b a j).symm.trans h₁.symm)
    · exact (mix_snd a b j).trans ((mix_fst b a j).symm.trans h₀.symm)
  rw [he]
  exact coeff_rename_mapDomain r hi f _

theorem unary_terms [Fact p.Prime] {k : ℕ} {f : forms p s k K}
    (h : f ∈ univariate p s k K) {m : Both s} (hm : m ∈ f.val.support) :
    ∃ a, m = embed a ∧ gram p a = k := by
  obtain ⟨a,b,rfl⟩ := mix_all m
  have hw : slotWeight p (mix a b) = k := f.property (mem_support_iff.mp hm)
  have hx : (k:ℝ) ≤ Finsupp.weight (xWt p) (mix a b) := (univariate_iff _).mp h _ hm
  rw [mix_weight] at hw
  rw [mix_direction, Nat.cast_le] at hx
  have hz : gram p b = 0 := by omega
  exact ⟨a, by rw [gram_zero b hz,mix_zero], by omega⟩

theorem bundle_unary [Fact p.Prime] {k : ℕ} {f : forms p s k K}
    (h : f ∈ univariate p s k K) : bundle s K f.val = C f.val := by
  have he : (bundle s K).comp (rename (Prod.mk (0:Fin 2))).toRingHom =
      C.comp (rename (Prod.mk (0:Fin 2))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [bundle_C]
    · intro j; simp [bundle_X]
  rw [f.val.as_sum]
  simp only [map_sum]
  apply sum_congr rfl
  intro m hm
  obtain ⟨a,ha,_⟩ := unary_terms h hm
  have hx := DFunLike.congr_fun he (monomial a (f.val.coeff m))
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    rename_monomial, show Finsupp.mapDomain (Prod.mk 0) a = m from ha.symm] using hx


theorem unary_swap_slice [Fact p.Prime] {k : ℕ} {f : forms p s k K}
    (h : f ∈ univariate p s k K) (b : Ex s) :
    slice b (swap s K f.val) = C (f.val.coeff (embed b)) := by
  ext m
  by_cases h0 : m = 0
  · subst m
    have ht := slice_coeff 0 b (swap s K f.val)
    rw [swap_coeff,mix_zero, show embed (0:Ex s) = 0 from Finsupp.mapDomain_zero] at ht
    rw [coeff_C,ite_eq_left rfl]
    exact ht
  rw [coeff_C,ite_eq_right (Ne.symm h0)]
  by_contra hn
  obtain ⟨a,ha,rfl⟩ := slice_terms _ _ (mem_support_iff.mpr hn)
  have ha' : mix b a ∈ f.val.support := mem_support_iff.mpr fun ht =>
    mem_support_iff.mp ha ((swap_coeff a b f.val).trans ht)
  obtain ⟨x,hx,_⟩ := unary_terms h ha'
  have he : a = 0 := by
    ext i
    rw [← mix_snd b a i,hx,← mix_zero,mix_snd]
  apply h0
  rw [he, embed, Finsupp.mapDomain_zero]

theorem product_coeff [Fact p.Prime] {k j : ℕ} {f : forms p s k K}
    {g : forms p s j K} (h : f ∈ univariate p s k K)
    (hg : g ∈ univariate p s j K) (a b : Ex s) :
    (f.val * swap s K g.val).coeff (mix a b) =
      f.val.coeff (embed a) * g.val.coeff (embed b) := by
  rw [← slice_coeff, ← bundle_coeff, map_mul, bundle_unary h]
  have he := coeff_C_mul b f.val (bundle s K (swap s K g.val))
  have ht := he.trans (congrArg (f.val * ·) ((bundle_coeff (swap s K g.val) b).trans
    (unary_swap_slice hg b)))
  have ht' := ht.trans (mul_comm _ _)
  refine (congrArg (fun z : B s K => z.coeff (embed a)) ht').trans ?_
  exact (coeff_C_mul (embed a) (g.val.coeff (embed b)) f.val).trans (mul_comm _ _)

theorem unary_detect [Fact p.Prime] {k : ℕ} {f : forms p s k K}
    (h : f ∈ univariate p s k K) (hz : ∀ a, f.val.coeff (embed a) = 0) : f = 0 := by
  apply Subtype.ext
  ext m
  change f.val.coeff m = (0 : B s K).coeff m
  change f.val.coeff m = 0
  by_contra hn
  obtain ⟨a,rfl,_⟩ := unary_terms h (mem_support_iff.mpr hn)
  exact hn (hz a)

theorem degree_of_coeff [Fact p.Prime] {k : ℕ} {f : forms p s k K} {a : Ex s}
    (h : f.val.coeff (embed a) ≠ 0) : gram p a = k := by
  have hw : slotWeight p (embed a) = k := f.property h
  rw [← mix_zero,mix_weight] at hw
  simpa [gram] using hw

#print axioms slice_pow
#print axioms product_coeff
end WittABC.Project11.Adapted
