import WittABC.H16.FormsBracket

/-! Filtered bases by elimination of a highest nonzero coefficient.
The coordinates work simultaneously at every level. -/
noncomputable section
namespace WittABC.Project11.Adapted
open Finset Module
open scoped Classical

variable {K V M : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem drop_one (A : Submodule K V) (c : V →ₗ[K] K)
    (h : ∃ x ∈ A, c x ≠ 0) :
    1 + finrank K (A ⊓ LinearMap.ker c : Submodule K V) = finrank K A := by
  let f := c.comp A.subtype
  have hs : Function.Surjective f := by
    obtain ⟨x,hx,hc⟩ := h
    intro y
    refine ⟨(y / c x) • (⟨x,hx⟩ : A), ?_⟩
    rw [map_smul]
    exact div_mul_cancel₀ y hc
  have he : (LinearMap.ker f).map A.subtype = A ⊓ LinearMap.ker c := by
    ext x
    constructor
    · rintro ⟨u,h,rfl⟩
      exact ⟨u.property,h⟩
    · intro h
      exact ⟨⟨x,h.1⟩,h.2,rfl⟩
  rw [← he, Submodule.finrank_map_subtype_eq]
  have ht := f.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self] at ht

variable (c : M → V →ₗ[K] K) (e : M → ℕ) (F : ℕ → Submodule K V)

structure Pivots (A : Submodule K V) (S : Finset M) : Prop where
  active : ∀ i ∈ S, ∃ x ∈ A, c i x ≠ 0
  detects : ∀ x ∈ A, (∀ i ∈ S, c i x = 0) → x = 0
  rank : ∀ l, finrank K (A ⊓ F l : Submodule K V) = (S.filter (fun i => e i < l)).card

theorem pivots (A : Submodule K V) (D : ℕ)
    (hfull : A ≤ F (D+1))
    (hzero : ∀ x ∈ A, (∀ i, c i x = 0) → x = 0)
    (hlevel : ∀ x ∈ A, ∀ l, x ∈ F l ↔ ∀ i, c i x ≠ 0 → e i < l) :
    ∃ S, Pivots c e F A S := by
  suffices h : ∀ n, finrank K A ≤ n → ∃ S, Pivots c e F A S from h _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    intro hn
    let T := (range (D+1)).filter fun j => ∃ i, e i = j ∧ ∃ x ∈ A, c i x ≠ 0
    have hT (i) (h : ∃ x ∈ A, c i x ≠ 0) : e i ∈ T := by
      obtain ⟨x,hx,hc⟩ := h
      exact mem_filter.mpr ⟨mem_range.mpr ((hlevel _ hx _).mp (hfull hx) i hc),
        i,rfl,x,hx,hc⟩
    by_cases ht : T.Nonempty
    · obtain ⟨i,hi,hx⟩ := (mem_filter.mp (max'_mem T ht)).2
      have he (l) (hl : e i < l) : A ≤ F l := by
        intro x h
        exact (hlevel _ h _).mpr fun j hj =>
          lt_of_le_of_lt ((le_max' T _ (hT j ⟨x,h,hj⟩)).trans_eq hi.symm) hl
      let A' := A ⊓ LinearMap.ker (c i)
      have hr : 1 + finrank K A' = finrank K A := drop_one _ _ hx
      have hle : A' ≤ A := inf_le_left
      obtain ⟨S,hS⟩ := ih (finrank K A') (by omega) A' (hle.trans hfull)
        (fun x h => hzero _ (hle h)) (fun x h => hlevel _ (hle h)) le_rfl
      have hni : i ∉ S := by
        intro h
        obtain ⟨x,hm,hx⟩ := hS.active i h
        exact hx hm.2
      refine ⟨insert i S,?_,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|h
        · exact hx
        obtain ⟨x,hm,hc⟩ := hS.active j h
        exact ⟨x,hle hm,hc⟩
      · intro x hm hc
        exact hS.detects x ⟨hm,hc i (mem_insert_self ..)⟩ (fun j hj => hc j (mem_insert_of_mem hj))
      · intro l
        rw [filter_insert]
        by_cases hl : e i < l
        · rw [ite_eq_left hl,card_insert_of_notMem (fun h => hni (mem_filter.mp h).1),
            ← hS.rank,inf_eq_left.mpr (hle.trans (he _ hl)),inf_eq_left.mpr (he _ hl),← hr,
            add_comm]
        · have heq : A ⊓ F l = A' ⊓ F l := by
            refine le_antisymm (fun x h => ⟨⟨h.1, ?_⟩,h.2⟩) (inf_le_inf_right _ hle)
            exact show c i x = 0 from by
              by_contra hc
              exact hl ((hlevel x h.1 _).mp h.2 i hc)
          rw [ite_eq_right hl,heq,hS.rank]
    · have hA : A = ⊥ := eq_bot_iff.mpr fun x hx =>
        (hzero x hx fun i => by
          by_contra hi
          exact ht ⟨_,hT i ⟨x,hx,hi⟩⟩)
      subst A
      refine ⟨∅,by simp,fun x hx _ => hx,?_⟩
      intro l
      rw [bot_inf_eq, finrank_bot]
      simp



variable {c e F}

theorem Pivots.interpolate {A : Submodule K V} {S : Finset M} (h : Pivots c e F A S)
    (hlevel : ∀ x ∈ A, ∀ l, x ∈ F l ↔ ∀ i, c i x ≠ 0 → e i < l)
    (i : M) : ∃ x ∈ A, x ∈ F (e i + 1) ∧ ∀ j ∈ S, c j x = if i = j then 1 else 0 := by
  let T := S.filter (fun j => e j < e i+1)
  let U := A ⊓ F (e i+1)
  let π : U →ₗ[K] (↥T → K) := LinearMap.pi fun j => (c j).comp U.subtype
  have hinj : Function.Injective π := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply Subtype.ext
    apply h.detects x.val x.property.1
    intro j hj
    by_contra hn
    have ht : j ∈ T := mem_filter.mpr ⟨hj,(hlevel _ x.property.1 _).mp x.property.2 _ hn⟩
    exact hn (congrFun hx ⟨j,ht⟩)
  have hs : Function.Surjective π :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_pi,Fintype.card_coe]; exact h.rank _)).mp hinj
  obtain ⟨x,hx⟩ := hs (fun j => if i = j.val then 1 else 0)
  refine ⟨x.val,x.property.1,x.property.2,fun j hj => ?_⟩
  by_cases hlt : e j < e i + 1
  · exact congrFun hx ⟨j,mem_filter.mpr ⟨hj,hlt⟩⟩
  have hne : i ≠ j := by intro he; subst j; omega
  rw [ite_eq_right hne]
  by_contra hn
  exact hlt ((hlevel _ x.property.1 _).mp x.property.2 _ hn)

#print axioms pivots
#print axioms Pivots.interpolate
end WittABC.Project11.Adapted
