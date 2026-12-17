import WittABC.H16.FormsFinite

/-! Transport A.1, upper cost at a fixed energy cutoff.
The finite rows are actual coefficients of the power polynomials. -/
noncomputable section
namespace WittABC.H16
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial
open Module Finset Real
open scoped Classical
set_option maxHeartbeats 1200000

variable {p s N n k : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

omit [NeZero s] [Fact p.Prime] in
theorem univariate_iff (x : forms p s k K) :
    x ∈ univariate p s k K ↔ Low (xWt p) k x.val := by
  constructor
  · intro h m hm
    exact le_of_not_gt fun hbad => (mem_support_iff.mp hm) (h m hbad)
  · intro h m hm
    exact h.coeff_eq_zero hm

theorem powerBlock_iff {j : Fin 3} (hk : dir s N 0 j ≤ k) (x : forms p s k K) :
    x ∈ powerBlock p s N k K j ↔ x ∈ univariate p s k K ∧
      ∀ n : ℕ, 2 ≤ n → Low xBase (test s N 0 j n) (powX p n x.val) := by
  unfold powerBlock
  rw [ite_eq_right (not_lt.mpr hk)]
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun n hn m hm => le_of_not_gt fun hbad =>
      (mem_support_iff.mp hm) (h (n,m) ⟨hn,hbad⟩)⟩
  · rintro ⟨hx,h⟩
    exact ⟨hx, fun r hr => (h r.1 hr.1).coeff_eq_zero hr.2⟩

omit [NeZero s] in
theorem power_weight (x : forms p s k K) (hx : x ∈ univariate p s k K)
    (hn : 1 ≤ n) (m : Fin 2 × Fin s →₀ ℕ) (hm : m ∈ (powX p n x.val).support) :
    slotWeight p m = n*k ∧ Finsupp.weight (xWt p) m = ((n*k:ℕ):ℝ) := by
  have hu : Deg (wt p) ((n:ℝ)*k) (powX p n x.val) := by
    unfold powX
    apply ((formsHomog x).deg.scaled (Nat.cast_nonneg (α := ℝ) n)).waeval
    intro i j
    fin_cases i
    · simpa [wt] using (WDeg.wx (s := s) (R := K) (p := p) (i := (0:Fin 2))).pow n j
    · exact (WDeg.wx (s := s) (R := K) (p := p) (i := (1:Fin 2))).mono
        (show (1:ℝ) ≤ n by exact_mod_cast hn) j
  have hl := moving_weight ((univariate_iff x).mp hx) n m hm
  have hxw : Finsupp.weight (xWt p) m ≤ Finsupp.weight (wt p) m := by
    apply weight_mono
    intro i
    unfold xWt wt
    split <;> first | exact le_rfl | positivity
  have h := le_antisymm (hu m hm) (hl.trans hxw)
  have h' := le_antisymm (hxw.trans (hu m hm)) hl
  rw [← slotWeight_cast] at h
  exact ⟨by exact_mod_cast h, by rw [Nat.cast_mul]; exact h'⟩

/-- A candidate coefficient. The first weight is exactly nk. The second
vector contributes no weight, and the base is fixed by the positive slots. -/
abbrev Bad (p s N k : ℕ) [NeZero s] (j : Fin 3) :=
  Σ n : ↥(Ico 2 (s^2)), {m : Terms p s (n.val*k) //
    Finsupp.weight (xWt p) m.val = ((n.val*k:ℕ):ℝ) ∧
      Finsupp.weight xBase m.val < test s N 0 j n.val}

abbrev badFinite (p s N k : ℕ) [NeZero s] [Fact p.Prime] (j : Fin 3) :
    Fintype (Bad p s N k j) := by
  let _ (d : ℕ) : Fintype (Terms p s d) := termsFinite p s d
  unfold Bad
  infer_instance

abbrev BadAt (p s N k l : ℕ) [NeZero s] (j : Fin 3) :=
  {r : Bad p s N k j // indexEnergy p r.2.val.val < l}

def badRow {j : Fin 3} (r : Bad p s N k j) : forms p s k K →ₗ[K] K :=
  (lcoeff K r.2.val.val).comp ((powX p r.1.val).toLinearMap.comp (forms p s k K).subtype)

variable [CharP K p]

theorem finite_block_iff {j : Fin 3} (hs : 10^5 ≤ s)
    (hk : dir s N 0 j ≤ k) (hk' : k ≤ N) (x : forms p s k K) :
    x ∈ powerBlock p s N k K j ↔ x ∈ univariate p s k K ∧
      ∀ n ∈ Ico 2 (s^2), Low xBase (test s N 0 j n) (powX p n x.val) := by
  rw [powerBlock_iff hk]
  constructor
  · exact fun ⟨hx,h⟩ => ⟨hx,fun n hn => h n (mem_Ico.mp hn).1⟩
  rintro ⟨hx,h⟩
  refine ⟨hx,fun n hn => ?_⟩
  by_cases h' : n < s^2
  · exact h n (mem_Ico.mpr ⟨hn,h'⟩)
  have hd := ((univariate_iff x).mp hx).mono hk
  have he : Deg (energy p) (s*(N:ℝ)) x.val :=
    (energy_of_weight (formsHomog x).deg).mono
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hk') (by positivity))
  exact large_power hs hd he ((cut_in_square hs).trans (by exact_mod_cast le_of_not_gt h'))

theorem rows_at_cutoff {j : Fin 3} (hs : 10^5 ≤ s)
    (hk : dir s N 0 j ≤ k) (hk' : k ≤ N) (l : ℕ) (x : forms p s k K)
    (hx : x ∈ univariate p s k K) (he : x ∈ energySpace p s k K l) :
    x ∈ powerBlock p s N k K j ↔
      ∀ r : BadAt p s N k (l+1) j, badRow r.val x = 0 := by
  rw [finite_block_iff hs hk hk' x]
  constructor
  · exact fun h r => (h.2 _ r.val.1.property).coeff_eq_zero r.val.2.property.2
  intro h
  refine ⟨hx,fun n hn m hm => ?_⟩
  by_contra! hbad
  obtain ⟨hw,hw'⟩ := power_weight x hx ((show 1 ≤ 2 by decide).trans (mem_Ico.mp hn).1) m hm
  have hu : Deg (energy p) l (powX p n x.val) := by
    unfold powX
    apply (show Deg (energy p) l x.val from he).waeval_energy
    intro i
    fin_cases i
    · exact WEnergy.wx.pow n
    · exact WEnergy.wx
  have hl : indexEnergy p m < l+1 := Nat.lt_succ_of_le
    (Nat.cast_le (α := ℝ) |>.mp (by rw [indexEnergy_cast]; exact hu m hm))
  exact (mem_support_iff.mp hm) (h ⟨⟨⟨n,hn⟩,⟨⟨m,hw⟩,hw',hbad⟩⟩,hl⟩)

theorem kernel_cost {U V Z : Type} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
    [FiniteDimensional K U] [FiniteDimensional K V] [FiniteDimensional K Z]
    (T : U →ₗ[K] Z) (ι : LinearMap.ker T →ₗ[K] V) (hι : Function.Injective ι) :
    finrank K U ≤ finrank K Z + finrank K V := by
  have hdim := T.finrank_range_add_finrank_ker
  exact hdim.symm.trans_le (Nat.add_le_add (LinearMap.range T).finrank_le
    (LinearMap.finrank_le_finrank_of_injective hι))

theorem row_codimension {j : Fin 3} (hs : 10^5 ≤ s)
    (hk : dir s N 0 j ≤ k) (hk' : k ≤ N) (l : ℕ)
    [Fintype (BadAt p s N k (l+1) j)] :
    finrank K (univariate p s k K ⊓ energySpace p s k K l : Submodule K (forms p s k K)) ≤
      Fintype.card (BadAt p s N k (l+1) j) +
        finrank K (powerBlock p s N k K j ⊓ energySpace p s k K l :
          Submodule K (forms p s k K)) := by
  let U := univariate p s k K ⊓ energySpace p s k K l
  let V := powerBlock p s N k K j ⊓ energySpace p s k K l
  let T : U →ₗ[K] (BadAt p s N k (l+1) j → K) :=
    LinearMap.pi fun r => (badRow r.val).comp U.subtype
  have hmap : ∀ x : LinearMap.ker T, x.val.val ∈ V := by
    intro x
    refine ⟨(rows_at_cutoff hs hk hk' l _ x.val.property.1 x.val.property.2).mpr ?_,
      x.val.property.2⟩
    exact fun r => congrFun (LinearMap.mem_ker.mp x.property) r
  let ι : LinearMap.ker T →ₗ[K] V :=
    (U.subtype.comp (LinearMap.ker T).subtype).codRestrict V hmap
  have hι : Function.Injective ι := by
    intro x y h
    have he : (ι x).val = (ι y).val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext he)
  have hdim := kernel_cost (K := K) (U := U) (V := V)
    (Z := BadAt p s N k (l+1) j → K) T ι hι
  rw [Module.finrank_pi] at hdim
  exact hdim

theorem block_zero (p s N k : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K]
    (t : Option (Fin 3)) : levelBlock p s N K t k 0 = 0 := by
  let A := match t with
    | none => univariate p s k K
    | some j => powerBlock p s N k K j
  have h : A ⊓ filtration p s k K 0 = (⊥ : Submodule K (forms p s k K)) := inf_bot_eq A
  exact (congrArg (fun S : Submodule K (forms p s k K) => (finrank K S : ℝ)) h).trans
    (by simp)

theorem cumulative_bad {j : Fin 3} (hs : 10^5 ≤ s)
    (hk : dir s N 0 j ≤ k) (hk' : k ≤ N) (l : ℕ)
    [Fintype (Bad p s N k j)] (K : Type) [Field K] [CharP K p] :
    levelBlock p s N K none k l - levelBlock p s N K (some j) k l ≤
      ∑ r : Bad p s N k j, if indexEnergy p r.2.val.val < l then (1:ℝ) else 0 := by
  cases l with
  | zero =>
    simp [block_zero]
  | succ l =>
    have h := row_codimension (K := K) hs hk hk' l
    have hc : Fintype.card (BadAt p s N k (l+1) j) =
        (univ.filter (fun r : Bad p s N k j => indexEnergy p r.2.val.val < l+1)).card :=
      Fintype.card_subtype _
    rw [hc] at h
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, sub_le_iff_le_add]
    simp only [levelBlock,cumulative,filtration]
    exact_mod_cast h

theorem weighted_bad {j : Fin 3} (hs : 10^5 ≤ s)
    (hk : dir s N 0 j ≤ k) (hk' : k ≤ N) (hb : 0 < bed s N)
    [Fintype (Bad p s N k j)] (K : Type) [Field K] [CharP K p] :
    rawBlock p s N K none k - rawBlock p s N K (some j) k ≤
      ∑ r : Bad p s N k j, exp (-1/bed s N)^(indexEnergy p r.2.val.val) := by
  let q := exp (-1/bed s N)
  have hq : 0 ≤ q := (exp_pos _).le
  have hq' : q ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hb.le)
  let u := levelBlock p s N K none k
  let v := levelBlock p s N K (some j) k
  have he : rawBlock p s N K none k - rawBlock p s N K (some j) k =
      bracket q (s*k+1) (fun l => u l - v l) := by
    unfold rawBlock bracket
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    unfold u v q
    ring
  rw [he]
  have hz : u 0 - v 0 =
      ∑ r : Bad p s N k j, if indexEnergy p r.2.val.val < 0 then (1:ℝ) else 0 := by
    simp [u,v,block_zero]
  apply le_trans (bracket_mono hq hq' hz (fun l => cumulative_bad hs hk hk' l K) _)
  rw [bracket_sum]
  exact sum_le_sum (fun r _ => bracket_step q hq _ _)

#print axioms kernel_cost
#print axioms row_codimension
#print axioms block_zero
#print axioms cumulative_bad
#print axioms weighted_bad

#print axioms univariate_iff
#print axioms powerBlock_iff
#print axioms power_weight
#print axioms finite_block_iff
#print axioms rows_at_cutoff
end WittABC.H16
