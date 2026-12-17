import WittABC.H16.PolarMinor
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Int.Interval

/-! Transport §4.7, Step 3. Specialize the finite collection of
attained minors simultaneously, before the residue prime is chosen. -/
noncomputable section
namespace WittABC.H16.Polar
open MvPolynomial Finset
set_option maxHeartbeats 1400000

variable {ι α β τ : Type}

theorem grid [Finite ι] (P : MvPolynomial ι ℤ) {D : ℕ}
    (hd : P.totalDegree ≤ D) (hn : P ≠ 0) :
    ∃ x : ι → ℤ, (∀ i, 0 ≤ x i ∧ x i ≤ D) ∧ eval x P ≠ 0 := by
  by_contra! h
  apply hn
  apply eq_zero_of_eval_zero_at_prod_finset P (fun _ => Icc (0:ℤ) D)
  · intro i
    have := (degreeOf_le_totalDegree P i).trans hd
    rw [Int.card_Icc]
    omega
  · exact fun x hx => h x (fun i => mem_Icc.mp (hx i))

def gridSize [Fintype α] (m s : ℕ) (q : α → ℕ) :=
  m + m*s*∏ j, (q j + 1)^s

def J (s : ℕ) := (2:ℤ)^(s^2)

def red {α β : Type} (p : ℕ) (A : Matrix α β ℤ) :=
  A.map (Int.castRingHom (ZMod p))

variable [Fintype α] [Fintype β] [Fintype τ]

theorem specialize {R : Type} [CommRing R] [IsDomain R] (s : ℕ) (q : α → ℕ)
    (f : Fin (Fintype.card β) → α) (B : τ → Minor (α × β))
    (Φ : MvPolynomial (α × β) ℤ →+* R)
    (hf : Φ (column (β := β) f).test ≠ 0) (hB : ∀ t, Φ (B t).test ≠ 0)
    (hd : ∑ t, (B t).size ≤ Fintype.card β*s*∏ j, (q j + 1)^s) :
    ∃ A₀ : Matrix α β ℤ,
      (∀ i j, 0 ≤ A₀ i j ∧ A₀ i j ≤ gridSize (Fintype.card β) s q) ∧
      ∃ N : ℕ, (∑ j, (q j + 1)) ≤ N ∧
      ∀ (p : ℕ) [Fact p.Prime], N < p →
      ∀ A ∈ ({A₀, J s • A₀} : Set (Matrix α β ℤ)),
        (red p A).rank = Fintype.card β ∧
        ∀ t, (eval (Function.uncurry A) (B t).test : ZMod p) ≠ 0 := by
  classical
  let P := (column (β := β) f).test * ∏ t, (B t).test
  have hn : P ≠ 0 := by
    have hn' : Φ P ≠ 0 := by
      simp only [P,map_mul,map_prod]
      exact mul_ne_zero hf (prod_ne_zero_iff.mpr (fun t _ => hB t))
    exact fun h => hn' (by rw [h,map_zero])
  have hg : P.totalDegree ≤ gridSize (Fintype.card β) s q := by
    refine (totalDegree_mul ..).trans (Nat.add_le_add (column (β := β) f).degree_test ?_)
    exact (totalDegree_finsetProd ..).trans
      ((sum_le_sum (fun i _ => (B i).degree_test)).trans hd)
  obtain ⟨x,hx,hv⟩ := grid P hg hn
  let A₀ : Matrix α β ℤ := Matrix.of (fun i j => x (i,j))
  let Q := ∑ j, (q j + 1)
  let N := max Q (max (eval x P).natAbs (J s).natAbs)
  refine ⟨A₀,fun i j => hx (i,j),N,le_max_left _ _,?_⟩
  intro p inst hp
  have ht := (max_lt_iff.mp (max_lt_iff.mp hp).2)
  have hJ : (J s : ZMod p) ≠ 0 := Minor.survives _ (by unfold J; positivity) ht.2
  have hp' := Minor.survives _ hv ht.1
  simp only [P,map_mul,map_prod,Int.cast_mul,Int.cast_prod,mul_ne_zero_iff,prod_ne_zero_iff] at hp'
  intro A hA
  have he (C : Minor (α × β)) (hc : (eval x C.test : ZMod p) ≠ 0) :
      (eval (Function.uncurry A) C.test : ZMod p) ≠ 0 := by
    rcases hA with h|h
    · rw [h]
      exact hc
    · have hh : A = J s • A₀ := h
      rw [hh]
      change (eval (J s • x) C.test : ZMod p) ≠ 0
      rw [C.scale,Int.cast_mul,Int.cast_pow]
      exact mul_ne_zero (pow_ne_zero _ hJ) hc
  refine ⟨le_antisymm (Matrix.rank_le_card_width _) ?_,fun i => he _ (hp'.2 i (mem_univ i))⟩
  apply Minor.rank_lower (column (β := β) f) (Function.uncurry A) (red p A) f (Fintype.equivFin β).symm
  · intro i j
    change (A (f i) ((Fintype.equivFin β).symm j) : ZMod p) =
      (eval (Function.uncurry A) (X (f i,(Fintype.equivFin β).symm j)) : ZMod p)
    rw [eval_X]
    rfl
  · exact he _ hp'.1


/-- Two attained minors already give exactness after reduction when
the consecutive maps compose to zero and the attained sizes fill the
middle term. No rank hypothesis on the reduced matrices is used. -/
theorem exactAt {r m n : Type} [Fintype r] [Fintype m] [Fintype n]
    {p : ℕ} [Fact p.Prime] {x : ι → ℤ}
    (D : Matrix r m (ZMod p)) (E : Matrix m n (ZMod p)) (hDE : D * E = 0)
    (U V : Minor ι) (hs : U.size + V.size = Fintype.card m)
    (a : Fin U.size → r) (b : Fin U.size → m)
    (c : Fin V.size → m) (d : Fin V.size → n)
    (hu : ∀ i j, D (a i) (b j) = (eval x (U.mat i j) : ZMod p))
    (hv : ∀ i j, E (c i) (d j) = (eval x (V.mat i j) : ZMod p))
    (hU : (eval x U.test : ZMod p) ≠ 0) (hV : (eval x V.test : ZMod p) ≠ 0) :
    D.rank = U.size ∧ E.rank = V.size ∧
    LinearMap.range E.mulVecLin = LinearMap.ker D.mulVecLin := by
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hDE
  have hr₁ := U.rank_lower x D a b hu hU
  have hr₂ := V.rank_lower x E c d hv hV
  refine ⟨by omega,by omega,Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [LinearMap.range_le_ker_iff,← Matrix.mulVecLin_mul,hDE,Matrix.mulVecLin_zero]
  · have h := D.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at h
    unfold Matrix.rank at hr hr₁ hr₂
    omega

#print axioms exactAt

#print axioms grid
#print axioms specialize
end WittABC.H16.Polar