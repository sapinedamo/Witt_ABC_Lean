import WittABC.TensorTransfer.PriceWidth

/-! Transport, sharpness in prop:stack-half. The identity, scalar-probe
example attains the exact lower bound for every positive slope. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC.Cost.StackBound
open scoped Classical

set_option maxHeartbeats 1400000

variable {K : Type} [Field K] (P : PlanePrice (trivAV K))
variable (D : Type) [Fintype D] [Nonempty D]

theorem diagonalPrice (p : Support.Placement) :
    value P id id (1 : Matrix D D K) p = Flat.width (fullSites (sites p)) * size D := by
  let L := placed p D D D D Unit
  let u := sites p
  let f : D → Shape D D D D Unit := fun i => ((i,i,i,i),())
  have hs : L.supp ⊆ fullSites u := by
    unfold L placed layout u fullSites
    repeat' first
    | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
    all_goals simp
  have hf : ∀ s ∈ fullSites u, ∀ i j, L.rel s (f i) (f j) → i = j := by
    intro s hs i j h
    simp only [fullSites,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact h.1.2.1 rfl
    · exact h.1.1 rfl
    · exact h.1.2.2.1 rfl
    · exact h.1.2.2.2 rfl
  have hd : carrier id id (1 : Matrix D D K) =
      ∑ i, fun x => if x = f i then (1 : K) else 0 := by
    funext ⟨⟨a,x,y,b⟩,r⟩
    rw [Finset.sum_apply,Finset.sum_eq_single x]
    · simp only [carrier, id_eq, Matrix.one_apply, f, Prod.mk.injEq]
      simp [ite_and]
      split_ifs <;> grind
    · intro j _ hj
      exact ite_eq_right (fun h => hj (congrArg (fun z => z.1.2.1) h).symm)
    · simp
  have h := P.val_label_soft (Finset.insert_nonempty ..) hs hf
  rw [← hd, soft_const, zero_add] at h
  unfold value FlexPrice.real size
  rw [Nat.card_eq_fintype_card]
  change (P.val L _).unbotD 0 = _
  rw [h]
  rfl

omit [Nonempty D] in
theorem diagonalBlock :
    Block (carrier id id (1 : Matrix D D K)) id id 1 (1 : Matrix Unit Unit K)
      (fun y _ => y) := by
  have hm : Balanced (id : D → D) :=
    ⟨Unit, inferInstance, inferInstance, (Equiv.prodUnique D Unit).symm, fun _ => rfl⟩
  exact carrierBlock hm hm rfl (leftInv ⟨1,Matrix.one_mul _⟩)

theorem halfSharp {a g t c : ℝ} (ha : 0 < a) (hg : 0 < g) (ht : 0 < t)
    (hD : 1 < Nat.card D) (hc : c < 1/2) :
    value P id id (1 : Matrix D D K) (Support.layout a g t) <
      ceiling a g t D D D Unit - c*((leg a t - a)*size D + (leg g t - g)*size D) -
        leg g t * Real.log ((Nat.card Unit : ℝ)/Nat.card Unit) := by
  have hs : 0 < size D := Real.log_pos (by exact_mod_cast hD)
  have h₁ : a < leg a t := Real.lt_sqrt_of_sq_lt (by linarith only [sq_pos_of_pos ht])
  have h₂ := (leg_excess hg t).1
  have hp := mul_pos (sub_pos.mpr hc) (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h₁) hs)
    (mul_nonneg h₂ hs.le))
  rw [diagonalPrice, (widthFormulas ha hg t).2.2,ceiling,show size Unit = 0 by simp [size]]
  simp only [Nat.card_unique, Nat.cast_one, one_div, inv_one, Real.log_one]
  linarith only [hp]

#print axioms diagonalPrice
#print axioms diagonalBlock
#print axioms halfSharp

end WittABC.StackPrice
