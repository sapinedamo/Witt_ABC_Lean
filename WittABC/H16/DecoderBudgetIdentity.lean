import WittABC.H16.DecoderBudgetFocus

/-!
# A visible obstruction with identity transport

Specialization of the variable-array argument from Transport §§9–13
to singleton masks and empty left and right words.
-/
noncomputable section
namespace WittABC.H16
open NumberField Real StackPrice TensorTransfer
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.HeightPrice (Menu)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open WittABC.Transport (primePool steps primePool_card prefix_contradiction clocks_at_height
  regime regime_correct scale_aux volumeScale mass workB)
open scoped Classical
local notation "up" => algebraMap (𝓞 ℚ) ℚ
set_option maxHeartbeats 1200000

theorem singleton_balanced : Balanced (id : Unit → Unit) := by
  let e : Unit ≃ Unit × Unit := {
    toFun := fun _ => ((),())
    invFun := fun _ => ()
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _ }
  exact ⟨Unit,inferInstance,inferInstance,e,fun _ => Subsingleton.elim _ _⟩

theorem identity_focus (u : WittABC.Triple)
    (h : u.rad ^ 42 ≤ u.c ^ 41) (hh : limit ≤ u.H) :
    let t := Upstream.ordered u
    let r := regime len
    let Λ := volumeScale len 2.754
    let N := steps r.mu (mass len 2.754)
    ∃ P : ColdPrice ℚ, ∃ z f, Menu P ∧ Recovery P ∧ StackLaw P ∧ ProbeWitness t z f ∧
      ∃ x : List (primePool t.H), 1 ≤ x.length ∧ ∃ hx : x.length < N,
        IsEmpty (ResidueData (n:=count) P r len Λ (id : Unit → Unit) (id : Unit → Unit)
          (fun _ _ => (1 : Matrix Unit Unit ℤ))
          ((tested t z) ∘ fillLabels N none some x) id ⟨x.length,hx⟩) := by
  intro t r Λ N
  obtain ⟨P,z,f,menu,recov,law,w,miss⟩ := visible_focus u h hh
  refine ⟨P,z,f,menu,recov,law,w,?_⟩
  let I : Matrix Unit Unit ℤ := 1
  let : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  let Rw : Fin count → List (Encoding.Move Unit) := fun _ => []
  let Lw : Scenario t.H → Fin N → Fin count → List (Encoding.Move Unit) := fun _ _ _ => []
  have hu : size Unit = 0 := by simp [size]
  obtain ⟨_,_,hg,hl,_⟩ := decoder_scale
  have hb : 0 ≤ workB len 2.754 := by
    linarith [(Transport.work_bounds (s:=len) (β:=2.754) (by have := len_ge; omega)
      (by norm_num)).2.1]
  have hδ : size Unit ≤ r.lambdaR * (r.gap*Λ) * workB len 2.754 := by
    rw [hu]
    exact mul_nonneg (mul_nonneg (by linarith : 0 ≤ (regime len).lambdaR)
      (by linarith : 0 ≤ (regime len).gap * volumeScale len 2.754)) hb
  have ht := t.H_pos
  have hr : 0 < heightRoot t := by unfold heightRoot; positivity
  have ho : ∀ p i, wordCost t Lw Rw (some p) i ≤ order t.H * heightRoot t^995 := by
    intro p i
    simp only [wordCost,Lw,Rw,List.map_nil,List.sum_nil,Finset.sum_const_zero,zero_add]
    positivity
  have hi : ∀ i, wordCost t Lw Rw none i ≤ charge t := by
    intro i
    simp only [wordCost,Lw,Rw,List.map_nil,List.sum_nil,Finset.sum_const_zero,zero_add]
    unfold charge
    positivity
  obtain ⟨x,hx,hxN,hmiss⟩ := miss (D:=Unit) (α:=Unit) (δ:=Unit) id id Rw Lw
    singleton_balanced singleton_balanced
    (hu.le.trans hb) hδ (hu.le.trans (pow_nonneg ht.le 3)) (fun _ _ _ => .nil) ho hi
  have he : listA t (transports t Lw Rw) x = fun _ _ => I := by
    funext i j
    change (1 : Matrix Unit Unit ℤ) * 1 = I
    rw [one_mul]
    ext a b
    cases a
    cases b
    simp [I]
  rw [he] at hmiss
  exact ⟨x,hx,hxN,hmiss⟩

#print axioms singleton_balanced
#print axioms identity_focus
end WittABC.H16
