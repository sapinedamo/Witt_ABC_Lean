import WittABC.TensorTransfer.PricePrefix
import WittABC.TensorTransfer.PriceWidth
import OAI.NumberTheory.ABC.Cost.MarkedTools
import OAI.NumberTheory.ABC.HeightPrice.Spec
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws

/-! Transport §13. A single local operation at M covers all marked
differences, including the zero alternative. Then apply the placewise
menu. This adapts ABC.Cost.MarkedResult to prefix lists with repetitions. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.HeightPrice (Menu)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Real
open scoped Classical

set_option maxHeartbeats 2200000

variable {O K L R C α δ D : Type} [CommRing O] [Field K] {n N : ℕ}
variable [Finite R] [Finite C] [Finite D] [Finite α] [Finite δ]
variable (P : ColdPrice K) (m : D → α) (o : D → δ) (A : Fin N → Fin n → Matrix D D ℤ)
variable (S : L → Fin 3 → Matrix R C O) (σ : Fin N → L) (i : Fin N)

theorem markedDifference (e : O →+* K) (a g t : ℝ) (l : Fin 3) (j : ℕ) :
    let J := arrayLayout a g t n N α D δ R C
    let M := sites (Support.layout a g t) 2
    let U := e ∘ integral m o A (differences S σ i.val)
    let U' := e ∘ integral m o A (differences S σ (i.val + 1))
    let T := fun l => e ∘ integral m o A (spike S σ i l)
    P.val (wave J M j) (markedTensor j U (T 0 - T l)) ≤ ↑((j : ℝ)*P.real J U') := by
  let tag (b : Bool) (k : Fin N) (c : Fin 3) : Fin 3 :=
    if b then (if k = i ∧ c = 0 then l else 0)
    else (if k.val < i.val then c else 0)
  have old (k : Fin N) (c : Fin 3) :
      differences S σ (i.val+1) k (tag false k c) = differences S σ i.val k c := by
    simp only [differences,tag,Bool.false_eq_true,↓reduceIte]
    by_cases h : k.val < i.val
    · rw [ite_eq_left (Nat.lt_succ_of_lt h), ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, sub_self, ite_self]
  have new (k : Fin N) (c : Fin 3) :
      differences S σ (i.val+1) k (tag true k c) = spike S σ i 0 k c - spike S σ i l k c := by
    by_cases h : k = i ∧ c = 0
    · rcases h with ⟨rfl,rfl⟩
      simp [differences,spike,tag]
    · simp [differences,spike,tag,h]
  intro J M U U' T
  apply markedTensor_price_le (f := fun
    (b, ((α,x,(k,c,y,d),δ),r)) => ((α,x,(k,tag b k c,y,d),δ),r))
  · rintro s ⟨b, ⟨_,_,m₁,_⟩,_⟩ ⟨b',⟨_,_,m₂,_⟩,_⟩ ⟨hb,⟨hα,hx,hm,hδ⟩,hr⟩
    refine ⟨⟨hα,hx,fun h => ?_,hδ⟩,hr⟩
    obtain rfl : b = b' := hb h
    obtain rfl : m₁ = m₂ := hm h
    rfl
  · rintro ⟨⟨α,x,⟨k,c,y,d⟩,δ⟩,r⟩
    simp only [U,U',Function.comp_apply,integral,array,old]
  · rintro ⟨⟨α,x,⟨k,c,y,d⟩,δ⟩,r⟩
    simp only [Pi.sub_apply,T,U',Function.comp_apply,integral,array,new]
    split
    · rw [Matrix.sub_apply,mul_sub,map_sub]
    · simp

variable [NumberField K]
local notation "emb" => algebraMap (𝓞 K) K

section
variable (S₀ : L → Fin 3 → Matrix R C (𝓞 K))

omit [Finite R] [Finite C] [Finite D] [Finite α] [Finite δ] in
theorem spikeAbv (v : Place K) (l : Fin 3) (b h : ℝ)
    (hA : ∀ y x : Fin n → D, v.abv (∏ j, (A i j (y j) (x j) : K)) ≤ exp b)
    (hp : ∀ r c, v.abv (emb (S₀ (σ i) l r c)) ≤ exp h)
    (x : Format n N α D δ R C) :
    v.abv ((emb ∘ integral m o A (spike S₀ σ i l)) x) ≤ exp (h+b) := by
  obtain ⟨⟨a,x,⟨k,w,y,c⟩,d⟩,r⟩ := x
  rw [integralMap]
  simp only [array]
  split
  · rw [Matrix.map_apply,spike]
    split
    · rename_i he
      obtain rfl := he.1
      rw [map_mul,add_comm,Real.exp_add]
      exact mul_le_mul (hA _ _) (hp _ _) (v.abv.nonneg _) (Real.exp_pos _).le
    · simpa using (Real.exp_pos (h+b)).le
  · simpa using (Real.exp_pos (h+b)).le

theorem markedMenu (menu : Menu P) (a g t : ℝ) (j : ℕ) {s h old : ℝ}
    (hs : 1 ≤ s) (hh : 0 < h) (hold : 0 ≤ old) (hsep : j*old ≤ (1/s)*h/4)
    (hsize : 16 + 8*log (Nat.card (Fin j × (Fin j → Format n N α D δ R C))) ≤ (1/s)*h)
    (hA : ∀ (v : Place K) (y x : Fin n → D),
      v.abv (∏ j, (A i j (y j) (x j) : K)) ≤ exp (Gauge.arch v ((1/s)*h/4)))
    (hU : ∀ (v : Place K) x,
      v.abv ((emb ∘ integral m o A (differences S₀ σ i.val)) x) ≤ exp (Gauge.arch v old))
    (hP : ∀ (v : Place K) r c,
      v.abv (emb (S₀ (σ i) 0 r c)) ≤ exp (Gauge.arch v (3*h)))
    (f : Place K → ℝ) (hf : Gauge.Light f) (hmean : Gauge.mean f ≤ -(1/s)*h)
    (hsmall : ∀ v : Place K, ∃ l, ∀ r c, v.abv (emb (S₀ (σ i) l r c)) ≤ exp (f v)) :
    let J := arrayLayout a g t n N α D δ R C
    let u := sites (Support.layout a g t)
    let U := emb ∘ integral m o A (differences S₀ σ i.val)
    let U' := emb ∘ integral m o A (differences S₀ σ (i.val + 1))
    let T := emb ∘ integral m o A (spike S₀ σ i 0)
    P.val (wave J (u 2) j) (markedTensor j U T) ≤
      ↑((j : ℝ)*P.real J U' + 300*s*(Flat.width (fullSites u)+1)) := by
  intro J u U U' T
  have hpos : 0 < 1/s := by
    have : 0 < s := by linarith
    positivity
  have hone : 1/s ≤ 1 := div_le_self (by norm_num) hs
  have hcost (v : Place K) (l : Fin 3) (b : ℝ)
      (hp : ∀ r c, v.abv (emb (S₀ (σ i) l r c)) ≤ exp b)
      (x : Fin j × (Fin j → Format n N α D δ R C)) :
      v.abv (markedTensor j U (emb ∘ integral m o A (spike S₀ σ i l)) x) ≤
        exp (b + Gauge.arch v ((1/s)*h/2)) := by
    refine (markedTensor_abv j (Gauge.arch_nonneg v hold) (hU v)
      (spikeAbv m o A σ i S₀ v l _ _ (hA v) hp) x).trans ?_
    rw [exp_le_exp, add_assoc, ← Gauge.arch_const_mul, ← Gauge.arch_add]
    exact add_le_add le_rfl (Gauge.arch_mono v (by linarith only [hsep]))
  rw [show 300*s*(Flat.width (fullSites u)+1) =
      (Flat.width (fullSites u)+1)*300/(1/s) by rw [div_eq_mul_inv,one_div,inv_inv]; ring]
  refine menu (h := h) (Finset.insert_nonempty ..)
    (wave_supp j (siteSupport a g t n N α D δ R C) (show u 2 ∈ fullSites u by simp [fullSites]))
    hpos hone ?_ ?_ (hf.add (Gauge.light_arch ((1/s)*h/2))) ?_ ?_ ?_
  · exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))) hsize
  · rw [le_div_iff₀ (by norm_num),mul_comm]
    exact le_trans (le_add_of_nonneg_left (by norm_num)) hsize
  · rw [Gauge.mean_add hf (Gauge.light_arch _),Gauge.mean_arch]
    linarith only [hmean]
  · intro v x
    refine (hcost v _ _ (hP v) x).trans ?_
    rw [exp_le_exp, ← Gauge.arch_add]
    exact Gauge.arch_mono v (by linarith only [hh,mul_le_mul_of_nonneg_right hone hh.le])
  · intro v
    obtain ⟨l,hl⟩ := hsmall v
    refine ⟨_,markedDifference P m o A S₀ σ i emb a g t l j,fun x => ?_⟩
    unfold T U
    rw [markedTensor_sub, sub_sub_cancel]
    exact hcost v l _ hl x

end

#print axioms markedDifference
#print axioms spikeAbv
#print axioms markedMenu

end WittABC.StackPrice
