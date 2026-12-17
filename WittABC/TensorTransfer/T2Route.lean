import WittABC.TensorTransfer.T2Rectangle
import WittABC.TensorTransfer.T2Factors
import WittABC.TensorTransfer.T2Refine
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

/-!
# Building the full restored cost from the two cuts
Transport, §§11–12. The mask wires are independent of the choice of
active slots. The inactive channels share one ambient wire.
-/
noncomputable section
namespace WittABC.TensorTransfer
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.Tensor
open Scene (pt)
open Real
set_option maxHeartbeats 2400000

namespace Rectangle

/-- The right mask and probe row travel along the same edge. -/
def outside (X Y V : Type) (σ : Scene) (a : ℝ) :=
  ((Layout.wire (pt (-a) 0) σ.L X).prod (Layout.wire σ.M σ.T Y)).prod
    (Layout.wire (pt (-a) 0) σ.T V)

def wires (X Y V F : Type) [Field F] :=
  tmul (tmul (wire X F) (wire Y F)) (wire V F)

variable {F J L M K X Y V I : Type} [Field F] [Fintype J] [Fintype L] [Fintype M]
    [Fintype K] [Finite X] [Finite Y] [Finite V] [Finite I]

theorem route (R : UpperPrice F) (σ : Scene) {a : ℝ} (ha : 0 ≤ a)
    {s : ℝ} (hs : 0 < s) (ht : σ.t = 0.318/s^2)
    {w : ℝ} {size : ℕ} (mid : R.HasMid w size) (hw : 2 ≤ w)
    (hn : Nat.card (J × L × M × K) ≤ size)
    {Z : J × L × M × K → F} {h n lb lv xD pc D U : ℝ}
    (hh : (hcut Z).rank ≤ exp (horizontal xD h lb D U))
    (hv : (vcut Z).rank ≤ exp (vertical s D U))
    (hb : log (Fintype.card J) = h*lb)
    (hk : log (Fintype.card K) = h*lv)
    (hi : log (Nat.card V) = (n-h)*lv)
    (hp : pc = dist (pt (-a) 0) σ.L * log (Nat.card X) + xD +
        dist σ.M σ.T * log (Nat.card Y))
    {out : Layout Plane I} {T : I → F}
    (hr : ((quad (pt (-a) 0) σ.L σ.M σ.T).prod (outside X Y V σ a)).Res
      (tmul Z (wires X Y V F)) out T) :
    R.Cheap out T (routed s a σ.g xD h n lb lv D U pc) := by
  have ht0 : 0 ≤ σ.t := by rw [ht]; positivity
  have hZ := shortened R σ ha ht0 mid hw hn hh hv
  have hW := ((R.wire (pt (-a) 0) σ.L X).tmul (R.wire σ.M σ.T Y)).tmul
    (R.wire (pt (-a) 0) σ.T V)
  have hd : dist (pt (-a) 0) σ.T = 1+a+σ.g := by
    rw [Scene.T, Scene.dist_pt, sub_self, pow_two (0 : ℝ), zero_mul, add_zero,
      show 1+σ.g - -a = 1+a+σ.g by ring]
    exact Real.sqrt_sq (by linarith only [ha, σ.gone])
  refine ((hZ.tmul hW).res hr).mono ?_
  rw [ht, hb, hk, hi, hp, hd]
  unfold routed
  exact le_of_eq (by ring)

#print axioms route
end Rectangle
open Finset
theorem cheapInt {F X : Type} [Field F] [Finite X] (R : UpperPrice F)
    {L : Layout Plane X} {T : X → F} {b : ℝ}
    (h : R.Cheap L T b) (z : ℤ) : R.Cheap L (z • T) b := by
  have h' := R.res' h (Layout.res_mul T (L.pure_const (z : F)))
  simpa [zsmul_eq_mul, mul_comm, Pi.smul_def] using h'

namespace Design
variable {n : ℕ} {E : Type} [Fintype E] (r : Design)

def pattern {s b B : ℝ} (cost : Fin n → E → ℝ)
    (hc : ∀ i j, B/(1.57*s^2) ≤ cost i j)
    (q : ↥(kept n (r.d b n) (r.e b n) E)) :
    r.Pattern n s b B where
  word := coarse q.val
  survives := (Finset.mem_filter.mp q.property).2
  step i := match q.val i with
    | some (some j) => cost i j
    | _ => 0
  cost i := by
    simp only [coarse, Function.comp_apply]
    generalize q.val i = k
    rcases k with _ | (_ | j)
    · simp [color]
    · simp [color]
    · exact fun _ => hc i j

theorem signedError {F X : Type} [Field F] [Finite X]
    (R : UpperPrice F) (L : Layout Plane X) (T : ChainWord n E → X → F)
    {sites : Finset Plane} (hsite : sites.Nonempty) (hL : L.supp ⊆ sites)
    {s b B a g xD lb lv pc : ℝ}
    (hs : r.smin ≤ s) (hb : 0 < b) (hc : b/s^2 ≤ r.cap)
    (hB : 0 < B) (hy : 100 ≤ n*B)
    (ha : 0 ≤ a) (hl : lb ≤ lv)
    (hv : (1+a+g)*(n*lv-n*lb) ≤ r.volume*((0.318/s^2)^2*(n*B)))
    (h2 : log 2 ≤ 0.001*((0.318/s^2)^2*(n*B)))
    (hw : 0 ≤ Flat.width sites)
    (hsum : 4*Flat.width sites*n*log s ≤ 0.001*((0.318/s^2)^2*(n*B)))
    (hcard : (Fintype.card E : ℝ) ≤ s^3+2)
    (cost : Fin n → E → ℝ) (hcost : ∀ i j, B/(1.57*s^2) ≤ cost i j)
    (h : ∀ q : ↥(kept n (r.d b n) (r.e b n) E),
      let p := r.pattern cost hcost q
      R.Cheap L (T q.val) (routed s a g xD p.active n lb lv p.loss p.charge pc)) :
    R.Cheap L (-(∑ q ∈ kept n (r.d b n) (r.e b n) E,
      coefficient (r.d b n) (r.e b n) (coarse q) • T q))
      (pc + (1+a+g)*(n*lb) - r.saving*((0.318/s^2)^2*(n*B))) := by
  let S := kept n (r.d b n) (r.e b n) E
  have hS : (Fintype.card ↥S : ℝ) ≤ (s^3+4)^n := by
    rw [Fintype.card_coe]
    have h1 : (S.card : ℝ) ≤ ((Fintype.card E : ℝ) + 2)^n := by
      exact_mod_cast kept_card n (r.d b n) (r.e b n) E
    exact h1.trans (pow_le_pow_left₀ (by positivity) (by linarith) n)
  let c := fun q : ChainWord n E => coefficient (r.d b n) (r.e b n) (coarse q)
  have h' := r.error_sum R L (fun q : ↥S => c q.val • T q.val)
    hsite hL hs hb hc hB hy ha hl hv h2 hw hsum hS
    (r.pattern cost hcost) (fun q => cheapInt R (h q) _)
  have h'' := cheapInt R h' (-1)
  rw [neg_one_zsmul] at h''
  rw [← Finset.sum_attach]
  exact h''

#print axioms signedError
end Design
#print axioms cheapInt
end WittABC.TensorTransfer
