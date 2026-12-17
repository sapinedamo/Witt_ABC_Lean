import WittABC.TensorTransfer.T2Full

/-!
# The local contraction with an extra inactive wire
Transport §12. Adapted from OpenAI ABC/Cost/RestoreRoute.lean at
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0,
Vendor/OpenAI/LICENSE). The inactive wire is formed at the input.
-/
noncomputable section
namespace WittABC.TensorTransfer.Rectangle
open Matrix OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ABC.Cost
open scoped Kronecker Classical

set_option Elab.async false
set_option maxHeartbeats 600000

variable {𝕜 B V H X Y J D Z W A T K I : Type} [Field 𝕜]
    [Fintype V] [Fintype H] [Fintype I] [Finite X] [Finite Y] [Finite Z]
    [Finite W] [Finite T] [Finite J] [Finite K]

variable (m : X → Z) (l : Y → W)
    (R : J × X × (T × Y) × K → 𝕜)
    (P : T → A → Matrix H D 𝕜) (dec : W → Matrix (B × H) (V × H) 𝕜)
    (pa : B → J) (va : V → K) (vi : V → I) (input : Z → B → I → 𝕜)

local notation "Base" => Z × X × (T × A × Y × D) × W

def via : ((Base) × H) × B × B → 𝕜
  | (((α,x,(t,j,y,k),δ),r),p,q) =>
    if α = m x ∧ δ = l y then
      (dec δ * ((Matrix.of fun v p => R (pa p,x,(t,y),va v) *
        input α p (vi v)) ⊗ₖ P t j)) (q,r) (p,k)
    else 0

theorem via_res (σ : Scene) (a : ℝ) :
    ((quad (Scene.pt (-a) 0) σ.L σ.M σ.T).prod
      (outside Z (W × H) I σ a)).Res (tmul R (wires Z (W × H) I 𝕜))
      (((quad (Scene.pt (-a) 0) σ.L σ.M σ.T).prod (Layout.atom σ.T H)).prod
        (Layout.wire (Scene.pt (-a) 0) σ.T B))
      (via m l R P dec pa va vi input) := by
  let A₀ := Scene.pt (-a) 0
  let aux := ((((quad A₀ σ.L σ.M σ.T : Layout Plane (Base)).prod (.atom σ.T H)).prod
    (Layout.wire A₀ σ.T B)).prod
    ((Layout.atom σ.T (V × H)).prod ((Layout.atom σ.M H).prod (Layout.atom A₀ I))))
  let pull : ((((Base) × H) × B × B) × (V × H) × H × I) →
      (J × X × (T × Y) × K) × ((Z × Z) × ((W × H) × (W × H))) × (I × I) :=
    fun ((((α,x,(t,_,y,_),δ),_),p,_),(v,r),u,z) =>
      ((pa p,x,(t,y),va v), ((α,m x),((l y,u),(δ,r))), (z,vi v))
  have hpull : aux.Local
      ((quad A₀ σ.L σ.M σ.T).prod (outside Z (W × H) I σ a)) pull := by
    rintro s _ _ ⟨⟨⟨⟨hα,hx,hy,hδ⟩,_⟩,hp,_⟩,hvr,hu,hz⟩
    exact ⟨⟨fun h => congrArg pa (hp h), hx,
      fun h => congrArg (fun z => (z.1,z.2.2.1)) (hy h),
      fun h => congrArg (fun z : V × H => va z.1) (hvr h)⟩,
      ⟨⟨hα,fun h => congrArg m (hx h)⟩,
        fun h => Prod.ext (congrArg (fun z => l z.2.2.1) (hy h)) (hu h),
        fun h => Prod.ext (hδ h) (congrArg (fun z : V × H => z.2) (hvr h))⟩,
      hz, fun h => congrArg (fun z : V × H => vi z.1) (hvr h)⟩
  have decoder : aux.At σ.T
      (fun z => dec z.1.1.1.2.2.2 (z.1.2.2,z.1.1.2) z.2.1) := by
    rintro _ _ ⟨⟨⟨⟨_,_,_,hδ⟩,hr⟩,_,hq⟩,hvr,_⟩
    dsimp only
    rw [hδ rfl,hr rfl,hq rfl,hvr rfl]
  have probe : aux.At σ.M
      (fun z => let w := z.1.1.1.2.2.1; P w.1 w.2.1 z.2.2.1 w.2.2.2) := by
    rintro _ _ ⟨⟨⟨⟨_,_,hy,_⟩,_⟩,_⟩,_,hu,_⟩
    dsimp only
    rw [hy rfl,hu rfl]
  have localInput : aux.At A₀
      (fun z => input z.1.1.1.1 z.1.2.1 z.2.2.2) := by
    rintro _ _ ⟨⟨⟨⟨hα,_⟩,_⟩,hp,_⟩,_,_,hz⟩
    dsimp only
    rw [hα rfl,hp rfl,hz rfl]
  refine Eq.mp (congrArg _ ?_)
    (Layout.res_pull_contract _ hpull (localInput.pure.mul (decoder.pure.mul probe.pure)))
  funext ⟨⟨⟨α,x,⟨t,j,y,k⟩,δ⟩,r⟩,p,p'⟩
  rw [Fintype.sum_prod_type]
  simp only [pull, wires, tmul_apply, wire, via]
  by_cases ha : α = m x
  · by_cases he : l y = δ
    · rw [ite_eq_left ⟨ha,he.symm⟩, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun vt _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [Prod.mk.injEq, he, true_and, ite_eq_left ha]
      rw [Finset.sum_eq_single_of_mem vt.2 (Finset.mem_univ _) (by
        intro u _ hne
        simp [hne])]
      rw [Finset.sum_eq_single_of_mem (vi vt.1) (Finset.mem_univ _) (by
        intro z _ hne
        simp [hne])]
      simp only [ite_true, mul_one, kroneckerMap_apply, Matrix.of_apply]
      ring
    · simp [he,Ne.symm he]
  · simp [ha]

#print axioms via_res
end WittABC.TensorTransfer.Rectangle

/-!
# Restoring the inactive channels by a local restriction
Transport §12. Adapted from the routing argument in OpenAI
ABC/Cost/RestoreRoute.lean, 0a7d702ba75db81ba09de7600adeefcd637588c1
(Apache-2.0, Vendor/OpenAI/LICENSE). Here the rectangle receives
only the active packet indices. On all other channels A forms the
section locally and sends the ambient index directly to Z.
-/
noncomputable section
namespace WittABC.TensorTransfer.Masks
open Letter Matrix Finset
open OAI.NumberTheory.Transcendence.MatrixApprox OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor
open scoped Kronecker Classical

set_option maxHeartbeats 300000

variable {𝕜 B V H X Y J D Z W A T E : Type} [Field 𝕜] {n : ℕ}
    [Fintype V] [Fintype H] [Fintype B] [Fintype D] [Fintype J]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype T] [Fintype A]

local notation "N " t:max => (Fin n → t)
local notation "Tag" => T × A × N Y × D
local notation "Base" => (N Z × N X × (Tag) × N W)
local notation "Dec" => (N W → Matrix (N B × H) (N V × H) 𝕜)

variable (m : X → Z) (l : Y → W)
    (L : T → Fin n → Matrix Y J 𝕜) (U : Fin n → Matrix J X 𝕜)
    (f : Fin n → Z → Matrix V B 𝕜) (g : T → Fin n → W → Matrix V B 𝕜)
    (hub : Fin n → J → Matrix V B 𝕜)
    (steps : T → Fin n → Y → X → E → Matrix V B 𝕜)
    (P : T → A → Matrix H D 𝕜) (q : ChainWord n E)

abbrev active (q : ChainWord n E) := exceptional (coarse q)

def reduced : (↥(active q) → B) × N X × (T × N Y) × (↥(active q) → V) → 𝕜
  | (p,x,(t,y),v) => ∏ i,
    if h : i ∈ active q then
      refined (pieces (L t i) (U i) (f i (m (x i))) (g t i (l (y i)))
        (hub i) (y i) (x i)) (steps t i (y i) (x i)) (q i)
          (v ⟨i,h⟩) (p ⟨i,h⟩)
    else (L t i * U i) (y i) (x i)

def idleFeed (α : N Z) (p : N B) (v : (↥((active q)ᶜ) → V)) : 𝕜 :=
  ∏ i, if h : i ∈ active q then 1 else
    f i (α i) (v ⟨i,Finset.mem_compl.mpr h⟩) (p i)

omit [Fintype V] [Fintype B] [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype W] [Fintype T] in
theorem slice (t : T) (y : N Y) (x : N X) (v : N V) (p : N B) :
    reduced m l L U f g hub steps q ((fun i => p i),x,(t,y),fun i => v i) *
      idleFeed f q (m ∘ x) p (fun i => v i) =
    piKronecker (fun i => refined (pieces (L t i) (U i) (f i (m (x i)))
      (g t i (l (y i))) (hub i) (y i) (x i)) (steps t i (y i) (x i)) (q i)) v p := by
  rw [reduced, idleFeed, piKronecker_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ active q
  · rw [dite_eq_left h,dite_eq_left h,mul_one]
  · rw [dite_eq_right h,dite_eq_right h]
    have hz : color (q i) = 0 := by
      by_contra hne
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hq : q i = none := by
      cases hq : q i with
      | none => rfl
      | some j => cases j <;> simp [hq, color] at hz
    rw [hq]
    rfl

#print axioms slice

omit [Fintype A] [Fintype D] in
theorem restrict_step (readMap : Dec) (q₀ : ChainWord n E) (σ : Scene) (a : ℝ) :
    ((Rectangle.quad (Scene.pt (-a) 0) σ.L σ.M σ.T).prod
      (Rectangle.outside (N Z) (N W × H) (↥((active q₀)ᶜ) → V) σ a)).Res
      (tmul (reduced m l L U f g hub steps q₀)
        (Rectangle.wires (N Z) (N W × H) (↥((active q₀)ᶜ) → V) 𝕜))
      ((layout (Scene.pt (-a) 0) σ.L σ.M σ.T).prod
        (Layout.wire (Scene.pt (-a) 0) σ.T (N B)))
      (stepTerm m l L U f g hub steps P readMap q₀) := by
  let pa : (N B) → (↥(active q₀) → B) := fun p i => p i
  let va : (N V) → (↥(active q₀) → V) := fun v i => v i
  let vi : (N V) → (↥((active q₀)ᶜ) → V) := fun v i => v i
  have h := Rectangle.via_res (fun x : N X => m ∘ x) (fun y : N Y => l ∘ y)
    (reduced m l L U f g hub steps q₀) P readMap pa va vi (idleFeed f q₀) σ a
  have he : Rectangle.via (fun x : N X => m ∘ x) (fun y : N Y => l ∘ y)
      (reduced m l L U f g hub steps q₀) P readMap pa va vi (idleFeed f q₀) =
      stepTerm m l L U f g hub steps P readMap q₀ := by
    funext ⟨⟨⟨α,x,⟨t,j,y,k⟩,δ⟩,r⟩,p,p'⟩
    rw [Rectangle.via,stepTerm]
    by_cases h : α = m ∘ x ∧ δ = l ∘ y
    · obtain ⟨rfl,rfl⟩ := h
      rw [ite_eq_left ⟨rfl,rfl⟩,ite_eq_left ⟨rfl,rfl⟩]
      have hm : (Matrix.of fun v p =>
          reduced m l L U f g hub steps q₀ (pa p,x,(t,y),va v) *
          idleFeed f q₀ (m ∘ x) p (vi v)) =
          piKronecker (fun i => refined (pieces (L t i) (U i) (f i (m (x i)))
            (g t i (l (y i))) (hub i) (y i) (x i)) (steps t i (y i) (x i)) (q₀ i)) := by
        ext v p
        exact slice m l L U f g hub steps q₀ t y x v p
      rw [hm]
      rfl
    · rw [ite_eq_right h,ite_eq_right h]
  rw [he] at h
  exact h

#print axioms restrict_step

open Real

/-- A per-pattern cost certificate. The two rank estimates apply to
one reduced rectangle, independent of the mask and decoder kernels. -/
theorem termBound (readMap : Dec) (q₀ : ChainWord n E) (R : UpperPrice 𝕜) (σ : Scene) {a : ℝ} (ha : 0 ≤ a)
    {s : ℝ} (hs : 0 < s) (ht : σ.t = 0.318/s^2)
    {w : ℝ} {size : ℕ} (mid : R.HasMid w size) (hw : 2 ≤ w)
    (hn : Nat.card ((↥(active q₀) → B) × N X × (T × N Y) × (↥(active q₀) → V)) ≤ size)
    {lb lv xD pc D₀ U₀ : ℝ}
    (hh : (hcut (reduced m l L U f g hub steps q₀)).rank ≤
      exp (horizontal xD (active q₀).card lb D₀ U₀))
    (hv : (vcut (reduced m l L U f g hub steps q₀)).rank ≤ exp (vertical s D₀ U₀))
    (hb : lb = log (Fintype.card B)) (hk : lv = log (Fintype.card V))
    (hp : pc = dist (Scene.pt (-a) 0) σ.L * log (Nat.card (N Z)) + xD +
        dist σ.M σ.T * log (Nat.card (N W × H))) :
    R.Cheap ((layout (Scene.pt (-a) 0) σ.L σ.M σ.T).prod
      (Layout.wire (Scene.pt (-a) 0) σ.T (N B)))
      (stepTerm m l L U f g hub steps P readMap q₀)
      (routed s a σ.g xD (active q₀).card n lb lv D₀ U₀ pc) := by
  have hb' : log (Fintype.card ((↥(active q₀) → B))) = (active q₀).card * lb := by
    rw [hb, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, log_pow]
  have hk' : log (Fintype.card ((↥(active q₀) → V))) = (active q₀).card * lv := by
    rw [hk, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, log_pow]
  have hi : log (Nat.card (↥((active q₀)ᶜ) → V)) = ((n : ℝ)-(active q₀).card) * lv := by
    rw [hk, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe,
      Nat.cast_pow, log_pow, card_compl, Nat.cast_sub (Finset.card_le_univ _), Fintype.card_fin]
  exact Rectangle.route R σ ha hs ht mid hw hn hh hv hb' hk' hi hp
    (restrict_step m l L U f g hub steps P readMap q₀ σ a)

#print axioms termBound


end WittABC.TensorTransfer.Masks

/-!
# The activation test from packet dimensions and cut ranks
Transport §§11–12. The primitive hypotheses are the common decoder,
the section data, the chain factorization, the two ranks of each
reduced packet, the midpoint rule and quantitative parameter bounds.
-/
noncomputable section
namespace WittABC.TensorTransfer.Masks
open Letter Matrix Finset Real
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
set_option maxHeartbeats 3800000

variable {𝕜 B V H X Y J D Z W A T E : Type} [Field 𝕜] {n : ℕ}
    [Fintype V] [Fintype H] [Fintype B] [Fintype D] [Fintype J]
    [DecidableEq B] [DecidableEq D] [Fintype E]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] [Fintype T] [Fintype A]

local notation "N " t:max => (Fin n → t)
local notation "Tag" => T × A × N Y × D
local notation "Base" => (N Z × N X × (Tag) × N W)
local notation "Dec" => (N W → Matrix (N B × H) (N V × H) 𝕜)


theorem testFromCuts (r : Design) (R : UpperPrice 𝕜)
    (σ : Scene) {a : ℝ} {sites : Finset Plane} (hsite : sites.Nonempty)
    (hL : ((layout (Scene.pt (-a) 0) σ.L σ.M σ.T : Layout Plane (Base × H)).prod
      (Layout.wire (Scene.pt (-a) 0) σ.T (N B))).supp ⊆ sites)
    {s b B₀ xD lb lv pc Λ : ℝ}
    (hs : r.smin ≤ s) (hb : 0 < b) (hc : b/s^2 ≤ r.cap)
    (hB : 0 < B₀) (hy : 100 ≤ n*B₀) (hn : 1 ≤ n)
    (hB' : B₀ = r.cB * Λ * s^6 * log s)
    (hΛ : s^3 ≤ Λ) (ht : σ.t = 0.318/s^2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hg : σ.g = r.gap * Λ)
    (hl : lb ≤ lv) (hlb : lb = log (Fintype.card B))
    (hlv : lv = log (Fintype.card V))
    (hvol : n*lv - n*lb ≤ r.cv*n*s^2*log s)
    (hw : 0 ≤ Flat.width sites) (hw' : Flat.width sites ≤ σ.g + 3)
    (hpc : pc = dist (Scene.pt (-a) 0) σ.L * log (Nat.card (N Z)) + xD +
        dist σ.M σ.T * log (Nat.card (N W × H)))
    (hcard : (Fintype.card E : ℝ) ≤ s^3+2)
    (cost : Fin n → E → ℝ) (hcost : ∀ i j, B₀/(1.57*s^2) ≤ cost i j)
    (m : X → Z) (l : Y → W)
    (L : T → Fin n → Matrix Y J 𝕜) (U : Fin n → Matrix J X 𝕜)
    (f : Fin n → Z → Matrix V B 𝕜) (g : T → Fin n → W → Matrix V B 𝕜)
    (hub : Fin n → J → Matrix V B 𝕜) {proj : Matrix B V 𝕜}
    (hm : ∀ i z, proj * f i z = 1) (hp : ∀ t i w, proj * g t i w = 1)
    (hh : ∀ i j, proj * hub i j = 1)
    (S : T → A → Matrix H D 𝕜) (first : A)
    (hdDecoder : Decoder.HasDecode (1/b) S first proj g) (target : T)
    (steps : T → Fin n → Y → X → E → Matrix V B 𝕜)
    (hsteps : ∀ t i y x, pieces (L t i) (U i) (f i (m x))
        (g t i (l y)) (hub i) y x C = ∑ k, steps t i y x k)
    (P Q : T → A → Matrix H D 𝕜)
    (hP : ∀ t j, ∃ k, P t j = S t first - S t k)
    (hQ : ∀ t j, Q t j = 0 ∨ (t = target ∧ Q t j = S t first))
    {w : ℝ} {size : ℕ} (mid : R.HasMid w size) (hw₂ : 2 ≤ w)
    (hcuts : ∀ q : ↥(kept n (r.d b n) (r.e b n) E),
      let p := r.pattern cost hcost q
      let Z' := reduced m l L U f g hub steps q.val
      Nat.card ((↥(active q.val) → B) × N X × (T × N Y) × (↥(active q.val) → V)) ≤ size ∧
      (hcut Z').rank ≤ exp (horizontal xD p.active lb p.loss p.charge) ∧
      (vcut Z').rank ≤ exp (vertical s p.loss p.charge)) :
    HasTest R (Scene.pt (-a) 0) σ.T (N B) (N V) (layout (Scene.pt (-a) 0) σ.L σ.M σ.T)
      (masked m l L U P) (masked m l L U Q)
      (pc + dist (Scene.pt (-a) 0) σ.T * log (Nat.card (N B)) -
        r.saving*((0.318/s^2)^2*(n*B₀))) := by
  have hg₁ := σ.gone
  have hd : dist (Scene.pt (-a) 0) σ.T = 1+a+σ.g := by
    rw [Scene.T, Scene.dist_pt, sub_self, pow_two (0 : ℝ), zero_mul, add_zero,
      show 1+σ.g - -a = 1+a+σ.g by ring]
    exact Real.sqrt_sq (by linarith only [ha,hg₁])
  have hbp : log (Nat.card (N B)) = n*lb := by
    rw [hlb,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow]
  rw [hd,hbp]
  have h := r.overhead (n := (n:ℝ)) (R := 1+a+σ.g) hs hΛ (by exact_mod_cast hn)
      (by linarith) (by linarith) hw (by linarith) hvol
  rw [← hB'] at h
  refine fullTest r R _ _ _ _ hsite hL (xD := xD) hs hb hc hB hy ha hl
    h.1.le h.2.2.2.le hw h.2.1.le hcard cost hcost m l L U f g hub hm hp hh
    S first hdDecoder target steps hsteps P Q hP hQ ?_
  intro dec G _ q
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsmin⟩ := r.positive
  obtain ⟨hsize,hh',hv'⟩ := hcuts q
  exact termBound m l L U f g hub steps G dec q.val R σ ha
    (by linarith) ht mid hw₂ hsize hh' hv' hlb hlv hpc

#print axioms testFromCuts
end WittABC.TensorTransfer.Masks
