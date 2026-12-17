import WittABC.TensorTransfer.T2Route
import WittABC.TensorTransfer.T2Masks

/-!
# The two test errors in a single carrier
Transport §12, common test. This proof uses the two cutoffs, the
retained chain-step terms and the finite sum rule with one price.
The per-pattern cost hypothesis is below the level of a test. It
is the output of Rectangle.route.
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

theorem fullTest (r : Design) (R : UpperPrice 𝕜)
    (A₀ L₀ M₀ Z₀ : Plane) {sites : Finset Plane} (hsite : sites.Nonempty)
    (hL : ((layout A₀ L₀ M₀ Z₀ : Layout Plane (Base × H)).prod
      (Layout.wire A₀ Z₀ (N B))).supp ⊆ sites)
    {s b B₀ a g₀ xD lb lv pc : ℝ}
    (hs : r.smin ≤ s) (hb : 0 < b) (hc : b/s^2 ≤ r.cap)
    (hB : 0 < B₀) (hy : 100 ≤ n*B₀)
    (ha : 0 ≤ a) (hl : lb ≤ lv)
    (hv : (1+a+g₀)*(n*lv-n*lb) ≤ r.volume*((0.318/s^2)^2*(n*B₀)))
    (h2 : log 2 ≤ 0.001*((0.318/s^2)^2*(n*B₀)))
    (hw : 0 ≤ Flat.width sites)
    (hsum : 4*Flat.width sites*n*log s ≤ 0.001*((0.318/s^2)^2*(n*B₀)))
    (hcard : (Fintype.card E : ℝ) ≤ s^3+2)
    (cost : Fin n → E → ℝ) (hcost : ∀ i j, B₀/(1.57*s^2) ≤ cost i j)
    (m : X → Z) (l : Y → W)
    (L : T → Fin n → Matrix Y J 𝕜) (U : Fin n → Matrix J X 𝕜)
    (f : Fin n → Z → Matrix V B 𝕜) (g : T → Fin n → W → Matrix V B 𝕜)
    (hub : Fin n → J → Matrix V B 𝕜) {proj : Matrix B V 𝕜}
    (hm : ∀ i z, proj * f i z = 1) (hp : ∀ t i w, proj * g t i w = 1)
    (hh : ∀ i j, proj * hub i j = 1)
    (S : T → A → Matrix H D 𝕜) (first : A)
    (hd : Decoder.HasDecode (1/b) S first proj g) (target : T)
    (steps : T → Fin n → Y → X → E → Matrix V B 𝕜)
    (hsteps : ∀ t i y x, pieces (L t i) (U i) (f i (m x))
        (g t i (l y)) (hub i) y x C = ∑ k, steps t i y x k)
    (P Q : T → A → Matrix H D 𝕜)
    (hP : ∀ t j, ∃ k, P t j = S t first - S t k)
    (hQ : ∀ t j, Q t j = 0 ∨ (t = target ∧ Q t j = S t first))
    (hterms : ∀ dec : Dec, ∀ G, (G = P ∨ G = Q) →
      ∀ q : ↥(kept n (r.d b n) (r.e b n) E),
      let p := r.pattern cost hcost q
      R.Cheap ((layout A₀ L₀ M₀ Z₀).prod (Layout.wire A₀ Z₀ (N B)))
        (stepTerm m l L U f g hub steps G dec q.val)
        (routed s a g₀ xD p.active n lb lv p.loss p.charge pc)) :
    HasTest R A₀ Z₀ (N B) (N V) (layout A₀ L₀ M₀ Z₀)
      (masked m l L U P) (masked m l L U Q)
      (pc + (1+a+g₀)*(n*lb) - r.saving*((0.318/s^2)^2*(n*B₀))) := by
  obtain ⟨dec, hdec⟩ := maskedTest (r.cutoff hb n) m l L U f g hub hm hp hh S first hd target
  refine ⟨feed f, readOut dec, feed_at A₀ L₀ M₀ Z₀ f, read_at A₀ L₀ M₀ Z₀ dec, ?_, ?_⟩
  · have h := hdec P 0 (by
      intro t j
      obtain ⟨k,hk⟩ := hP t j
      exact Or.inl ⟨k,hk,rfl⟩)
    have h0 : masked m l L U (0 : T → A → Matrix H D 𝕜) = 0 := by
      funext ⟨⟨α,x,⟨t,j,y,k⟩,δ⟩,h⟩
      simp [masked]
    have hwire : tmul (0 : Base × H → 𝕜) (wire (N B) 𝕜) = 0 := by
      funext x
      simp [tmul_apply]
    rw [h0,hwire,sub_zero,refineError m l L U f g hub steps hsteps] at h
    rw [h]
    exact r.signedError R _ _ hsite hL hs hb hc hB hy ha hl hv h2 hw hsum hcard cost hcost
      (hterms dec P (Or.inl rfl))
  · have h := hdec Q Q (by
      intro t j
      rcases hQ t j with hz | ⟨h₁,h₂⟩
      · exact Or.inl ⟨first, by rw [hz,sub_self], hz⟩
      · exact Or.inr ⟨h₁,h₂,h₂⟩)
    rw [refineError m l L U f g hub steps hsteps] at h
    rw [h]
    exact r.signedError R _ _ hsite hL hs hb hc hB hy ha hl hv h2 hw hsum hcard cost hcost
      (hterms dec Q (Or.inr rfl))

#print axioms fullTest
end WittABC.TensorTransfer.Masks
