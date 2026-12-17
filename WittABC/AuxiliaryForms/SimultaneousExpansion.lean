import WittABC.AuxiliaryForms.SimultaneousReplace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Transport, thm:span-affine, Step 3. Project the span over the actual
OpenAI base onto each homogeneous component. The decomposition retains
the constant coefficient in x - a y and groups the remaining terms in
a multiple of x - a y with quotient in the same span.
-/
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Effective.Line MvPolynomial
noncomputable section
variable {K : Type*} [Field K] {s p : ℕ}

/-- Projection onto one slot-weight component. -/
def part (p : ℕ) (d : ℝ) : WP (Fin 2) s K →ₗ[K] WP (Fin 2) s K :=
  keep (fun m => Finsupp.weight (wt p) m = d)

theorem part_homog {D d : ℝ} {v : WP (Fin 2) s K} (hv : Homog (wt p) D v)
    (hn : part p d v ≠ 0) : d = D ∧ part p d v = v := by
  classical
  obtain ⟨m, hm⟩ := support_nonempty.mpr hn
  obtain ⟨h₁, h₂⟩ := mem_support_keep.mp hm
  have hd := h₂.symm.trans (hv m h₁)
  refine ⟨hd, ?_⟩
  ext k
  unfold part
  rw [coeff_keep]
  split
  · rfl
  · rename_i hk
    exact (notMem_support_iff.mp (fun h => hk ((hv k h).trans hd.symm))).symm

theorem part_X [NeZero s] (p : ℕ) (d : ℝ) (h : WP (Fin 2) s K) (i : Fin 2) :
    part p d (X (i, 0) * h) = X (i, 0) * part p (d-1) h := by
  have hx : Homog (wt p) 1 (X (i, 0) : WP (Fin 2) s K) := Homog.X (by simp [wt])
  have heq : (fun m : Fin 2 × Fin s →₀ ℕ => 1 + Finsupp.weight (wt p) m = d) =
      (fun m => Finsupp.weight (wt p) m = d-1) := by
    funext m
    apply propext
    constructor <;> intro h' <;> linarith
  unfold part
  rw [keepHomogMul hx (fun x => x = d), heq]

variable [NeZero s]

def overBase (V : Submodule K (WP (Fin 2) s K)) :
    Submodule (Span.base (Fin 2) s K) (WP (Fin 2) s K) :=
  Submodule.span (Span.base (Fin 2) s K) (V : Set (WP (Fin 2) s K))

variable {V : Submodule K (WP (Fin 2) s K)} {a : K} {D : ℝ} {f g : WP (Fin 2) s K}

theorem overBaseMul {b : WP (Fin 2) s K} (hb : b ∈ Span.base (Fin 2) s K)
    (hf : f ∈ overBase V) : b * f ∈ overBase V :=
  (overBase V).smul_mem (⟨b, hb⟩ : Span.base (Fin 2) s K) hf

theorem overBaseMem (hf : f ∈ V) : f ∈ overBase V := Submodule.subset_span hf

theorem overBaseY (hf : f ∈ V) (j : ℕ) : baseY s K ^ j * f ∈ overBase V :=
  overBaseMul ((Span.base (Fin 2) s K).pow_mem baseY_mem j) (overBaseMem hf)

/-- Each nonzero component has weight D + j and a representative y^j v
modulo the linear factor, with quotient still in the span. -/
def Resolves (p : ℕ) (a : K) (D : ℝ) (V : Submodule K (WP (Fin 2) s K))
    (h : WP (Fin 2) s K) : Prop :=
  ∀ d : ℝ, part p d h ≠ 0 →
    ∃ j : ℕ, d = D + j ∧ ∃ v ∈ V, ∃ u ∈ overBase V,
      part p d h = baseY s K ^ j * v + line s a * u

theorem Resolves.add (hf : Resolves p a D V f) (hg : Resolves p a D V g) :
    Resolves p a D V (f + g) := by
  intro d hn
  rw [map_add] at hn ⊢
  by_cases hx : part p d f = 0
  · rw [hx, zero_add] at hn ⊢
    exact hg d hn
  by_cases hy : part p d g = 0
  · rw [hy, add_zero] at hn ⊢
    exact hf d hn
  obtain ⟨j, hj, v, hv, u, hu, he⟩ := hf d hx
  obtain ⟨k, hk, w, hw, t, ht, he'⟩ := hg d hy
  have hjk : j = k := by exact_mod_cast add_left_cancel (hj.symm.trans hk)
  subst k
  refine ⟨j, hj, v+w, V.add_mem hv hw, u+t, (overBase V).add_mem hu ht, ?_⟩
  rw [he, he', mul_add, mul_add]
  ring

theorem Resolves.C_mul (hf : Resolves p a D V f) (c : K) :
    Resolves p a D V (C c * f) := by
  intro d hn
  rw [C_mul', map_smul] at hn ⊢
  obtain ⟨j, hj, v, hv, u, hu, he⟩ := hf d (fun h => hn (by rw [h, smul_zero]))
  refine ⟨j, hj, c • v, V.smul_mem c hv, C c * u, overBaseMul (baseC_mem c) hu, ?_⟩
  rw [he, smul_eq_C_mul, smul_eq_C_mul]
  ring

theorem Resolves.X_mul (hf : Resolves p a D V f) (i : Fin 2) :
    Resolves p a D V (X (i, 0) * f) := by
  intro d hn
  rw [part_X] at hn ⊢
  obtain ⟨j, hj, v, hv, u, hu, he⟩ := hf (d-1) (fun h => hn (by rw [h, mul_zero]))
  refine ⟨j+1, by push_cast; linarith, ?_⟩
  rw [he, pow_succ]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · refine ⟨a • v, V.smul_mem a hv, baseY s K ^ j * v + baseX s K * u,
      (overBase V).add_mem (overBaseY hv j) (overBaseMul baseX_mem hu), ?_⟩
    rw [smul_eq_C_mul]
    unfold line baseX
    ring
  · refine ⟨v, hv, baseY s K * u, overBaseMul baseY_mem hu, ?_⟩
    unfold baseY
    ring

theorem Resolves.base_mul (hf : Resolves p a D V f)
    (b : MvPolynomial (Fin 2) K) :
    Resolves p a D V (rename (fun i => (i, (0 : Fin s))) b * f) := by
  induction b using MvPolynomial.induction_on with
  | C c => rw [rename_C]; exact hf.C_mul c
  | add b c hb hc =>
    rw [map_add, add_mul]
    exact hb.add hc
  | mul_X b i hb =>
    rw [map_mul, rename_X, mul_comm _ (X _), mul_assoc]
    exact hb.X_mul i

theorem resolveSpan (p : ℕ) (a : K) (D : ℝ) (hV : ∀ v ∈ V, Homog (wt p) D v)
    (hf : f ∈ overBase V) : Resolves p a D V f := by
  unfold overBase at hf
  induction hf using Submodule.span_induction with
  | mem v hv =>
    intro d hn
    obtain ⟨hd, he⟩ := part_homog (hV v hv) hn
    exact ⟨0, by simp [hd], v, hv, 0, (overBase V).zero_mem, by simp [he]⟩
  | zero => intro d h; exact (h (map_zero _)).elim
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul b h _ hh =>
    obtain ⟨c, hc⟩ := b.property
    change rename (fun i => (i, (0 : Fin s))) c = b.val at hc
    change Resolves p a D V (b.val * h)
    rw [← hc]
    exact hh.base_mul c

#print axioms part_homog
#print axioms part_X
#print axioms overBaseMul
#print axioms overBaseMem
#print axioms overBaseY
#print axioms Resolves.add
#print axioms Resolves.C_mul
#print axioms Resolves.X_mul
#print axioms Resolves.base_mul
#print axioms resolveSpan
end
end WittABC.Generic
