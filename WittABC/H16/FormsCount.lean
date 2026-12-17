import WittABC.H16.FormsSpace
import WittABC.H16.FormsBracket

/-! The signed count at the actual chart kernels and the cyclic assembly.
The two estimates to establish by the analytic argument are kept separate. -/
noncomputable section
namespace WittABC.H16
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial
open WittABC.Generic Module Finset Real
set_option maxHeartbeats 1200000

def filtration (p s N : ℕ) (K : Type) [Field K] : ℕ → Submodule K (forms p s N K)
  | 0 => ⊥
  | l+1 => energySpace p s N K l

variable {p s N D : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

theorem filtration_mono (p s N : ℕ) (K : Type) [Field K] :
    Monotone (filtration p s N K) := by
  intro i j hij
  cases i with
  | zero => exact bot_le
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      intro x hx
      exact Deg.mono (show Deg (energy p) i x.val from hx)
        (by exact_mod_cast Nat.le_of_succ_le_succ hij : (i:ℝ) ≤ j)

omit [Fact p.Prime] [NeZero s] in
theorem filtration_full (p s N : ℕ) (K : Type) [Field K] :
    filtration p s N K (s*N+1) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  change Deg (energy p) ((s*N:ℕ):ℝ) x.val
  intro m hm
  have hw : ∀ i : Fin 2 × Fin s, energy p i ≤ ((s:ℝ) • wt p) i := by
    intro i
    simp only [energy,Pi.smul_apply,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.isLt.le)
      (by unfold wt; positivity)
  have h := weight_mono hw m
  rw [weight_smul, formsHomog x m hm] at h
  rw [Nat.cast_mul]
  exact h

def signedH16 (Γ : Fin 3 → MatW p s K) (N : ℕ) (i : Fin 3) :=
  signedCount (filtration p s N K) (oneChart Γ N i i)
    (oneChart Γ N i (i+1)) (oneChart Γ N i (i+2)) (exp (-1/bed s N)) (s*N+1)

def tailH16 (p s N : ℕ) (K : Type) [Field K] :=
  highCharge (filtration p s N K) (bed s N) (energyCap s N) (s*N+1)

theorem intermediate_of_count (Γ : Fin 3 → MatW p s K) (i : Fin 3)
    (hb : 0 < bed s N) (h : tailH16 p s N K < signedH16 Γ N i) :
    ∃ f, intermediate Γ N i f := by
  obtain ⟨l,hl,x,hn,h₀,h₁,h₂,hf⟩ := findLow (filtration p s N K)
    (oneChart Γ N i i) (oneChart Γ N i (i+1)) (oneChart Γ N i (i+2))
    rfl (filtration_mono ..) hb (s*N+1) (E := energyCap s N) h
  refine ⟨x.val,fun hz => hn (Subtype.ext hz),formsHomog x,
    Deg.mono (show Deg (energy p) l x.val from hf) hl, fun j => ?_⟩
  apply (oneChart_iff Γ i j x).mp
  have hj : j = i ∨ j = i+1 ∨ j = i+2 := by fin_cases i <;> fin_cases j <;> decide
  rcases hj with rfl|rfl|rfl
  · exact h₀
  · exact h₁
  · exact h₂

theorem initial_of_count (Γ : Fin 3 → MatW p s K)
    (hs : 10^5 ≤ s) (hD : 3*s^6 ≤ D)
    (h : ∀ i, tailH16 p s (D/3) K < signedH16 Γ (D/3) i) :
    ∃ F, initial Γ D F := by
  have hb := bed_large hs (show s^6 ≤ D/3 by omega)
  exact cyclicProduct Γ hs hD fun i => intermediate_of_count Γ i (by linarith) (h i)

/-- C of A.1, with one geometric factor for each positive slot. -/
def partition (p s : ℕ) (b : ℝ) : ℝ :=
  ∏ j : Fin s, if j.val = 0 then 1 else
    (1 - exp (-((j.val:ℝ)*(p:ℝ)^j.val)/b))⁻¹

def normalizer (p s N : ℕ) : ℝ := bed s N * partition p s (bed s N)^2

omit [NeZero s] in
theorem partition_pos {b : ℝ} (hb : 0 < b) : 0 < partition p s b := by
  have hp := (Fact.out (p := p.Prime)).pos
  refine prod_pos (fun j _ => ?_)
  split
  · exact zero_lt_one
  · rename_i hj
    have hj' := Nat.pos_of_ne_zero hj
    apply inv_pos.mpr
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hb

omit [NeZero s] in
theorem normalizer_pos (hb : 0 < bed s N) : 0 < normalizer p s N :=
  mul_pos hb (sq_pos_of_pos (partition_pos hb))

/-- Printed separate H16 endpoints. This implication checks the arithmetic
once the count comparison and integral enclosures have been proved. -/
theorem endpoints {x y z r w : ℝ}
    (hx : 1.294900091 ≤ x) (hy : -0.041574926 ≤ y)
    (hz : z ≤ 1.253619191) (hr : 0.000300147 ≤ r)
    (h : x+y-z+r-0.0000045 ≤ w) :
    0.000001621 ≤ w := by linarith

theorem initial_of_bounds (Γ : Fin 3 → MatW p s K)
    (hs : 10^5 ≤ s) (hD : 3*s^6 ≤ D)
    (ht : tailH16 p s (D/3) K ≤ 0.0000000001 * normalizer p s (D/3))
    (h : ∀ i, 0.000001 * normalizer p s (D/3) ≤ signedH16 Γ (D/3) i) :
    ∃ F, initial Γ D F := by
  have hb := bed_large hs (show s^6 ≤ D/3 by omega)
  have hp : 0 < normalizer p s (D/3) := normalizer_pos (by linarith)
  apply initial_of_count Γ hs hD
  intro i
  linarith only [ht,hp,h i]

#print axioms filtration_mono
#print axioms filtration_full
#print axioms intermediate_of_count
#print axioms initial_of_count
#print axioms partition_pos
#print axioms normalizer_pos
#print axioms endpoints
#print axioms initial_of_bounds
end WittABC.H16
