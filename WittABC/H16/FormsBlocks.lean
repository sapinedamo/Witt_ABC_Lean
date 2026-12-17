import WittABC.H16.FormsApplication

/-! The unweighted decomposition in A.1, its finite weighted convolution
and its use in the asymmetric signed inequality. -/
noncomputable section
namespace WittABC.H16
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial
open WittABC.Generic Module Finset Real
set_option maxHeartbeats 1500000

theorem bracket_sum {ι : Type} (q : ℝ) (m : ℕ) (t : Finset ι) (f : ι → ℕ → ℝ) :
    bracket q m (fun l => ∑ i ∈ t, f i l) = ∑ i ∈ t, bracket q m (f i) := by
  unfold bracket
  simp only [← sum_sub_distrib, mul_sum]
  rw [sum_comm]

theorem bracket_jump (q x : ℝ) {k m : ℕ} (hk : k < m) :
    bracket q m (fun l => if k < l then x else 0) = q^k * x := by
  have he (l : ℕ) : q^l * ((if k < l+1 then x else 0) - (if k < l then x else 0)) =
      if l = k then q^k * x else 0 := by
    by_cases hl : l = k
    · subst l; simp
    · have he : k < l + 1 ↔ k < l := by omega
      simp [he,hl]
  unfold bracket
  simp_rw [he]
  rw [sum_ite_eq']
  simp [hk]

def joint (m n : ℕ) (u v : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ i ∈ range (m+1), ∑ j ∈ range (n+1),
    if i+j < l then (u (i+1)-u i)*(v (j+1)-v j) else 0

theorem joint_product (q : ℝ) (m n : ℕ) (u v : ℕ → ℝ) :
    bracket q (m+n+1) (joint m n u v) =
      bracket q (m+1) u * bracket q (n+1) v := by
  unfold joint
  rw [bracket_sum]
  conv_rhs => unfold bracket
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [bracket_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hl : i+j < m+n+1 := by simp only [mem_range] at *; omega
  rw [bracket_jump _ _ hl, pow_add]
  ring

variable {p s N : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

/-- Forms on the first vector alone, embedded in bivariate forms. -/
def univariate (p s k : ℕ) (K : Type) [Field K] : Submodule K (forms p s k K) :=
  zeros (fun m => (lcoeff K m).comp (forms p s k K).subtype)
    {m | Finsupp.weight (xWt p) m < (k:ℝ)}

/-- Kᵢ,ₖ, including the directional truncation at Pᵢ. -/
def powerBlock (p s N k : ℕ) [NeZero s] [Fact p.Prime] (K : Type) [Field K] (j : Fin 3) :
    Submodule K (forms p s k K) :=
  if (k:ℝ) < dir s N 0 j then ⊥ else univariate p s k K ⊓
    zeros (fun r : ℕ × (Fin 2 × Fin s →₀ ℕ) =>
      (lcoeff K r.2).comp ((powX p r.1).toLinearMap.comp (forms p s k K).subtype))
      {r | 2 ≤ r.1 ∧ Finsupp.weight xBase r.2 < test s N 0 j r.1}

def levelBlock (p s N : ℕ) [NeZero s] [Fact p.Prime] (K : Type) [Field K]
    (t : Option (Fin 3)) (k : ℕ) : ℕ → ℝ :=
  cumulative (filtration p s k K)
    (match t with
    | none => univariate p s k K
    | some j => powerBlock p s N k K j)

def jointLevels (p s N : ℕ) [NeZero s] [Fact p.Prime] (K : Type) [Field K]
    (t : Option (Fin 3)) (l : ℕ) : ℝ :=
  ∑ k ∈ range (N+1), joint (s*k) (s*(N-k)) (levelBlock p s N K (some 0) k)
    (levelBlock p s N K t (N-k)) l

def rawBlock (p s N : ℕ) [NeZero s] [Fact p.Prime] (K : Type) [Field K]
    (t : Option (Fin 3)) (k : ℕ) : ℝ :=
  bracket (exp (-1/bed s N)) (s*k+1) (levelBlock p s N K t k)

theorem jointLevels_eq (p s N : ℕ) [NeZero s] [Fact p.Prime] (K : Type) [Field K]
    (t : Option (Fin 3)) :
    bracket (exp (-1/bed s N)) (s*N+1) (jointLevels p s N K t) =
      ∑ k ∈ range (N+1), rawBlock p s N K (some 0) k * rawBlock p s N K t (N-k) := by
  unfold jointLevels
  rw [bracket_sum]
  apply sum_congr rfl
  intro k hk
  have hle : k ≤ N := Nat.le_of_lt_succ (mem_range.mp hk)
  have he : s*N+1 = s*k+s*(N-k)+1 := by rw [← mul_add,Nat.add_sub_of_le hle]
  rw [he]
  exact joint_product ..

/-- The exact unweighted identities needed from adapted bases and chart changes. -/
def adapted (Γ : Fin 3 → MatW p s K) (N : ℕ) (i : Fin 3) : Prop :=
  let F := filtration p s N K
  let A := oneChart Γ N i i
  cumulative F A = jointLevels p s N K none ∧
  cumulative F (A ⊓ oneChart Γ N i (i+1)) = jointLevels p s N K (some 1) ∧
  cumulative F (A ⊓ oneChart Γ N i (i+2)) = jointLevels p s N K (some 1)

/-- Signed sum in A.6 before dividing by B C². Blocks below P₀ vanish. -/
def lattice (p s N : ℕ) [NeZero s] [Fact p.Prime] (K : Type) [Field K] : ℝ :=
  ∑ k ∈ range (N+1), rawBlock p s N K (some 0) k *
    (2 * rawBlock p s N K (some 1) (N-k) - rawBlock p s N K none (N-k))

theorem signed_eq_lattice (Γ : Fin 3 → MatW p s K) (i : Fin 3) (h : adapted Γ N i) :
    signedH16 Γ N i = lattice p s N K := by
  obtain ⟨ha,hb,hc⟩ := h
  unfold signedH16 signedCount lattice
  rw [ha,hb,hc,jointLevels_eq,jointLevels_eq,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem estimated_of_lattice {D : ℕ} (Γ : Fin 3 → MatW p s K) (hs : 10^5 ≤ s)
    (hD : 3*s^6 ≤ D) (ha : ∀ i, adapted Γ (D/3) i)
    {x y z r : ℝ} (hx : 1.294900091 ≤ x) (hy : -0.041574926 ≤ y)
    (hz : z ≤ 1.253619191) (hr : 0.000300147 ≤ r)
    (h : x+y-z+r-0.0000045 ≤ lattice p s (D/3) K / normalizer p s (D/3)) :
    estimated Γ D := by
  have hb := bed_large hs (show s^6 ≤ D/3 by omega)
  have hp : 0 < normalizer p s (D/3) := normalizer_pos (by linarith)
  intro i
  rw [signed_eq_lattice Γ i (ha i)]
  exact (le_div_iff₀ hp).mp ((show (0.000001:ℝ) ≤ 0.000001621 by norm_num).trans
    (endpoints hx hy hz hr h))

#print axioms bracket_sum
#print axioms bracket_jump
#print axioms joint_product
#print axioms jointLevels_eq
#print axioms signed_eq_lattice
#print axioms estimated_of_lattice
end WittABC.H16
