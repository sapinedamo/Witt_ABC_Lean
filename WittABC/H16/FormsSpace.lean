import WittABC.H16.FormsProduct
import WittABC.RankBounds.Three
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! H16. Actual finite linear equations in each of the three charts.
Power exponents range over all naturals at least two, including multiples of p.
The reduction to finite constraints is existential. -/
noncomputable section
namespace WittABC.H16
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial
open WittABC.Generic Module

set_option maxHeartbeats 1000000

section Algebra
variable {E ι K : Type} [Field K] [AddCommGroup E] [Module K E]

def zeros (f : ι → E →ₗ[K] K) (S : Set ι) : Submodule K E where
  carrier := {x | ∀ i ∈ S, f i x = 0}
  zero_mem' := fun i _ => map_zero _
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add, hx i hi, hy i hi, zero_add]
  smul_mem' := by
    intro a x hx i hi
    rw [map_smul, hx i hi, smul_zero]

theorem finiteRows [FiniteDimensional K E] (f : ι → E →ₗ[K] K) :
    ∃ T : Finset ι, zeros f (T : Set ι) = zeros f Set.univ := by
  classical
  have h : ∃ d : ℕ, ∃ T : Finset ι, finrank K (zeros f (T : Set ι)) = d :=
    ⟨_,∅,rfl⟩
  obtain ⟨T,he⟩ := Nat.find_spec h
  refine ⟨T,le_antisymm ?_ (fun _ hx i _ => hx i trivial)⟩
  intro x hx i _
  have hl : zeros f (↑(insert i T) : Set ι) ≤ zeros f (T : Set ι) :=
    fun _ hz j hj => hz j (Finset.mem_insert_of_mem hj)
  have hle : finrank K (zeros f (T : Set ι)) ≤ finrank K (zeros f (↑(insert i T) : Set ι)) :=
    he.trans_le (Nat.find_min' h ⟨_,rfl⟩)
  have hx' : x ∈ zeros f (↑(insert i T) : Set ι) := by
    rw [Submodule.eq_of_le_of_finrank_le hl hle]
    exact hx
  exact hx' i (Finset.mem_insert_self ..)

end Algebra

variable {p s N : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

def forms (p s N : ℕ) (K : Type) [Field K] : Submodule K (WP (Fin 2) s K) :=
  weightedHomogeneousSubmodule K (fun i : Fin 2 × Fin s => p^i.2.val) N

instance formsFinite : FiniteDimensional K (forms p s N K) := by
  apply Module.Finite.iff_fg.mpr
  exact weightedHomogeneousSubmodule_fg K _
    (fun _ => pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero) N

omit [Fact p.Prime] [NeZero s] in
theorem formsHomog (x : forms p s N K) : Homog (wt p) N x.val := by
  intro m hm
  rw [← slotWeight_cast]
  have h : slotWeight p m = N := x.property (mem_support_iff.mp hm)
  rw [h]

def energySpace (p s N : ℕ) (K : Type) [Field K] (l : ℝ) :
    Submodule K (forms p s N K) where
  carrier := {x | Deg (energy p) l x.val}
  zero_mem' := Deg.zero
  add_mem' := fun hx hy => Deg.add hx hy
  smul_mem' := fun a _ hx => Deg.smul hx a

/-- The values 0 and 1 both denote the directional test. All remaining
indices denote the corresponding pure power test. -/
def substitution (Γ : MatW p s K) (n : ℕ) : WP (Fin 2) s K →ₐ[K] WP (Fin 2) s K :=
  if 2 ≤ n then (powX p n).comp (pull Γ) else pull Γ

def threshold (s N : ℕ) (i j : Fin 3) (n : ℕ) : ℝ :=
  if 2 ≤ n then test s N i j n else dir s N i j

def testedWeight (p : ℕ) (n : ℕ) : Fin 2 × Fin s → ℝ :=
  if 2 ≤ n then xBase else xWt p

def Row (p s N : ℕ) [NeZero s] (i j : Fin 3) :=
  {a : ℕ × (Fin 2 × Fin s →₀ ℕ) //
    Finsupp.weight (testedWeight p a.1) a.2 < threshold s N i j a.1}

def equation (Γ : Fin 3 → MatW p s K) (N : ℕ) (i j : Fin 3)
    (r : Row p s N i j) : forms p s N K →ₗ[K] K :=
  (lcoeff K r.val.2).comp (((substitution (Γ j) r.val.1).toLinearMap).comp
    (forms p s N K).subtype)

def oneChart (Γ : Fin 3 → MatW p s K) (N : ℕ) (i j : Fin 3) :
    Submodule K (forms p s N K) := zeros (equation Γ N i j) Set.univ

theorem finiteSystem (Γ : Fin 3 → MatW p s K) (N : ℕ) (i j : Fin 3) :
    ∃ T : Finset (Row p s N i j), zeros (equation Γ N i j) (T : Set _) = oneChart Γ N i j :=
  finiteRows _

theorem oneChart_iff (Γ : Fin 3 → MatW p s K) (i j : Fin 3) (x : forms p s N K) :
    x ∈ oneChart Γ N i j ↔
    Low (xWt p) (dir s N i j) (pull (Γ j) x.val) ∧
      ∀ n : ℕ, 2 ≤ n → Low xBase (test s N i j n) (powX p n (pull (Γ j) x.val)) := by
  have key : x ∈ oneChart Γ N i j ↔ ∀ n : ℕ,
      Low (testedWeight p n) (threshold s N i j n) (substitution (Γ j) n x.val) := by
    constructor
    · intro h n m hm
      exact le_of_not_gt fun hbad => (mem_support_iff.mp hm) (h ⟨(n,m),hbad⟩ trivial)
    · intro h r _
      exact (h r.val.1).coeff_eq_zero r.property
  rw [key]
  constructor
  · intro h
    refine ⟨?_,fun n hn => ?_⟩
    · simpa [testedWeight,threshold,substitution] using h 0
    · simpa [testedWeight,threshold,substitution,hn] using h n
  · rintro ⟨hd,hq⟩ n
    by_cases hn : 2 ≤ n
    · simpa [testedWeight,threshold,substitution,hn] using hq n hn
    · simpa [testedWeight,threshold,substitution,hn] using hd

#print axioms finiteRows
#print axioms formsFinite
#print axioms formsHomog
#print axioms finiteSystem
#print axioms oneChart_iff
end WittABC.H16
