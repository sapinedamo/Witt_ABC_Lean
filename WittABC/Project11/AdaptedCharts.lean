import WittABC.Project11.InitialH16
import WittABC.H16.FormsFiniteRows

/-! Height (Zenodo 3.0.0), four-pair estimate, lines 1149–1162 and 1230–1234.
Complement invariance and reduction of all six ordered pairs of the actual
Project 11 charts to the identity and the transposition at every energy cutoff. -/
noncomputable section
namespace WittABC.Project11.Adapted
open WittABC.H16 WittABC.Generic WittABC.Project11.InitialH16
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.XNeZeroWeightTheory
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial Module
set_option maxHeartbeats 1200000

variable {p s N : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

def testAt (p s N : ℕ) [Fact p.Prime] [NeZero s] (j : Fin 3) (f : WP (Fin 2) s K) :=
  Low (xWt p) (dir s N 0 j) f ∧
  ∀ n : ℕ, 2 ≤ n → Low xBase (test s N 0 j n) (powX p n f)

section Matrix
variable (A : Type) [CommRing A]

def coords (i j : Fin 3) : Matrix (Fin 2) (Fin 2) A :=
  ![fieldIdentity A i 0,fieldIdentity A j 0]

def back (i j : Fin 3) : Matrix (Fin 2) (Fin 2) A :=
  if i = 0 then (if j = 2 then !![1,0;-1,1] else !![1,0;0,1])
  else if i = 1 then (if j = 0 then !![0,1;1,0] else !![-1,1;1,0])
  else if j = 0 then !![0,1;1,-1] else !![1,-1;0,1]

theorem back_coords (i j : Fin 3) (h : i ≠ j) : back A i j * coords A i j = 1 := by
  fin_cases i <;> fin_cases j <;> first | exact False.elim (h rfl) | skip
  all_goals
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> norm_num [back,coords,fieldIdentity]

theorem back_swap (i j : Fin 3) (h : i ≠ j) :
    back A i j * matrixInProof_227 A 1 = back A j i := by
  fin_cases i <;> fin_cases j <;> first | exact False.elim (h rfl) | skip
  all_goals
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> norm_num [back,matrixInProof_227]

end Matrix

omit [NeZero s] in
private theorem fixed (M : MatW p s K) (h : ∀ i, M 0 i = (1 : MatW p s K) 0 i)
    (X : Fin 2 → W p s (WP (Fin 2) s K)) :
    ((M.map (W.map (algebraMap K (WP (Fin 2) s K)))).mulVec X) 0 = X 0 := by
  simp [Matrix.mulVec, dotProduct, h, Matrix.one_apply]

theorem complement (M : MatW p s K) (h : ∀ i, M 0 i = (1 : MatW p s K) 0 i)
    {j : Fin 3} {f : WP (Fin 2) s K} (hf : testAt p s N j f) :
    testAt p s N j (pull M f) := by
  constructor
  · unfold pull
    apply Low.waeval hf.1
    intro i t
    fin_cases i
    · rw [show (⟨0,by decide⟩ : Fin 2) = 0 from rfl]
      have ht := fixed M h wx
      rw [show ((M.map (W.map (C : K →+* WP (Fin 2) s K))).mulVec wx) 0 =
        (wx 0 : W p s (WP (Fin 2) s K)) from ht]
      exact Low.X le_rfl
    · simp [xWt]
      exact Low.any (by intro k; unfold xWt wt; split <;> positivity)
  · intro n hn
    let z : Fin 2 → W p s (WP (Fin 2) s K) := ![wx 0 ^ n,wx 1]
    let u := ((M.map (W.map (algebraMap K (WP (Fin 2) s K)))).mulVec z)
    have heq : powX p n (pull M f) = waeval ![wx 0, u 1] (powX p n f) := by
      rw [waeval_powX]
      change waeval z (pull M f) = _
      rw [waeval_pull]
      apply waeval_congr
      exact Fin.forall_fin_two.mpr ⟨fixed M h z,rfl⟩
    rw [heq]
    apply Low.waeval (hf.2 n hn)
    intro i t
    fin_cases i
    · exact Low.X le_rfl
    · simp [xBase]
      exact Low.any (by intro k; unfold xBase; split <;> norm_num)

theorem complement_iff {i j : Fin 3} (h : i ≠ j) (t : Fin 3) (f : WP (Fin 2) s K) :
    testAt p s N t (pull (charts p s K i) f) ↔
      testAt p s N t (pull (back (W p s K) i j) f) := by
  have hbc := back_coords (W p s K) i j h
  have hcb := mul_eq_one_comm.mp hbc
  have hΓ := matrixEqOne_39 (W p s K) i
  constructor
  · intro hf
    have hz := complement (fieldIdentity (W p s K) i * back (W p s K) i j)
      (fun a => by have ht := congrArg (fun M : MatW p s K => M 0 a) hcb; exact ht) hf
    rw [pull_pull, charts, ← Matrix.mul_assoc, hΓ, Matrix.one_mul] at hz
    exact hz
  · intro hf
    have hz := complement (coords (W p s K) i j * charts p s K i)
      (fun a => by have ht := congrArg (fun M : MatW p s K => M 0 a) (mul_eq_one_comm.mp hΓ); exact ht) hf
    rw [pull_pull, ← Matrix.mul_assoc, hbc, Matrix.one_mul] at hz
    exact hz

omit [NeZero s] in
theorem pull_mem (M : MatW p s K) (x : forms p s N K) :
    pull M x.val ∈ forms p s N K := by
  have hh : Homog (wt p) N (pull M x.val) := by
    unfold pull
    apply (formsHomog x).waeval_wt
    intro i
    apply WHomog.sum
    intro j _
    rw [← zero_add (1:ℝ)]
    exact WHomog.map_C.mul WHomog.wx
  intro a ha
  have he : Finsupp.weight (wt p) a = (N:ℝ) := hh a (mem_support_iff.mpr ha)
  rw [← slotWeight_cast] at he
  exact Nat.cast_injective (R := ℝ) he

def act (M : MatW p s K) : forms p s N K →ₗ[K] forms p s N K :=
  (pull M).toLinearMap.restrict (fun f hf => pull_mem M ⟨f,hf⟩)

omit [NeZero s] in
theorem undo (M R : MatW p s K) (h : M * R = 1) (f : forms p s N K) :
    act R (act M f) = f := by
  apply Subtype.ext
  change pull R (pull M f.val) = f.val
  rw [pull_pull, h, pull_one]

variable [CharP K p]

omit [NeZero s] in
theorem energy_act (M : MatW p s K) (l : ℕ) {f : forms p s N K}
    (h : f ∈ filtration p s N K l) : act M f ∈ filtration p s N K l := by
  cases l with
  | zero =>
    rw [filtration, Submodule.mem_bot] at h ⊢
    rw [h, map_zero]
  | succ l =>
    exact energy_chart (E := l) (f := f.val) h M

omit [NeZero s] in
theorem invariant (M R : MatW p s K) (h : M * R = 1)
    (A B : Submodule K (forms p s N K))
    (hAB : ∀ f : forms p s N K, f ∈ A ↔ act M f ∈ B) :
    cumulative (filtration p s N K) A = cumulative (filtration p s N K) B := by
  funext l
  let F := filtration p s N K l
  let φ : (A ⊓ F : Submodule K (forms p s N K)) →ₗ[K] (B ⊓ F : Submodule K (forms p s N K)) :=
    (act M).restrict (fun f hf => ⟨(hAB f).mp hf.1,energy_act M l hf.2⟩)
  have hi : Function.Injective φ := by
    intro f g he
    have he' : act M f.val = act M g.val := congrArg Subtype.val he
    apply Subtype.ext
    exact (undo M R h f.val).symm.trans ((congrArg (act R) he').trans (undo M R h g.val))
  have hs : Function.Surjective φ := by
    intro f
    have hu := undo R M (mul_eq_one_comm.mp h) f.val
    have ha : act R f.val ∈ A := (hAB _).mpr (hu.symm ▸ f.property.1)
    exact ⟨⟨_,ha,energy_act R l f.property.2⟩,Subtype.ext hu⟩
  exact congrArg Nat.cast (LinearEquiv.ofBijective φ ⟨hi,hs⟩).finrank_eq

omit [CharP K p] in
theorem first_equiv {i j : Fin 3} (h : i ≠ j) (f : forms p s N K) :
    f ∈ oneChart (charts p s K) N i i ↔
      act (back (W p s K) i j) f ∈ oneChart (charts p s K) N 0 0 := by
  rw [oneChart_iff,oneChart_iff,show charts p s K 0 = 1 from rfl]
  rw [show (act (back (W p s K) i j) f).val = pull (back (W p s K) i j) f.val from rfl]
  simp only [pull_one,dir,test,ite_true]
  simpa only [testAt, dir, test, ite_true] using
    (complement_iff (N := N) h 0 f.val)

omit [CharP K p] in
theorem second_equiv {i j : Fin 3} (h : i ≠ j) (f : forms p s N K) :
    f ∈ oneChart (charts p s K) N i j ↔
      act (back (W p s K) i j) f ∈ oneChart (charts p s K) N 0 1 := by
  rw [oneChart_iff,oneChart_iff]
  have he : pull (charts p s K 1) (act (back (W p s K) i j) f).val =
      pull (back (W p s K) j i) f.val := by
    change pull _ (pull _ f.val) = _
    rw [pull_pull, charts, back_swap _ i j h]
  simp only [he,dir,test,ite_eq_right h,ite_eq_right (by decide : (0:Fin 3) ≠ 1)]
  simpa only [testAt, dir, test, ite_eq_right (by decide : (0:Fin 3) ≠ 1)] using
    (complement_iff (N := N) (Ne.symm h) 1 f.val)

/-- Reduce the three filtered dimension identities to the two standard coordinate
spaces. In particular no separate transversality hypothesis is needed here. -/
theorem of_standard (i : Fin 3)
    (h₁ : cumulative (filtration p s N K) (oneChart (charts p s K) N 0 0) =
      jointLevels p s N K none)
    (h₂ : cumulative (filtration p s N K)
      (oneChart (charts p s K) N 0 0 ⊓ oneChart (charts p s K) N 0 1) =
      jointLevels p s N K (some 1)) :
    adapted (charts p s K) N i := by
  have h01 : i ≠ i+1 := by fin_cases i <;> decide
  have h02 : i ≠ i+2 := by fin_cases i <;> decide
  have pair (j : Fin 3) (h : i ≠ j) :
      cumulative (filtration p s N K)
        (oneChart (charts p s K) N i i ⊓ oneChart (charts p s K) N i j) =
        jointLevels p s N K (some 1) :=
    (invariant _ _ (back_coords _ i j h) _ _ (fun f =>
      and_congr (first_equiv h f) (second_equiv h f))).trans h₂
  exact ⟨(invariant _ _ (back_coords _ _ _ h01) _ _ (first_equiv h01)).trans h₁,
    pair _ h01, pair _ h02⟩

#print axioms complement
#print axioms complement_iff
#print axioms of_standard
end WittABC.Project11.Adapted
