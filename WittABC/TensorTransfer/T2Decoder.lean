import WittABC.TensorTransfer.Truncations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Fixed decoder and the two independent truncations
Transport §§3, 11–12. The same maps are used for every pattern. In a
word on Fin 3, 0 is the unmarked slot, 1 common and 2 individual.
-/
namespace WittABC.TensorTransfer
open Letter Finset

variable {n : ℕ}
abbrev Word (n : ℕ) := Fin n → Fin 3

def occurrences (w : Word n) (j : Fin 3) : ℕ := ∑ i, if w i = j then 1 else 0

def readSlot (o : Letter) (j : Fin 3) : Letter :=
  if j = 0 then o else if j = 1 then C else I

def letters (o : Letter) (w : Word n) := List.ofFn fun i => readSlot o (w i)

def exceptional (w : Word n) := Finset.univ.filter fun i => w i ≠ 0

theorem exceptional_card (w : Word n) :
    (exceptional w).card = occurrences w 1 + occurrences w 2 := by
  unfold exceptional occurrences
  have h : (Finset.univ.filter fun i => w i ≠ 0).card =
      ∑ i, if w i ≠ 0 then (1 : ℕ) else 0 := by rw [Finset.sum_boole, Nat.cast_id]
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize w i = j
  fin_cases j <;> decide

section
variable {M : Type*} [AddCommGroup M]

theorem sums_cons (f : Word (n+1) → M) :
    ∑ w, f w =
      (∑ w : Word n, f (Fin.cons 0 w)) +
      (∑ w : Word n, f (Fin.cons 1 w)) +
      (∑ w : Word n, f (Fin.cons 2 w)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)) f,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  rfl

theorem count_cons (j k : Fin 3) (w : Word n) :
    occurrences (n := n+1) (Fin.cons k w) j =
      occurrences w j + if k = j then 1 else 0 := by
  unfold occurrences
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, add_comm]

theorem letters_cons (o : Letter) (k : Fin 3) (w : Word n) :
    letters (n := n+1) o (Fin.cons k w) = readSlot o k :: letters o w := by
  simp [letters, List.ofFn_succ]

/-- Turn the recursion from Theorem B into a sum over actual channel labels. -/
theorem weighted_sum (n : ℕ) (o : Letter) (u v : ℕ → ℤ) (P : List Letter → M) :
    weighted n o u v P = ∑ w : Word n,
      (u (occurrences w 1) * v (occurrences w 2)) • P (letters o w) := by
  induction n generalizing P u v with
  | zero => simp [weighted, occurrences, letters]
  | succ n ih =>
    rw [weighted, ih, ih, ih, sums_cons]
    simp [count_cons, letters_cons, slot, shift, readSlot]

/-- The rectangular cutoff removes an error count independently for
each of the two kinds. No nonzero scalar needs to be inverted. -/
def survivors (n d e : ℕ) : Finset (Word n) :=
  (Finset.univ.erase (0 : Word n)).filter fun w =>
    (occurrences w 1 = 0 ∨ d < occurrences w 1) ∧
    (occurrences w 2 = 0 ∨ e < occurrences w 2)

def coefficient (d e : ℕ) (w : Word n) :=
  beta (d+1) (occurrences w 1) * beta (e+1) (occurrences w 2)

theorem support_cases {d e : ℕ} (w : Word n) (h : w ∈ survivors n d e) :
    (occurrences w 2 = 0 ∧ d < occurrences w 1) ∨ e < occurrences w 2 := by
  obtain ⟨hw, hc, hi⟩ := Finset.mem_filter.mp h
  have hpos : 0 < (exceptional w).card := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (Finset.mem_erase.mp hw).1
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  rw [exceptional_card] at hpos
  omega

theorem beta_nonzero {d i : ℕ} (h : beta (d+1) i ≠ 0) : i = 0 ∨ d < i := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i => by_contra! hc; exact h (beta_vanish (by omega))

theorem survivors_card (n d e : ℕ) : (survivors n d e).card ≤ 3^n := by
  apply le_trans (Finset.card_le_univ _)
  simp [Word]

theorem nonempty_sum (n d e : ℕ) (P : List Letter → M) :
    nonempty n (beta (d+1)) (beta (e+1)) P =
      ∑ w ∈ survivors n d e, coefficient d e w • P (letters F w) := by
  have h := splitEmpty n (beta (d+1)) (beta (e+1)) P
  rw [weighted_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Word n))] at h
  have hnil : letters F (0 : Word n) = List.replicate n F := by
    simp [letters, readSlot, List.ofFn_const]
  have h₁ : occurrences (0 : Word n) 1 = 0 := by simp [occurrences]
  have h₂ : occurrences (0 : Word n) 2 = 0 := by simp [occurrences]
  rw [h₁,h₂,hnil] at h
  rw [← add_left_cancel h]
  unfold survivors
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  split
  · rfl
  · rename_i h0
    have hz : beta (d+1) (occurrences w 1) * beta (e+1) (occurrences w 2) = 0 := by
      by_contra hn
      exact h0 ⟨beta_nonzero (left_ne_zero_of_mul hn), beta_nonzero (right_ne_zero_of_mul hn)⟩
    rw [hz, zero_smul]

#print axioms support_cases
#print axioms beta_nonzero
#print axioms survivors_card
#print axioms nonempty_sum
end

section
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

omit [∀ i, AddCommGroup (V i)] in
theorem channelEntries (v : ∀ i, Letter → V i) (o : Letter) (w : Word n) :
    entries v (letters o w) = fun i => v i (readSlot o (w i)) := by
  funext i
  simp [entries, letters, i.isLt]

theorem weighted_channels (T : MultilinearMap R V M)
    (o : Letter) (a b : ℕ → ℤ) (v : ∀ i, Letter → V i) :
    weighted n o a b (fun xs => T (entries v xs)) = ∑ w : Word n,
      (a (occurrences w 1) * b (occurrences w 2)) • T (fun i => v i (readSlot o (w i))) := by
  rw [weighted_sum]
  simp only [channelEntries]

variable {W : Fin n → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]

/-- At one fixed output-mask tuple and one probe pair, D is the
postcomposed decoder and N the output on the projected packets. -/
def Robust (D : MultilinearMap R V M) (N : MultilinearMap R W M)
    (π : ∀ i, V i →ₗ[R] W i) (proper : ∀ i, V i) (k : ℕ) : Prop :=
  ∀ (g : ∀ i, V i) (J : Finset (Fin n)), J.card ≤ k → (∀ i ∉ J, g i = proper i) →
    D g = N (fun i => π i (g i))

variable {D : MultilinearMap R V M} {N : MultilinearMap R W M}
    {π : ∀ i, V i →ₗ[R] W i} {proper : ∀ i, V i} {k : ℕ}

/-- Scalar multiples can be retained outside the exceptional set, even
if some of the scalar transport entries vanish in the residue field. -/
theorem Robust.scaled (h : Robust D N π proper k) (a : Fin n → R)
    (g : ∀ i, V i) (J : Finset (Fin n)) (hc : J.card ≤ k)
    (hg : ∀ i ∉ J, g i = a i • proper i) :
    D g = N (fun i => π i (g i)) := by
  let b := fun i => if i ∈ J then (1 : R) else a i
  let y := fun i => if i ∈ J then g i else proper i
  have he : g = (fun i => b i • y i) := by
    funext i
    by_cases hi : i ∈ J
    · simp [hi,b,y]
    · simp [hi,b,y,hg i hi]
  have hy : ∀ i ∉ J, y i = proper i := by intro i hi; simp [y, hi]
  rw [he, D.map_smul_univ, h y J hc hy]
  simp only [map_smul]
  exact (N.map_smul_univ b (fun i => π i (y i))).symm

theorem Robust.truncated (h : Robust D N π proper k)
    (a : Fin n → R) (v : ∀ i, Letter → V i)
    (hg : ∀ i, v i G = a i • proper i)
    (hc : ∀ i, π i (v i C) = 0) (hi : ∀ i, π i (v i I) = 0)
    {d e : ℕ} (hcut : d+e ≤ k) :
    weighted n G (cut (d+1)) (cut (e+1)) (fun xs => D (entries v xs)) =
      (∏ i, a i) • N (fun i => π i (proper i)) := by
  rw [weighted_channels]
  refine (Finset.sum_eq_single_of_mem (fun _ => 0) (mem_univ _) ?_).trans ?_
  · intro w _ hw
    by_cases h₁ : occurrences w 1 < d+1
    · by_cases h₂ : occurrences w 2 < e+1
      · have hcard : (exceptional w).card ≤ k := by rw [exceptional_card]; omega
        have hz : ∀ i ∉ exceptional w, v i (readSlot G (w i)) = a i • proper i := by
          intro i he
          have hzero : w i = 0 := by simpa [exceptional] using he
          simp [readSlot, hzero, hg]
        rw [h.scaled a _ _ hcard hz]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
        change w j ≠ 0 at hj
        have hj' : π j (v j (readSlot G (w j))) = 0 := by
          by_cases hu : w j = 1
          · simp [readSlot, hu, hc]
          · simp [readSlot, hj, hu, hi]
        rw [N.map_coord_zero j hj', smul_zero]
      · simp [cut, h₂]
    · simp [cut, h₁]
  · simp [occurrences, readSlot, cut, hg]
    rw [D.map_smul_univ]
    have h₀ : D proper = N (fun i => π i (proper i)) :=
      h proper ∅ (by simp) (by simp)
    rw [h₀]

/-- Common test of §12, entrywise at each matching pair of masks.
The transport scalar is taken out only in the inactive and proper terms.
The common and individual factors can depend on their full path. -/
theorem Robust.test (h : Robust D N π proper k)
    (a : Fin n → R) (input : ∀ i, V i) (v : ∀ i, Letter → V i)
    (hF : ∀ i, v i F = a i • input i) (hg : ∀ i, v i G = a i • proper i)
    (hv : ∀ i, v i F = v i G + v i C + v i I)
    (hc : ∀ i, π i (v i C) = 0) (hi : ∀ i, π i (v i I) = 0)
    {d e : ℕ} (hcut : d+e ≤ k) :
    (∏ i, a i) • (D input - N (fun i => π i (proper i))) =
      -nonempty n (beta (d+1)) (beta (e+1)) (fun xs => D (entries v xs)) := by
  rw [← twoTruncationsMultilinear D v hv, h.truncated a v hg hc hi hcut, smul_sub]
  simp only [hF, D.map_smul_univ]

end

#print axioms exceptional_card
#print axioms Robust.scaled
#print axioms Robust.truncated
#print axioms Robust.test
#print axioms sums_cons
#print axioms count_cons
#print axioms letters_cons
#print axioms weighted_sum
#print axioms channelEntries
#print axioms weighted_channels
end WittABC.TensorTransfer
