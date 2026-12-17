import WittABC.AuxiliaryForms.Generic
import WittABC.AuxiliaryForms.SimultaneousPoint

/-!
Transport, thm:span-affine, Step 2. We work after clearing denominators.
The private packing argument of OpenAI, Effective/Line/ValuativeCriterion.lean
at revision 0a7d702ba75d, motivates the induction. Here a finite upper
bound is extracted from an arbitrary nonempty-product span. The upper
endpoint is sharpened to m + q - 1.
-/
namespace WittABC.Generic
noncomputable section

section Ring
variable {R K : Type*} [CommRing R] [Field K] [Algebra K R]
variable {B : Subalgebra K R} {G : Set R} {a b : ℕ} {h : R}

def words (B : Subalgebra K R) (G : Set R) (a b : ℕ) : Submodule B R :=
  Submodule.span B {u | ∃ l : List R, (∀ y ∈ l, y ∈ G) ∧
    a ≤ l.length ∧ l.length ≤ b ∧ u = l.prod}

theorem memWords (l : List R) (hl : ∀ y ∈ l, y ∈ G) (ha : a ≤ l.length)
    (hb : l.length ≤ b) : l.prod ∈ words B G a b :=
  Submodule.subset_span ⟨l, hl, ha, hb, rfl⟩

theorem wordsMono {c : ℕ} (hbc : b ≤ c) : words B G a b ≤ words B G a c :=
  Submodule.span_mono fun _ ⟨l, hl, ha, hb, e⟩ => ⟨l, hl, ha, hb.trans hbc, e⟩

theorem finiteWindow (hh : h ∈ Submodule.span B (nonemptyProducts G)) :
    ∃ q : ℕ, 0 < q ∧ h ∈ words B G 1 q := by
  induction hh using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, hl, hn, rfl⟩ := hu
    exact ⟨l.length, hn, memWords l hl hn le_rfl⟩
  | zero => exact ⟨1, Nat.zero_lt_one, (words B G 1 1).zero_mem⟩
  | add u v _ _ hu hv =>
    obtain ⟨q, hq, hx⟩ := hu
    obtain ⟨r, _, hy⟩ := hv
    exact ⟨max q r, hq.trans_le (le_max_left _ _),
      (words B G 1 (max q r)).add_mem (wordsMono (le_max_left _ _) hx)
        (wordsMono (le_max_right _ _) hy)⟩
  | smul b u _ hu =>
    obtain ⟨q, hq, hx⟩ := hu
    exact ⟨q, hq, (words B G 1 q).smul_mem b hx⟩

theorem mulWords {u : R} {M : Submodule B R} (hh : h ∈ words B G a b)
    (hw : ∀ l : List R, (∀ y ∈ l, y ∈ G) → a ≤ l.length → l.length ≤ b →
      l.prod * u ∈ M) : h * u ∈ M := by
  unfold words at hh
  induction hh using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, hl, ha, hb, rfl⟩ := hf
    exact hw l hl ha hb
  | zero => rw [zero_mul]; exact M.zero_mem
  | add _ _ _ _ hf hg => rw [add_mul]; exact M.add_mem hf hg
  | smul b _ _ hf => rw [smul_mul_assoc]; exact M.smul_mem b hf

/-- At length m only the shortest terms need to expand a further copy
of the base element. On longer terms it can stay in the coefficient. -/
theorem packWindow {q : ℕ} (hq : 0 < q) (hb : h ∈ B)
    (hh : h ∈ words B G 1 q) (m : ℕ) :
    h ^ m ∈ words B G m (m+q-1) := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact memWords [] (by simp) (by simp) (by simp)
  | succ m ih =>
    rw [pow_succ]
    refine mulWords ih fun l hl ha hu => ?_
    rw [mul_comm]
    rcases ha.eq_or_lt with e | e
    · refine mulWords hh fun k hk hk₁ hk₂ => ?_
      rw [← List.prod_append]
      exact memWords _ (List.forall_mem_append.mpr ⟨hk, hl⟩)
        (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
    · exact (words B G (m+1) (m+1+q-1)).smul_mem (⟨h, hb⟩ : B)
        (memWords l hl e (by omega))

theorem existsGenerator (hn : h ≠ 0) (hh : h ∈ Submodule.span B (nonemptyProducts G)) :
    ∃ g ∈ G, g ≠ 0 := by
  by_contra! hall
  apply hn
  clear hn
  induction hh using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, hl, hpos, rfl⟩ := hu
    cases l with
    | nil => simp at hpos
    | cons g l => rw [List.prod_cons, hall g (hl g (by simp)), zero_mul]
  | zero => rfl
  | add _ _ _ _ h₁ h₂ => rw [h₁, h₂, zero_add]
  | smul b _ _ h₁ => rw [h₁, smul_zero]

end Ring

/-- At a sufficiently high Frobenius scale, every length in the window
fits a prescribed bound whose slope has strict slack. -/
theorem windowBound {A q m n : ℕ} {u B : ℝ} (ha : 0 < A) (hu : 0 ≤ u)
    (hs : u < A * B) (hm : (m : ℝ) ≤ (n : ℝ)/A + 1)
    (hn : ((q : ℝ)+1)*u/(B-u/A) < n) :
    ((m+q-1 : ℕ) : ℝ) * u ≤ (n : ℝ) * B := by
  have ha' : (0 : ℝ) < A := by exact_mod_cast ha
  have hpos : 0 < B-u/A :=
    sub_pos.mpr ((div_lt_iff₀ ha').mpr (by rw [mul_comm]; exact hs))
  have hl := (div_lt_iff₀ hpos).mp hn
  have he : ((n : ℝ)/A)*u = (n : ℝ)*(u/A) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
  have hm' : ((m+q-1 : ℕ) : ℝ) ≤ (n : ℝ)/A + ((q : ℝ)+1) := by
    have hle : ((m+q-1 : ℕ) : ℝ) ≤ (m : ℝ)+q := by
      exact_mod_cast Nat.sub_le (m+q) 1
    linarith
  exact (mul_le_mul_of_nonneg_right hm' hu).trans (by linarith only [he, hl])

theorem chooseScale {p A : ℕ} {w D e E : ℝ} (hp : 1 < p) (ha : 0 < A)
    (hw : 0 ≤ w) (he : 0 ≤ e) (hd : w < A*D) (he' : e < A*E) (q : ℕ) :
    ∃ ν m : ℕ, p^ν ≤ m*A ∧
      ((m+q-1 : ℕ) : ℝ)*w ≤ (p : ℝ)^ν*D ∧
      ((m+q-1 : ℕ) : ℝ)*e ≤ (p : ℝ)^ν*E := by
  let threshold (u b : ℝ) := ((q : ℝ)+1)*u/(b-u/A)
  obtain ⟨ν, hν⟩ := exists_nat_gt (max (threshold w D) (threshold e E))
  have hn : max (threshold w D) (threshold e E) < ((p^ν : ℕ) : ℝ) :=
    hν.trans (by exact_mod_cast (Nat.lt_pow_self hp : ν < p^ν))
  let m := ⌈((p^ν : ℕ) : ℝ)/A⌉₊
  have hm : (m : ℝ) ≤ ((p^ν : ℕ) : ℝ)/A+1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨ν, m, ?_, ?_, ?_⟩
  · have h₁ := (div_le_iff₀ (by exact_mod_cast ha : (0 : ℝ) < A)).mp
      (Nat.le_ceil (((p^ν : ℕ) : ℝ)/A))
    exact_mod_cast h₁
  · rw [← Nat.cast_pow]
    exact windowBound ha hw hd hm (lt_of_le_of_lt (le_max_left _ _) hn)
  · rw [← Nat.cast_pow]
    exact windowBound ha he he' hm (lt_of_le_of_lt (le_max_right _ _) hn)

#print axioms memWords
#print axioms wordsMono
#print axioms finiteWindow
#print axioms mulWords
#print axioms packWindow
#print axioms existsGenerator
#print axioms windowBound
#print axioms chooseScale
end
end WittABC.Generic
