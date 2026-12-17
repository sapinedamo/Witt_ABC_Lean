import OAI.NumberTheory.ABC.Decoder.Decode
import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker
import Mathlib.Tactic.Linarith

/-!
# A sufficient support condition for robust decoding

The target and error quantifiers are OpenAI's Decoder.HasDecode, used
in Transport §10, "From a jet certificate to the common decoder".
This alternative construction uses coordinate supports. It has a separate
cost in packet aspect and does not assert a discrepancy estimate.
-/
noncomputable section
namespace WittABC.H16.DecoderJet
open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Decoder
open Matrix Finset
open scoped Classical Kronecker

variable {k A L R D V B M : Type} [CommRing k] [Fintype V] [Fintype R] [DecidableEq D]
  {n : ℕ} {β : ℝ} {S : L → A → Matrix R D k} {first : A}
  {π : Matrix B V k} {F : L → Fin n → M → Matrix V B k}

/-- A packet-only test. For each potential target and mask it suffices to
read the projected word there, killing words from all other labels. -/
def Readable (β : ℝ) (π : Matrix B V k) (F : L → Fin n → M → Matrix V B k) : Prop :=
  ∀ (l : L) (m : Fin n → M), ∃ Q : Matrix (Fin n → B) (Fin n → V) k,
    ∀ (i : L) (P : Fin n → Matrix V B k) (J : Finset (Fin n)),
    (J.card : ℝ) ≤ β*n → (∀ j ∉ J, P j = F i j (m j)) →
    Q * piKronecker P = if i = l then piKronecker (fun j => π * P j) else 0

theorem decode_of_readable (hs : Readable β π F)
    (hinv : ∀ l, ∃ C : Matrix D R k, ∀ a, C * S l a = 1) :
    HasDecode β S first π F := by
  intro l m
  obtain ⟨C,hC⟩ := hinv l
  obtain ⟨Q,hQ⟩ := hs l m
  refine ⟨Q ⊗ₖ C, ?_⟩
  intro i P J hj hp
  constructor
  · intro a
    rw [← mul_kronecker_mul, hQ i P J hj hp]
    split
    · subst i
      rw [Matrix.mul_sub, hC, hC, sub_self, kronecker_zero]
    · rw [zero_kronecker]
  · intro e
    subst i
    rw [← mul_kronecker_mul, hQ l P J hj hp, ite_eq_left rfl, hC]

/-- For any two admissible patterns some unerased channel has disjoint
row supports. The actual pattern remains unknown to the decoder. -/
def Separated (β : ℝ) (F : L → Fin n → M → Matrix V B k) : Prop :=
  ∀ i l : L, i ≠ l → ∀ (m : Fin n → M) (J H : Finset (Fin n)),
    (J.card : ℝ) ≤ β*n → (H.card : ℝ) ≤ β*n →
    ∃ j, j ∉ J ∧ j ∉ H ∧ ∀ v b c, F i j (m j) v b ≠ 0 → F l j (m j) v c = 0

/-- Test only membership in the set of words consistent with the target. -/
def accepts (β : ℝ) (F : L → Fin n → M → Matrix V B k) (l : L)
    (m : Fin n → M) (v : Fin n → V) : Prop :=
  ∃ H : Finset (Fin n), (H.card : ℝ) ≤ β*n ∧
    ∀ j ∉ H, ∃ c, F l j (m j) (v j) c ≠ 0

def gate (β : ℝ) (F : L → Fin n → M → Matrix V B k) (l : L)
    (m : Fin n → M) : Matrix (Fin n → V) (Fin n → V) k :=
  diagonal fun v => if accepts β F l m v then 1 else 0

theorem filter_words (hs : Separated β F) (l i : L) (m : Fin n → M)
    (P : Fin n → Matrix V B k) (J : Finset (Fin n)) (hj : (J.card : ℝ) ≤ β*n)
    (hp : ∀ j ∉ J, P j = F i j (m j)) :
    gate β F l m * piKronecker P = if i = l then piKronecker P else 0 := by
  ext v b
  rw [gate, diagonal_mul]
  by_cases h : piKronecker P v b = 0
  · by_cases e : i = l <;> simp [e,h]
  have nz (j) (hj' : j ∉ J) : F i j (m j) (v j) (b j) ≠ 0 := by
    rw [← hp j hj']
    intro he
    exact h (prod_eq_zero (mem_univ j) he)
  by_cases e : i = l
  · subst i
    have yes : accepts β F l m v := ⟨J,hj,fun j h' => ⟨b j,nz j h'⟩⟩
    simp [yes]
  · have no : ¬ accepts β F l m v := by
      rintro ⟨H,hh,hv⟩
      obtain ⟨j,h₁,h₂,hd⟩ := hs i l e m J H hj hh
      obtain ⟨c,hc⟩ := hv j h₂
      exact hc (hd (v j) (b j) c (nz j h₁))
    simp [no,e]

theorem readable_of_separated (hs : Separated β F) :
    Readable β π F := by
  intro l m
  refine ⟨piKronecker (fun _ : Fin n => π) * gate β F l m, ?_⟩
  intro i P J hj hp
  rw [Matrix.mul_assoc,filter_words hs l i m P J hj hp]
  split
  · exact (piKronecker_mul (fun _ : Fin n => π) P).symm
  · exact Matrix.mul_zero _

variable {Symbol₀ : Type}

/-- A codeword gives one coordinate block per channel. -/
def codeSection (k : Type) [CommRing k] (B M : Type) (w : L → Fin n → Symbol₀)
    (l : L) (j : Fin n) (_ : M) : Matrix (Symbol₀ × B) B k :=
  .of fun v b => if v = (w l j,b) then 1 else 0

def collapse (k : Type) [CommRing k] (B Symbol₀ : Type) : Matrix B (Symbol₀ × B) k :=
  .of fun b v => if b = v.2 then 1 else 0

theorem collapse_code [Fintype Symbol₀] [Fintype B] (w : L → Fin n → Symbol₀)
    (l : L) (j : Fin n) (m : M) :
    collapse k B Symbol₀ * codeSection k B M w l j m = 1 := by
  ext a b
  simp [mul_apply, codeSection, collapse, one_apply]

def distance (w : L → Fin n → Symbol₀) (i l : L) :=
  (univ.filter (fun j => w i j ≠ w l j)).card

theorem code_separated {w : L → Fin n → Symbol₀}
    (hc : ∀ i l, i ≠ l → 2 * (β*n) < (distance w i l : ℝ)) :
    Separated β (codeSection k B M w) := by
  intro i l h m J H hj hh
  have hlt : (J ∪ H).card < distance w i l := by
    refine (card_union_le J H).trans_lt ?_
    exact_mod_cast (show (J.card:ℝ) + H.card < distance w i l by linarith only [hc i l h,hj,hh])
  obtain ⟨j,hj',hjh⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_union,not_or] at hjh
  refine ⟨j,hjh.1,hjh.2,?_⟩
  intro v b c hv
  have e : v = (w i j,b) := by
    by_contra bad
    simp [codeSection,bad] at hv
  simp [codeSection,e,(mem_filter.mp hj').2]

theorem repeat_separated (hn : 0 < n) (hb : β < 1/2) :
    Separated β (codeSection k B M (fun (l : L) (_ : Fin n) => l)) := by
  refine code_separated ?_
  intro i l h
  simp only [distance, h, ne_eq, not_false_eq_true, filter_true, card_univ,Fintype.card_fin]
  linarith only [mul_lt_mul_of_pos_right hb (Nat.cast_pos.mpr hn : (0:ℝ) < n)]

#print axioms decode_of_readable
#print axioms filter_words
#print axioms readable_of_separated
#print axioms collapse_code
#print axioms code_separated
#print axioms repeat_separated
end WittABC.H16.DecoderJet
