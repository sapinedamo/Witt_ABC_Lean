import WittABC.Transport.Scale
import WittABC.ABC.Sharp

/-! Transport, Theorem A. Permutation and repetition do not change the minimum. -/
noncomputable section
namespace WittABC.Transport
open Real

inductive Design where
  | A | B | E | F | G16 | H16
deriving DecidableEq

def beta : Design → ℝ
  | .A | .E | .G16 => 2.70
  | .B | .F | .H16 => 2.754

def ratio : Design → ℝ
  | .A => 1.26789
  | .B => 1.26821
  | .E => 1.26783
  | .F => 1.26815
  | .G16 => 1.2678240
  | .H16 => 1.2681443

def exponent (δ : ℝ) (i : Design) := 2 * ratio i / δ + 1.53 - beta i
def lengthFor (δ : ℝ) (i : Design) := lengthAt (exponent δ i)
def value (δ : ℝ) (i : Design) := row δ (beta i) (ratio i)

theorem ranges (i : Design) :
    2.7 ≤ beta i ∧ beta i ≤ 2.754 ∧ 1.26 ≤ ratio i ∧ ratio i ≤ 1.27 := by
  cases i <;> norm_num [beta, ratio]

theorem length_lower (δ : ℝ) (i : Design) :
    10^5 ≤ lengthFor δ i ∧ exponent δ i ≤ log (lengthFor δ i) := by
  have h : max ((10:ℝ)^5) (exp (exponent δ i)) ≤ lengthFor δ i := Nat.le_ceil _
  obtain ⟨ha,hb⟩ := max_le_iff.mp h
  exact ⟨by exact_mod_cast ha, (le_log_iff_exp_le ((exp_pos _).trans_le hb)).mpr hb⟩

theorem value_pos (δ : ℝ) (i : Design) : 0 < value δ i := by
  rw [show value δ i = argument (lengthFor δ i) (beta i) from rfl, argument_eq]
  have h := (work_bounds (length_lower δ i).1 (show 0 ≤ beta i by linarith [(ranges i).1])).1
  linarith

structure Selection where
  rows : Finset Design
  present : rows.Nonempty

def Selection.ofList (l : List Design) (h : l ≠ []) : Selection :=
  ⟨l.toFinset, by simpa using h⟩

def lowest (S : Selection) (f : Design → ℝ) :=
  f (Finset.exists_min_image S.rows f S.present).choose

theorem lowest_spec (S : Selection) (f : Design → ℝ) :
    (∃ i ∈ S.rows, lowest S f = f i) ∧ ∀ i ∈ S.rows, lowest S f ≤ f i := by
  obtain ⟨h, h'⟩ := (Finset.exists_min_image S.rows f S.present).choose_spec
  exact ⟨⟨_, h, rfl⟩, h'⟩

def U (S : Selection) (δ : ℝ) := lowest S (value δ)
def rMin (S : Selection) := lowest S ratio
def fourth (S : Selection) (δ : ℝ) := log (U S δ) / log 2

theorem U_pos (S : Selection) (δ : ℝ) : 0 < U S δ := value_pos δ _

theorem fourth_eq (S : Selection) (δ : ℝ) :
    tower 3 (U S δ) = tower 4 (fourth S δ) := by
  rw [← tower_step 3, fourth, rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    mul_div_cancel₀ _ (by linarith [log_two_gt_d9] : log 2 ≠ 0), exp_log (U_pos S δ)]

def rowPair (i j : Design) : Selection := ⟨{i,j}, ⟨i, by simp⟩⟩

theorem pair_value (δ : ℝ) (i j : Design) :
    U (rowPair i j) δ = min (value δ i) (value δ j) := by
  obtain ⟨⟨k,hk,he⟩,h⟩ := lowest_spec (rowPair i j) (value δ)
  simp [rowPair] at hk
  apply le_antisymm (le_min (h i (by simp [rowPair])) (h j (by simp [rowPair])))
  rw [he]
  rcases hk with rfl | rfl
  · exact min_le_left ..
  · exact min_le_right ..

theorem GH_value (δ : ℝ) : U (rowPair .G16 .H16) δ = bestPair δ := pair_value δ .G16 .H16

/-- The arithmetic statement of Theorem A. -/
def TheoremA : Prop :=
  ∀ (t : Triple) (δ : ℝ), 0 < δ → δ < 1 → t.deficit δ →
    ∀ S : Selection, (t.c : ℝ) < tower 3 (U S δ)

end WittABC.Transport
