import WittABC.H16.EncodingCorrection
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.ABC.Cost.MarkedResult

/-!
# Integral words and the transport entry test

The array indices and left/right order are those of
`WittABC.StackPrice.ResidueData.product` and `array_exhaustion`.
The specialization of the placewise integer bound follows the proof in
OpenAI, Cost/MarkedResult.lean, abv_intCast_le (Apache 2.0).
-/
noncomputable section
namespace WittABC.H16.Encoding
open Matrix Finset Real NumberField
open OAI.NumberTheory.ABC.Transport
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis

set_option maxHeartbeats 1000000

structure Move (D : Type) [Fintype D] [DecidableEq D] where
  mat : Matrix D D ℤ
  cost : ℝ
  nonsing : mat.det ≠ 0
  rows : RowCost mat cost

variable {D : Type} [Fintype D] [DecidableEq D]

def shift (m ν : ℕ) (w : ℤ) : Move (Slot m ν) :=
  ⟨H m ν w, _, det_H m ν w, rowCost_H m ν w⟩

def fixedShift {m ℓ : ℕ} [Fact ℓ.Prime] (hm : m ≤ ℓ) (ν : ℕ)
    (w : ℤ) (hw : (ℓ:ℤ) ∣ w) : Move (Slot m ν) :=
  ⟨_, _, correction_det hm ν w hw, corrected_cost m ν w⟩

def unitMove (D : Type) [Fintype D] [DecidableEq D] : Move D :=
  ⟨1,0,by simp,by intro i; simp [Matrix.one_apply, apply_ite abs]⟩

def join (A B : Move D) : Move D :=
  ⟨A.mat*B.mat,A.cost+B.cost,by rw [det_mul]; exact mul_ne_zero A.nonsing B.nonsing,
    rowCost_mul A.rows B.rows⟩

/-- The first listed factor acts on the left. -/
def word : List (Move D) → Move D
  | [] => unitMove D
  | A :: t => join A (word t)

theorem word_cost (t : List (Move D)) : (word t).cost = (t.map Move.cost).sum := by
  induction t with
  | nil => rfl
  | cons a t ih => simp [word, join, ih]

theorem red_join (ℓ : ℕ) (A B : Move D) :
    red ℓ (join A B).mat = red ℓ A.mat * red ℓ B.mat := Matrix.map_mul

theorem word_congr (ℓ : ℕ) (x y : List (Move D))
    (he : List.Forall₂ (fun L R => red ℓ L.mat = red ℓ R.mat) x y) :
    red ℓ (word x).mat = red ℓ (word y).mat := by
  induction he with
  | nil => rfl
  | cons h _ ih => rw [word, word, red_join, red_join, h, ih]

theorem integer_le {x : ℤ} {r : ℝ} (v : Place ℚ) (hx : |(x : ℝ)| ≤ exp r) :
    v.abv x ≤ exp (Gauge.arch v r) := by
  cases v with
  | inf v =>
    rw [Gauge.arch_eq (by simp)]
    change v x ≤ _
    rwa [v.map_intCast, Int.norm_eq_abs]
  | fin v =>
    have hv : ¬ (Place.fin v).IsInf := by simp
    rw [Gauge.arch_eq_zero hv, Real.exp_zero]
    exact (Place.isNonarchimedean _ hv).apply_intCast_le_one (by simp) (by simp) (by simp)

variable {n N : ℕ}
theorem product_le (U : Fin n → Move D) {r : ℝ} (hr : ∑ j, (U j).cost ≤ r)
    (v : Place ℚ) (y x : Fin n → D) :
    v.abv (∏ j, ((U j).mat (y j) (x j) : ℚ)) ≤ exp (Gauge.arch v r) := by
  rw [← Int.cast_prod]
  apply integer_le
  rw [Int.cast_prod, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun j _ => (Finset.single_le_sum (f := fun d => |((U j).mat (y j) d : ℝ)|)
      (fun d _ => abs_nonneg _) (mem_univ (x j))).trans ((U j).rows (y j)))).trans ?_
  rw [← Real.exp_sum]
  exact exp_le_exp.mpr hr

variable (L : Fin N → Fin n → List (Move D)) (R : Fin n → List (Move D))

def array (i : Fin N) (j : Fin n) := (join (word (L i j)) (word (R j))).mat

theorem array_det (i : Fin N) (j : Fin n) : (array L R i j).det ≠ 0 :=
  (join (word (L i j)) (word (R j))).nonsing

theorem array_product (k : Type) [Field k] (i : Fin N) (j : Fin n) :
    (array L R i j).map (Int.castRingHom k) =
      (word (L i j)).mat.map (Int.castRingHom k) *
      (word (R j)).mat.map (Int.castRingHom k) := Matrix.map_mul

theorem array_transport {s T h : ℝ}
    (hc : ∀ i, (∑ j, ((L i j).map Move.cost).sum) +
        (∑ j, ((R j).map Move.cost).sum) ≤ (1/s)*(T*h)/4)
    (i : Fin N) (v : Place ℚ) (y x : Fin n → D) :
    v.abv (∏ j, (array L R i j (y j) (x j) : ℚ)) ≤ exp (Gauge.arch v ((1/s)*(T*h)/4)) := by
  refine product_le (fun j => join (word (L i j)) (word (R j))) ?_ v y x
  simpa only [join, word_cost, Finset.sum_add_distrib] using hc i

#print axioms word_cost
#print axioms red_join
#print axioms word_congr
#print axioms integer_le
#print axioms product_le
#print axioms array_det
#print axioms array_product
#print axioms array_transport
end WittABC.H16.Encoding
