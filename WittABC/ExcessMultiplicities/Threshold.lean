import WittABC.ExcessMultiplicities.Rows
import WittABC.ABC.Third

/-!
Height, §7.3–§7.4. The exclusion in Lemma 7.3 is an explicit
mathematical hypothesis. The proof of that exclusion via arithmetic
vanishing and certificate membership is a separate open dependency here.
-/

namespace WittABC.Excess
open Real Finset

/-- One factorization x = w ∏ u_e^e in the array of Height, Lemma 7.3. -/
structure Factors (x r : ℕ) where
  rest : ℕ
  block : ℕ → ℕ
  rest_pos : 0 < rest
  block_pos : ∀ e ∈ Icc 1 r, 0 < block e
  decomp : x = rest * ∏ e ∈ Icc 1 r, (block e)^e
  coprime : ∀ e ∈ Icc 1 r, ∀ f ∈ Icc 1 r, e ≠ f → Nat.Coprime (block e) (block f)

def separated {x y r : ℕ} (a : Factors x r) (b : Factors y r) : Prop :=
  ∀ e ∈ Icc 1 r, ∀ f ∈ Icc 1 r, Nat.Coprime (a.block e) (b.block f)

noncomputable def weighted {x r : ℕ} (a : Factors x r) (d s : ℕ) : ℝ :=
  ∑ e ∈ Icc 1 r, (↑((e-1)*d-4*s^2*e : ℕ) : ℝ) * log (a.block e)

/-- This is the array whose existence Lemma 7.3 rules out.
Cross-block coprimality includes the case of equal exponents in distinct rows. -/
def TwoRows (t : Triple) (r d s k N κ : ℕ) : Prop :=
  ∃ (a : Factors t.a r) (b : Factors t.b r) (c : Factors t.c r),
    separated a b ∧ separated a c ∧ separated b c ∧
    d * log ((t.a : ℝ)*t.b) + ((N : ℝ)-2*d)*t.H + 4*t.H/k ≤
      weighted a d s + weighted b d s + weighted c d s ∧
    2*(2*(κ : ℝ)+1)*t.H + 4*t.H/k ≤ (3*(κ : ℝ)+2) * log ((t.b : ℝ)*t.c)

def canonical {x r : ℕ} (hr : 2 ≤ r) (hx : x ≠ 0) : Factors x r where
  rest := w r x
  block := u r x
  rest_pos := (positive r x 1).1
  block_pos e _ := (positive r x e).2
  decomp := factor hr hx
  coprime _ _ _ _ h := disjointFactors r x h

theorem constructRows (t : Triple) (hab : t.a ≤ t.b) (hh : 2 ≤ t.H)
    {r j k N d s : ℕ} (hr : 2 ≤ r) (hj : 2 ≤ j) (hk : 4 ≤ k) (κ : ℕ)
    (h : j*(r+1)*(N+12*s^2+1) ≤ (2*j+1)*(r-1)*d)
    (hw : t.deficit (1/(j : ℝ))) : TwoRows t r d s k N κ := by
  have hc : t.c ≠ 0 := by rw [← t.sum]; exact (Nat.add_pos_left t.a_pos _).ne'
  exact ⟨canonical hr t.a_pos.ne', canonical hr t.b_pos.ne', canonical hr hc,
    fun e _ f _ => crossFactors t.coprime r e f,
    fun e _ f _ => crossFactors (pairwise t).1 r e f,
    fun e _ f _ => crossFactors (pairwise t).2 r e f,
    firstRow t hr hj hk h hw, secondRow t hab hh hk κ⟩

/-- Conditional deduction of the strict inequality in Height, Theorem 7.4.
The input `exclude` is the conclusion of Lemma 7.3 when H ≥ B.
This is the full factor list, before deletion. -/
theorem strictThreshold (t : Triple) (hab : t.a ≤ t.b)
    {r j k N d s κ : ℕ} (hr : 2 ≤ r) (hj : 2 ≤ j) (hk : 4 ≤ k)
    {B : ℝ} (hb : 2 ≤ B)
    (exclude : B ≤ t.H → ¬ TwoRows t r d s k N κ)
    (h : j*(r+1)*(N+12*s^2+1) ≤ (2*j+1)*(r-1)*d)
    (hw : t.deficit (1/(j : ℝ))) : t.H < B := by
  exact lt_of_not_ge fun hB =>
    exclude hB (constructRows t hab (le_trans hb hB) hr hj hk κ h hw)

theorem strictAt (t : Triple) (hab : t.a ≤ t.b)
    {r j k N d s κ : ℕ} (hr : 2 ≤ r) (hj : 2 ≤ j) (hk : 4 ≤ k)
    {B : ℝ} (hb : 2 ≤ B)
    (exclude : B ≤ t.H → ¬ TwoRows t r d s k N κ)
    (h : j*(r+1)*(N+12*s^2+1) ≤ (2*j+1)*(r-1)*d)
    (hB : B ≤ t.H) : (1-1/(j : ℝ))*t.H < t.W := by
  exact lt_of_not_ge fun hw => not_lt_of_ge hB (strictThreshold t hab hr hj hk hb exclude h hw)

open WittABC.Height
set_option exponentiation.threshold 1000000

/-- Full-list branch of Height, Theorem 9.2, relative to Lemma 7.3
and the size of the arithmetic cost. No factor deletion is used. -/
theorem full525867 (t : Triple) (hab : t.a ≤ t.b) {k κ : ℕ} (hk : 4 ≤ k)
    {B : ℝ} (hb : 2 ≤ B) (hcost : B ≤ (2 : ℝ)^(rowH16.J 0))
    (exclude : B ≤ t.H → ¬ TwoRows t rowH16.r rowH16.d rowH16.s k rowH16.N κ) :
    (t.c : ℝ) < max (tower 3 525.867) ((t.rad : ℝ) ^ (42/41 : ℝ)) := by
  by_cases hd : t.deficit (1/42)
  · have scalar : 42*(rowH16.r+1)*(rowH16.N+12*rowH16.s^2+1) ≤
        (2*42+1)*(rowH16.r-1)*rowH16.d := by decide +kernel
    have ht := strictThreshold t hab (by decide +kernel : 2 ≤ rowH16.r)
      (by decide +kernel : 2 ≤ 42) hk hb exclude scalar hd
    have hu := fromIntegerCheck t.c_pos (lt_of_lt_of_le ht hcost) finiteTable.2.2.2.2.1
    apply lt_max_of_lt_left
    norm_num at hu ⊢
    exact hu
  · apply lt_max_of_lt_right
    rw [← log_lt_log_iff t.c_pos (rpow_pos_of_pos t.rad_pos _), log_rpow t.rad_pos]
    unfold Triple.deficit Triple.H Triple.W at hd
    linarith

#print axioms constructRows
#print axioms strictThreshold
#print axioms strictAt
#print axioms full525867
end WittABC.Excess
