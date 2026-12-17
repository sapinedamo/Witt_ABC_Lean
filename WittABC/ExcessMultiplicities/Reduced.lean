import WittABC.ExcessMultiplicities.Threshold
import WittABC.ExplicitConstants.Deletion

/-!
Height §8. Selection, reduced arithmetic exclusion and the upper
estimate for the actual cost are separate inputs. The score inequality
is required only for the combined triple, as in Lemma 8.1.
-/

namespace WittABC.Excess
open Real Finset

/-- Only retained indices enter the products. An omitted block represents 1. -/
structure ThinFactors (x : ℕ) (E : Finset ℕ) where
  rest : ℕ
  block : ℕ → ℕ
  rest_pos : 0 < rest
  block_pos : ∀ e ∈ E, 0 < block e
  decomp : x = rest * ∏ e ∈ E, (block e)^e
  coprime : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Nat.Coprime (block e) (block f)

def thinSeparated {x y : ℕ} {E : Finset ℕ} (a : ThinFactors x E) (b : ThinFactors y E) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, Nat.Coprime (a.block e) (b.block f)

structure ReducedArray (t : Triple) (r D : ℕ) where
  E : Finset ℕ
  subset : E ⊆ Icc 2 r
  cardinality : E.card = r-D
  a : ThinFactors t.a E
  b : ThinFactors t.b E
  c : ThinFactors t.c E
  ab : thinSeparated a b
  ac : thinSeparated a c
  bc : thinSeparated b c

noncomputable def thinPoints {x : ℕ} {E : Finset ℕ} (a : ThinFactors x E) : ℝ :=
  ∑ e ∈ E, ((e : ℝ)-1) * log (a.block e)

noncomputable def thinWeight {x : ℕ} {E : Finset ℕ} (a : ThinFactors x E) (d s : ℕ) : ℝ :=
  ∑ e ∈ E, (↑((e-1)*d-4*s^2*e : ℕ) : ℝ) * log (a.block e)

/-- The existence and combined score in Height, Lemma 8.1. -/
def Selection (t : Triple) (r D : ℕ) : Prop :=
  ∃ z : ReducedArray t r D,
    ((r : ℝ)-1)/(r+1) * (log ((t.a : ℝ)*t.b*t.c) - t.W) ≤
      thinPoints z.a + thinPoints z.b + thinPoints z.c

/-- The two inequalities on the reduced array, with both extra columns retained. -/
def ReducedRows (t : Triple) (r D d s k N κ : ℕ) : Prop :=
  ∃ z : ReducedArray t r D,
    d * log ((t.a : ℝ)*t.b) + ((N : ℝ)-2*d)*t.H + 4*t.H/k ≤
      thinWeight z.a d s + thinWeight z.b d s + thinWeight z.c d s ∧
    2*(2*(κ : ℝ)+1)*t.H + 4*t.H/k ≤ (3*(κ : ℝ)+2) * log ((t.b : ℝ)*t.c)

theorem thinBudget {x : ℕ} {E : Finset ℕ} (a : ThinFactors x E) :
    (∑ e ∈ E, (e : ℝ) * log (a.block e)) ≤ log x := by
  have hw : (a.rest : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.rest_pos.ne'
  have hp : ∀ e ∈ E, (a.block e : ℝ)^e ≠ 0 := fun e he =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (a.block_pos e he).ne')
  have hx := congrArg (fun n : ℕ => log n) a.decomp
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow] at hx
  rw [log_mul hw (Finset.prod_ne_zero_iff.mpr hp), Real.log_prod hp] at hx
  simp only [Real.log_pow] at hx
  linarith only [hx, log_natCast_nonneg a.rest]

theorem thinScoreLower {x r : ℕ} {E : Finset ℕ} (a : ThinFactors x E)
    (sub : E ⊆ Icc 2 r) (d s : ℕ) :
    d * thinPoints a - 4*(s : ℝ)^2 * log x ≤ thinWeight a d s := by
  calc
    _ ≤ d * thinPoints a - 4*(s : ℝ)^2 * (∑ e ∈ E, (e : ℝ) * log (a.block e)) :=
      sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (thinBudget a) (by positivity))
    _ ≤ _ := by
      unfold thinPoints thinWeight
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine sum_le_sum fun e he => ?_
      have he' : 1 ≤ e := le_trans (by decide : 1 ≤ (2 : ℕ)) (Finset.mem_Icc.mp (sub he)).1
      have h : (↑((e-1)*d : ℕ) : ℝ) ≤ ↑((e-1)*d-4*s^2*e : ℕ) + (↑(4*s^2*e : ℕ) : ℝ) := by
        exact_mod_cast (show (e-1)*d ≤ (e-1)*d-4*s^2*e + 4*s^2*e by omega)
      rw [Nat.cast_mul, Nat.cast_sub he', Nat.cast_one, Nat.cast_mul (4*s^2),
        Nat.cast_mul 4, Nat.cast_pow, Nat.cast_ofNat] at h
      rw [← mul_assoc, ← mul_assoc, ← sub_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (log_natCast_nonneg _)

private theorem reducedScalar {A j k N s d P H W : ℝ}
    (ha : 0 ≤ A) (ha' : A ≤ 1) (hk : 4 ≤ k) (hd : 0 ≤ d)
    (hh : 0 ≤ H) (hp : P ≤ 2*H) (hw : W ≤ (1-1/j)*H)
    (hc : N + 12*s^2 + 1 ≤ (2+1/j)*A*d) :
    d*P + (N-2*d)*H + 4*H/k ≤ A*d*(P+H-W) - 4*s^2*(P+H) := by
  have hw' := mul_le_mul_of_nonneg_left hw (show 0 ≤ A*d by positivity)
  have hslack := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ (1-A)*d+4*s^2 by have := sub_nonneg.mpr ha'; positivity)
  have hcost := mul_le_mul_of_nonneg_right hc hh
  have hk' : 4*H/k ≤ H := (div_le_iff₀ (by linarith : 0 < k)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_right hk hh])
  linarith only [hw', hslack, hcost, hk']

theorem constructReducedRows (t : Triple) (hab : t.a ≤ t.b) (hh : 2 ≤ t.H)
    {r D j k N d s : ℕ} (hr : 2 ≤ r) (hj : 2 ≤ j) (hk : 4 ≤ k) (κ : ℕ)
    (h : j*(r+1)*(N+12*s^2+1) ≤ (2*j+1)*(r-1)*d)
    (hw : t.deficit (1/(j : ℝ))) (sel : Selection t r D) :
    ReducedRows t r D d s k N κ := by
  obtain ⟨z, hs⟩ := sel
  refine ⟨z, ?_, secondRow t hab hh hk κ⟩
  let A := ((r : ℝ)-1)/(r+1)
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hj' : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hc : (N : ℝ)+12*s^2+1 ≤ (2+1/(j : ℝ))*A*d := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)] at h'
    unfold A
    field_simp
    linarith
  have ha : 0 < (t.a : ℝ) := by exact_mod_cast t.a_pos
  have hb : 0 < (t.b : ℝ) := by exact_mod_cast t.b_pos
  have hp : log ((t.a : ℝ)*t.b) ≤ 2*t.H := by
    rw [log_mul ha.ne' hb.ne', two_mul]
    apply add_le_add
    · exact log_le_log ha (by exact_mod_cast (show t.a ≤ t.c by rw [← t.sum]; omega))
    · exact log_le_log hb (by exact_mod_cast (show t.b ≤ t.c by rw [← t.sum]; omega))
  refine le_trans (reducedScalar (A := A) (k := k) (by
    exact div_nonneg (by linarith) (by positivity))
    ((div_le_iff₀ (by positivity : 0 < (r : ℝ)+1)).mpr (by linarith))
    (by exact_mod_cast hk) (by positivity) (log_natCast_nonneg _) hp hw hc) ?_
  have hsum := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) d)
  rw [log_mul (mul_pos ha hb).ne' t.c_pos.ne'] at hsum
  rw [log_mul ha.ne' hb.ne'] at hsum ⊢
  unfold A Triple.H
  linarith only [hsum, thinScoreLower z.a z.subset d s,
    thinScoreLower z.b z.subset d s, thinScoreLower z.c z.subset d s]

open WittABC.Height
set_option exponentiation.threshold 1000000

/-- Exact deletion count from the sum of the rational weights for H₁₆. -/
def H16count : ℕ := (1 + (weightBlock 56886 16 2).floor : ℤ).toNat

theorem count_eq : H16count = rowH16.deleted := by
  unfold H16count
  rw [deletionH16]
  rfl

/-- Conditional H₁₆ deduction via reduced rows. The upper bound for B is
at the reduced cost, while the scalar test still uses the original r. -/
theorem reduced525495 (t : Triple) (hab : t.a ≤ t.b) {k κ : ℕ} (hk : 4 ≤ k)
    {B : ℝ} (hb : 2 ≤ B) (hcost : B ≤ (2 : ℝ)^(rowH16.J rowH16.deleted))
    (sel : Selection t rowH16.r H16count)
    (exclude : B ≤ t.H →
      ¬ ReducedRows t rowH16.r rowH16.deleted rowH16.d rowH16.s k rowH16.N κ) :
    (t.c : ℝ) < max (tower 3 525.495) ((t.rad : ℝ) ^ (42/41 : ℝ)) := by
  rw [count_eq] at sel
  by_cases hd : t.deficit (1/42)
  · have scalar : 42*(rowH16.r+1)*(rowH16.N+12*rowH16.s^2+1) ≤
        (2*42+1)*(rowH16.r-1)*rowH16.d := by decide +kernel
    have ht : t.H < B := lt_of_not_ge fun hB =>
      exclude hB (constructReducedRows t hab (le_trans hb hB)
        (by decide +kernel : 2 ≤ rowH16.r) (by decide +kernel : 2 ≤ 42) hk κ scalar hd sel)
    have hu := fromIntegerCheck t.c_pos (lt_of_lt_of_le ht hcost) finiteH16.2.2.2
    apply lt_max_of_lt_left
    norm_num at hu ⊢
    exact hu
  · apply lt_max_of_lt_right
    rw [← log_lt_log_iff t.c_pos (rpow_pos_of_pos t.rad_pos _), log_rpow t.rad_pos]
    unfold Triple.deficit Triple.H Triple.W at hd
    linarith

#print axioms thinBudget
#print axioms thinScoreLower
#print axioms reducedScalar
#print axioms constructReducedRows
#print axioms count_eq
#print axioms reduced525495
end WittABC.Excess
