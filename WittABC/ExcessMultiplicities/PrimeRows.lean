import WittABC.ExcessMultiplicities.PrimeColumns
import Mathlib.Algebra.BigOperators.Field

/-!
Height §8.2, reduction at the two scalar margins of §7.2. The resulting
system is an instance of the Project 11 criterion at scale 4 log c.
The prime must avoid bc, and the same prime annihilates the whole space.
-/
noncomputable section
namespace WittABC.Excess.ReducedArray
open MvPolynomial Real Finset Arithmetic Project11

variable {t : Triple} {r D : ℕ} (z : ReducedArray t r D)

def value (j : ℕ) : z.Col → ℕ
  | .inl (i,e) => if j = 0 then (z.groups i).block e.val else 1
  | .inr l => if j = 0 then 1 else entry t l.succ

theorem eval_column (j : ℕ) (f : z.Col) :
    eval z.point (z.column j f) = (z.value j f : ℤ) := by
  rcases f with ⟨i,e⟩|l <;> by_cases hj : j = 0 <;>
    simp [column, value, hj, z.eval_summand, point, input]

theorem value_bounds (j : ℕ) (f : z.Col) : 0 < z.value j f ∧ z.value j f ≤ t.c := by
  have hc : 1 ≤ t.c := (entry_bounds t 2).1
  rcases f with ⟨i,e⟩|l <;> simp only [value] <;> split
  · exact z.input_bounds (.inr (.inr (i,e)))
  · exact ⟨by decide,hc⟩
  · exact ⟨by decide,hc⟩
  · exact entry_bounds t _

private theorem blocks_coprime (i j : Fin 3) (e f : ↥z.E)
    (hne : (i,e) ≠ (j,f)) :
    Nat.Coprime ((z.groups i).block e.val) ((z.groups j).block f.val) := by
  by_cases h : i = j
  · subst j
    exact (z.groups i).coprime _ e.property _ f.property
      (fun he => hne (congrArg (fun u => (i,u)) (Subtype.ext he)))
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact z.ab _ e.property _ f.property
  · exact z.ac _ e.property _ f.property
  · exact (z.ab _ f.property _ e.property).symm
  · exact (h rfl).elim
  · exact z.bc _ e.property _ f.property
  · exact (z.ac _ f.property _ e.property).symm
  · exact (z.bc _ f.property _ e.property).symm
  · exact (h rfl).elim

theorem row_coprime (j : ℕ) :
    Pairwise fun f g => IsCoprime (eval z.point (z.column j f)) (eval z.point (z.column j g)) := by
  intro f g h
  simp only [z.eval_column, Nat.isCoprime_iff_coprime]
  by_cases hj : j = 0
  · rcases f with ⟨i,e⟩|l <;> rcases g with ⟨k,f⟩|n <;> simp [value,hj]
    exact z.blocks_coprime i k e f (fun h' => h (congrArg Sum.inl h'))
  · rcases f with ⟨i,e⟩|l <;> rcases g with ⟨k,f⟩|n <;> simp [value,hj]
    fin_cases l <;> fin_cases n
    · exact (h rfl).elim
    · exact (pairwise t).2
    · exact (pairwise t).2.symm
    · exact (h rfl).elim

theorem multiplicity_le {d s k N κ : ℕ} (hd : 2*d ≤ N) (hkd : r*N ≤ k)
    (hkκ : 3*κ+2 ≤ k) (j : ℕ) (f : z.Col) : z.multiplicity d s κ j f ≤ k := by
  rcases f with ⟨i,e⟩|l <;> simp only [multiplicity] <;> split
  · have he := (mem_Icc.mp (z.subset e.property)).2
    exact le_trans (Nat.sub_le _ _) ((Nat.mul_le_mul (show e.val-1 ≤ r by omega)
      (show d ≤ N by omega)).trans hkd)
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact hkκ

theorem coordinate_height (hh : 0 < t.H) (i : z.Var) :
    intLogHeight (z.point i) ≤ z.weight i * (4*t.H) ∧ z.weight i ≤ 1/4 := by
  obtain ⟨hp,hi⟩ := z.input_bounds i
  rw [point, height_nat hp]
  have hl : log (z.input i) ≤ t.H :=
    log_le_log (by exact_mod_cast hp) (by exact_mod_cast hi)
  rcases i with j|v
  · simp only [weight, input] at hl ⊢
    rw [div_mul_cancel₀ _ (by positivity : 4*t.H ≠ 0), div_le_iff₀ (by positivity : 0 < 4*t.H)]
    exact ⟨le_rfl, by linarith⟩
  · simp only [weight]
    constructor <;> linarith

theorem weight_nonneg (i : z.Var) : 0 ≤ z.weight i := by
  rcases i with j|v
  · exact div_nonneg (log_natCast_nonneg _) (mul_nonneg (by norm_num) (log_natCast_nonneg _))
  · exact show (0:ℝ) ≤ 1/4 by norm_num

private theorem score_at_zero (d s κ : ℕ) :
    (∑ f : z.Col, z.multiplicity d s κ 0 f * (log (z.value 0 f) / (4*t.H))) =
      (thinWeight z.a d s + thinWeight z.b d s + thinWeight z.c d s) / (4*t.H) := by
  have h (i : Fin 3) :
      (∑ e : ↥z.E, z.multiplicity d s κ 0 (.inl (i,e)) *
        (log (z.value 0 (.inl (i,e))) / (4*t.H))) =
      thinWeight (z.groups i) d s / (4*t.H) := by
    rw [thinWeight, ← Finset.sum_coe_sort z.E, Finset.sum_div]
    simp only [value, multiplicity, ite_true, mul_div_assoc]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, h, h, h]
  simp only [multiplicity, ite_true, Nat.cast_zero, zero_mul, sum_const_zero, add_zero,
    ← add_div]
  rfl

private theorem score_at_one (d s κ : ℕ) :
    (∑ f : z.Col, z.multiplicity d s κ 1 f * (log (z.value 1 f) / (4*t.H))) =
      (3*(κ : ℝ)+2) * log ((t.b : ℝ)*t.c) / (4*t.H) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    log_mul (Nat.cast_ne_zero.mpr t.b_pos.ne') t.c_pos.ne']
  simp [value, multiplicity, entry]
  ring

set_option maxHeartbeats 800000

/-- The two row margins are precisely the inequalities in ReducedRows. -/
theorem valid {d s k N κ : ℕ} (hh : 0 < t.H) (hd : 2*d ≤ N)
    (hk : r^2+1 ≤ k) (hkd : r*N ≤ k) (hkκ : 3*κ+2 ≤ k)
    (h0 : d * log ((t.a : ℝ)*t.b) + ((N : ℝ)-2*d)*t.H + 4*t.H/k ≤
      thinWeight z.a d s + thinWeight z.b d s + thinWeight z.c d s)
    (h1 : 2*(2*(κ : ℝ)+1)*t.H + 4*t.H/k ≤ (3*(κ : ℝ)+2) * log ((t.b : ℝ)*t.c)) :
    (z.system d s N κ).Valid 2 k (4*t.H) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkpos : (0:ℝ) < k := by linarith
  have hc : 0 < t.c := (entry_bounds t 2).1
  have ha : 0 < (t.a:ℝ) := by exact_mod_cast t.a_pos
  have hb : 0 < (t.b:ℝ) := by exact_mod_cast t.b_pos
  have hj : 0 < 4*t.H := by positivity
  constructor
  · exact z.coordinate_height hh
  · intro i
    exact ⟨smallCoeffs ((z.degree_relation i).trans hk) (z.coeff_relation i) hj.le,
      z.eval_relation i⟩
  · intro j _ f
    refine ⟨smallCoeffs ((z.degree_column j f).trans (by omega)) (z.coeff_column j f) hj.le,
      z.multiplicity_le hd hkd hkκ j f, ?_⟩
    obtain ⟨hp,hle⟩ := z.value_bounds j f
    simp only [system, z.eval_column, height_nat hp]
    have hl : log (z.value j f) ≤ t.H :=
      log_le_log (by exact_mod_cast hp) (by exact_mod_cast hle)
    exact ⟨by exact_mod_cast hp, by linarith⟩
  · exact fun j _ => z.row_coprime j
  · intro j hj'
    have hev (f) := height_nat (z.value_bounds j f).1
    simp only [system, z.eval_column, hev]
    have hcases : j = 0 ∨ j = 1 := by omega
    rcases hcases with rfl | rfl
    · rw [z.score_at_zero, cap, ite_eq_left rfl]
      constructor
      · have hnd : 0 ≤ (N:ℝ)-2*d := sub_nonneg.mpr (by exact_mod_cast hd)
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg (div_nonneg (log_natCast_nonneg _) hj.le)
            (div_nonneg (log_natCast_nonneg _) hj.le))) (div_nonneg hnd (by norm_num))
      · rw [le_div_iff₀ hj]
        rw [log_mul ha.ne' hb.ne'] at h0
        refine le_trans (le_of_eq ?_) h0
        field_simp
    · rw [z.score_at_one, cap, ite_eq_right (by decide : (1:ℕ) ≠ 0)]
      refine ⟨by positivity, ?_⟩
      rw [le_div_iff₀ hj]
      refine le_trans (le_of_eq ?_) h1
      field_simp
      ring
  · exact Int.ofNat_ne_zero.mpr (Nat.mul_pos t.b_pos hc).ne'
  · change intLogHeight ((t.b * t.c : ℕ) : ℤ) ≤ (k:ℝ) * (4*t.H)
    rw [height_nat (Nat.mul_pos t.b_pos hc), Nat.cast_mul, log_mul hb.ne' t.c_pos.ne']
    have hbc : log t.b ≤ t.H :=
      log_le_log hb (by exact_mod_cast (entry_bounds t 1).2)
    have hcost := mul_le_mul_of_nonneg_right hk' hj.le
    unfold Triple.H at *
    linarith

#print axioms eval_column
#print axioms value_bounds
#print axioms row_coprime
#print axioms multiplicity_le
#print axioms coordinate_height
#print axioms weight_nonneg
#print axioms valid
end WittABC.Excess.ReducedArray
