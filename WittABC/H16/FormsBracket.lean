import WittABC.H16.FormsProduct
import WittABC.RankBounds.Three

/-! Finite Abel summation for the weighted dimension count in Transport A.1.
The loss above the cutoff is evaluated on the ambient space. -/
noncomputable section
namespace WittABC.H16
open Module Finset Real

def bracket (q : ℝ) (m : ℕ) (u : ℕ → ℝ) :=
  ∑ l ∈ range m, q^l * (u (l+1) - u l)

theorem bracket_mono {u v : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q) (hle : q ≤ 1)
    (hu : u 0 = v 0) (h : ∀ l, u l ≤ v l) (m : ℕ) : bracket q m u ≤ bracket q m v := by
  have hm (n : ℕ) : bracket q n u + q^n * (v n - u n) ≤ bracket q n v := by
    induction n with
    | zero => simp [bracket,hu]
    | succ n ih =>
      have h1 := mul_le_mul_of_nonneg_left hle (pow_nonneg hq n)
      rw [← pow_succ, mul_one] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (h (n+1)))
      unfold bracket at *
      rw [sum_range_succ, sum_range_succ]
      linarith only [ih,h2]
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (pow_nonneg hq m) (sub_nonneg.mpr (h m)))) (hm m)

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (F : ℕ → Submodule K V)

def cumulative (A : Submodule K V) (l : ℕ) : ℝ := finrank K (A ⊓ F l : Submodule K V)

def signedCount (A B C : Submodule K V) (q : ℝ) (m : ℕ) : ℝ :=
  bracket q m (cumulative F (A ⊓ B)) + bracket q m (cumulative F (A ⊓ C))
    - bracket q m (cumulative F A)

theorem signed_le (A B C : Submodule K V) (h0 : F 0 = ⊥)
    {q : ℝ} (hq : 0 ≤ q) (hle : q ≤ 1) (m : ℕ) :
    signedCount F A B C q m ≤ bracket q m (cumulative F (A ⊓ B ⊓ C)) := by
  let u : ℕ → ℝ := fun l => cumulative F (A ⊓ B) l + cumulative F (A ⊓ C) l -
    cumulative F A l
  have he : signedCount F A B C q m = bracket q m u := by
    unfold signedCount bracket
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl (fun _ _ => ?_)
    unfold u
    ring
  rw [he]
  have hz (W : Submodule K V) : cumulative F W 0 = 0 := by
    have hz' : W ⊓ F 0 = ⊥ := by rw [h0,inf_bot_eq]
    exact (congrArg (fun S : Submodule K V => (finrank K S : ℝ)) hz').trans (by simp)
  apply bracket_mono hq hle (by simp [u,hz])
  intro l
  obtain ⟨heq,hg,ht⟩ := RankBounds.threeKernels (A ⊓ F l) B C
  have hx : RankBounds.beta (A ⊓ F l) B C ≤
      (finrank K (A ⊓ F l ⊓ B ⊓ C : Submodule K V) : ℤ) := by omega
  unfold RankBounds.beta at hx
  rw [inf_right_comm A (F l) B, inf_right_comm (A ⊓ B) (F l) C,
    inf_right_comm A (F l) C] at hx
  have hr := Int.cast_le (R := ℝ) |>.mpr hx
  push_cast at hr
  exact hr

theorem increment_le (A : Submodule K V) (hF : Monotone F) (l : ℕ) :
    cumulative F A (l+1) - cumulative F A l ≤
      (finrank K (F (l+1)):ℝ) - finrank K (F l) := by
  have hl : (A ⊓ F (l+1)) ⊔ F l ≤ F (l+1) :=
    sup_le inf_le_right (hF (Nat.le_succ _))
  have hh := Submodule.finrank_mono hl
  have hd := (A ⊓ F (l+1) : Submodule K V).finrank_sup_add_finrank_inf_eq (F l)
  rw [inf_assoc, inf_eq_right.mpr (hF (Nat.le_succ _))] at hd
  have hn : finrank K (A ⊓ F (l+1) : Submodule K V) + finrank K (F l) ≤
      finrank K (F (l+1)) + finrank K (A ⊓ F l : Submodule K V) := by omega
  unfold cumulative
  have hr := (Nat.cast_le (α := ℝ)).mpr hn
  push_cast at hr
  linarith only [hr]

/-- The actual ambient bracket at the tilted parameter in A.1. -/
def highCharge (B E : ℝ) (m : ℕ) :=
  exp (-0.015*E/B) * bracket (exp (-0.985/B)) m (fun l => finrank K (F l))

theorem high_le (A : Submodule K V) (hF : Monotone F) {B E : ℝ} (hb : 0 < B)
    (m : ℕ) (hm : ∀ l : ℕ, (l:ℝ) ≤ E → A ⊓ F (l+1) = ⊥) :
    bracket (exp (-1/B)) m (cumulative F A) ≤ highCharge F B E m := by
  unfold highCharge bracket
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  rw [← mul_assoc]
  have hr : 0 ≤ (finrank K (F (l+1)):ℝ) - finrank K (F l) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono (hF (Nat.le_succ _))))
  by_cases h : (l:ℝ) ≤ E
  · apply le_trans _ (mul_nonneg (by positivity) hr)
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    unfold cumulative
    rw [hm l h]
    simp
  · apply le_trans (mul_le_mul_of_nonneg_left (increment_le F A hF l) (by positivity))
    apply mul_le_mul_of_nonneg_right _ hr
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    field_simp
    linarith

theorem findLow (A B C : Submodule K V) (h0 : F 0 = ⊥) (hF : Monotone F)
    {b E : ℝ} (hb : 0 < b) (m : ℕ)
    (hs : highCharge F b E m < signedCount F A B C (exp (-1/b)) m) :
    ∃ l : ℕ, (l:ℝ) ≤ E ∧ ∃ x : V, x ≠ 0 ∧ x ∈ A ∧ x ∈ B ∧ x ∈ C ∧ x ∈ F (l+1) := by
  by_contra h
  apply hs.not_ge
  have hq : exp (-1/b) ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hb.le)
  apply le_trans (signed_le F A B C h0 (Real.exp_pos _).le hq m)
  apply high_le F _ hF hb
  intro l hl
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  by_contra hn
  exact h ⟨l,hl,x,hn,hx.1.1.1,hx.1.1.2,hx.1.2,hx.2⟩

#print axioms bracket_mono
#print axioms signed_le
#print axioms increment_le
#print axioms high_le
#print axioms findLow
end WittABC.H16
