import WittABC.H16.FormsQuintic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integral comparison for a finite mesh

Height, prop:fourpairs and cor:alt-mesh. A monotone control bounds the
oscillation in each closed cell, so jumps at mesh points are included.
The extra sample at the right endpoint is charged separately.
-/
noncomputable section
namespace WittABC.Project11.MeshIntegral
open MeasureTheory Finset WittABC.H16
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- A uniform bound and a monotone function dominating every increment. -/
def Span (f : ℝ → ℝ) (M V : ℝ) : Prop :=
  (∀ x, |f x| ≤ M) ∧ ∃ g : ℝ → ℝ, ∀ x y, x ≤ y →
    |f y-f x| ≤ g y-g x ∧ g y-g x ≤ V

variable {f h : ℝ → ℝ} {M V N W : ℝ}

theorem Span.nonneg (hf : Span f M V) : 0 ≤ M :=
  (abs_nonneg _).trans (hf.1 0)

theorem Span.mono (hf : Span f M V) (hm : M ≤ N) (hv : V ≤ W) : Span f N W := by
  obtain ⟨hb,g,hg⟩ := hf
  exact ⟨fun x => (hb x).trans hm, g, fun x y hxy =>
    ⟨(hg x y hxy).1, (hg x y hxy).2.trans hv⟩⟩

theorem Span.of_mono (hf : Monotone f) {a b : ℝ}
    (h : ∀ x, a ≤ f x ∧ f x ≤ b) : Span f (max (-a) b) (b-a) := by
  refine ⟨fun x => abs_le.mpr ⟨?_, (h x).2.trans (le_max_right _ _)⟩, f, ?_⟩
  · linarith only [(h x).1, le_max_left (-a) b]
  intro x y hxy
  rw [abs_of_nonneg (sub_nonneg.mpr (hf hxy))]
  exact ⟨le_rfl, sub_le_sub (h y).2 (h x).1⟩

theorem Span.of_anti (hf : Antitone f) {a b : ℝ}
    (h : ∀ x, a ≤ f x ∧ f x ≤ b) : Span f (max (-a) b) (b-a) := by
  refine ⟨fun x => abs_le.mpr ⟨?_, (h x).2.trans (le_max_right _ _)⟩, fun x => -f x, ?_⟩
  · linarith only [(h x).1, le_max_left (-a) b]
  intro x y hxy
  rw [abs_of_nonpos (sub_nonpos.mpr (hf hxy))]
  constructor <;> linarith only [(h x).2,(h y).1]

theorem Span.const (c : ℝ) : Span (fun _ => c) |c| 0 :=
  ⟨fun _ => le_rfl, fun _ => 0, by intros; simp⟩

theorem Span.reflect (hf : Span f M V) : Span (fun x => f (-x)) M V := by
  obtain ⟨hb,g,hg⟩ := hf
  refine ⟨fun _ => hb _, fun x => -g (-x), ?_⟩
  intro x y hxy
  rw [abs_sub_comm]
  obtain ⟨hl,hu⟩ := hg _ _ (neg_le_neg hxy)
  constructor <;> linarith

theorem Span.add (hf : Span f M V) (hh : Span h N W) :
    Span (fun x => f x+h x) (M+N) (V+W) := by
  obtain ⟨hb,g,hg⟩ := hf
  obtain ⟨hc,k,hk⟩ := hh
  refine ⟨fun x => (abs_add_le _ _).trans (add_le_add (hb x) (hc x)), fun x => g x+k x, ?_⟩
  intro x y hxy
  obtain ⟨a,b⟩ := hg x y hxy
  obtain ⟨c,d⟩ := hk x y hxy
  rw [show f y+h y-(f x+h x)=f y-f x+(h y-h x) by ring]
  constructor
  · exact (abs_add_le _ _).trans (by linarith only [a,c])
  · linarith

theorem Span.neg (hf : Span f M V) : Span (fun x => -f x) M V := by
  obtain ⟨hb,g,hg⟩ := hf
  refine ⟨fun x => by rw [abs_neg]; exact hb _, g, ?_⟩
  intro x y hxy
  simpa only [neg_sub_neg,abs_sub_comm] using hg x y hxy

theorem Span.sub (hf : Span f M V) (hh : Span h N W) :
    Span (fun x => f x-h x) (M+N) (V+W) := hf.add hh.neg

theorem Span.mul (hf : Span f M V) (hh : Span h N W) :
    Span (fun x => f x*h x) (M*N) (M*W+N*V) := by
  have hm := hf.nonneg
  have hn := hh.nonneg
  obtain ⟨hb,g,hg⟩ := hf
  obtain ⟨hc,k,hk⟩ := hh
  refine ⟨fun x => by rw [abs_mul]; exact mul_le_mul (hb x) (hc x) (abs_nonneg _) hm,
    fun x => M*k x+N*g x, ?_⟩
  intro x y hxy
  obtain ⟨a,b⟩ := hg x y hxy
  obtain ⟨c,d⟩ := hk x y hxy
  constructor
  · rw [show f y*h y-f x*h x = f y*(h y-h x)+h x*(f y-f x) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul (hb y) c (abs_nonneg _) hm)
      (mul_le_mul (hc x) a (abs_nonneg _) hn)).trans (by linarith)
  · linarith only [mul_le_mul_of_nonneg_left b hn,mul_le_mul_of_nonneg_left d hm]

theorem Span.positive (hf : Span f M V) : Span (fun x => max (f x) 0) M V := by
  have hm := hf.nonneg
  obtain ⟨hb,g,hg⟩ := hf
  refine ⟨fun x => ?_, g, ?_⟩
  · rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hb x)) hm
  intro x y hxy
  obtain ⟨a,b⟩ := hg x y hxy
  refine ⟨?_,b⟩
  rw [abs_le] at a ⊢
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem Span.switch (P : ℝ → Prop) [DecidablePred P]
    (hP : ∀ x y, x ≤ y → P y → P x) (hf : Span f M V) (hh : Span h N W) :
    Span (fun x => if P x then f x else h x) (max M N) (V+W+M+N) := by
  have hm := hf.nonneg
  have hn := hh.nonneg
  obtain ⟨hb,g,hg⟩ := hf
  obtain ⟨hc,k,hk⟩ := hh
  refine ⟨fun x => ?_, fun x => g x+k x+(if P x then 0 else M+N), ?_⟩
  · dsimp only
    split
    · exact (hb x).trans (le_max_left _ _)
    · exact (hc x).trans (le_max_right _ _)
  intro x y hxy
  obtain ⟨a,b⟩ := hg x y hxy
  obtain ⟨c,d⟩ := hk x y hxy
  have h1 := (abs_nonneg _).trans a
  have h2 := (abs_nonneg _).trans c
  have h3 := (abs_sub _ _).trans (add_le_add (hc y) (hb x))
  dsimp only
  by_cases hy : P y
  · rw [ite_eq_left hy, ite_eq_left (hP x y hxy hy), ite_eq_left hy, ite_eq_left (hP x y hxy hy)]
    constructor <;> linarith
  by_cases hx : P x
  · rw [ite_eq_right hy, ite_eq_left hx, ite_eq_right hy, ite_eq_left hx]
    constructor <;> linarith
  · rw [ite_eq_right hy, ite_eq_right hx, ite_eq_right hy, ite_eq_right hx]
    constructor <;> linarith

theorem Span.integrable (hf : Span f M V) (a b : ℝ) : IntervalIntegrable f volume a b := by
  obtain ⟨_,g,hg⟩ := hf
  have hgm : Monotone g := by
    intro x y hxy
    exact sub_nonneg.mp ((abs_nonneg _).trans (hg x y hxy).1)
  have hfm : Monotone (fun x => f x+g x) := by
    intro x y hxy
    linarith only [(abs_le.mp (hg x y hxy).1).1]
  have he : f = (fun x => f x+g x) - g := by ext x; simp
  rw [he]
  exact hfm.intervalIntegrable.sub hgm.intervalIntegrable

/-- Left samples at the N cells, plus the explicit right endpoint. -/
theorem mesh_lower {s n : ℕ} (hb : 0 < bed s n) (hf : Span f M V) :
    (∫ x in -scale s..scale s, f x) - (M+V)/bed s n ≤
      (∑ k ∈ range (n+1), f (centre s n k))/bed s n := by
  let a := centre s n
  have hn : (n:ℝ) = 2*scale s*bed s n := by
    have hl : scale s ≠ 0 := by intro h; simp [bed,h] at hb
    exact (mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hl)).symm
  have h0 : a 0 = -scale s := by
    unfold a centre
    rw [div_eq_iff hb.ne', Nat.cast_zero, hn]
    ring
  have hN : a n = scale s := by
    unfold a centre
    rw [div_eq_iff hb.ne', hn]
    ring
  have ha : Monotone a := by
    intro i j hij
    exact div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr hij) le_rfl) hb.le
  have hint := hf.integrable
  obtain ⟨hf,g,hg⟩ := hf
  have cell (k : ℕ) : (∫ x in a k..a (k+1), f x) ≤
      (f (a k) + (g (a (k+1))-g (a k))) * (bed s n)⁻¹ := by
    have hstep : a (k+1) - a k = (bed s n)⁻¹ := by
      unfold a centre
      rw [Nat.cast_add, Nat.cast_one]
      ring
    apply le_trans (b := ∫ _x in a k..a (k+1), f (a k) + (g (a (k+1))-g (a k))) ?_ ?_
    · refine intervalIntegral.integral_mono_on (ha (Nat.le_succ k))
        (hint _ _) intervalIntegrable_const ?_
      intro x hx
      have hx1 := (abs_le.mp (hg _ _ hx.1).1).2
      have hx2 := (abs_nonneg _).trans (hg _ _ hx.2).1
      linarith only [hx1,hx2]
    rw [intervalIntegral.integral_const, smul_eq_mul, hstep, mul_comm]
  have total := sum_le_sum (s := range n) (fun k _ => cell k)
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := a) (fun _ _ => hint _ _),
    ← sum_mul, sum_add_distrib, sum_range_sub (fun k => g (a k)), h0, hN] at total
  have hend := (abs_le.mp (hf (a n))).1
  have hdiff := (hg _ _ (ha (Nat.zero_le n))).2
  rw [h0,hN] at hdiff
  rw [sum_range_succ, div_eq_mul_inv, div_eq_mul_inv]
  change _ ≤ ((∑ k ∈ range n, f (a k))+f (a n)) * _
  linarith only [total,mul_le_mul_of_nonneg_right hdiff (inv_pos.mpr hb).le,
    mul_le_mul_of_nonneg_right hend (inv_pos.mpr hb).le]

#print axioms Span.nonneg
#print axioms Span.mono
#print axioms Span.of_mono
#print axioms Span.of_anti
#print axioms Span.const
#print axioms Span.reflect
#print axioms Span.add
#print axioms Span.neg
#print axioms Span.sub
#print axioms Span.mul
#print axioms Span.positive
#print axioms Span.switch
#print axioms Span.integrable
#print axioms mesh_lower

end WittABC.Project11.MeshIntegral
