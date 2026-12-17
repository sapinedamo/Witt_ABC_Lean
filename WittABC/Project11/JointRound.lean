import WittABC.Project11.RankH16

/-!
S. Pineda Montoya, Height §6, the strict joint event and cor:alt-mesh.
All slots are indexed by natural numbers, with the positive slots in [1,s).
-/
noncomputable section
namespace WittABC.Project11.JointRound
open Finset Real WittABC.H16 WittABC.Height WittABC.Project11.Signed
open ReflectionH16
set_option maxHeartbeats 1300000

variable {p s N k : ℕ} [NeZero s]

def width (p : ℕ) (B : ℝ) (i : ℕ) := (p:ℝ)^i/B
def left (p : ℕ) (B : ℝ) (u : Profile s k) (i : ℕ) := (entry u i:ℝ)*width p B i

def Box (p : ℕ) (B : ℝ) (u : Profile s k) (z : ℕ → ℝ) : Prop :=
  ∀ i ∈ Ico 1 s, left p B u i ≤ z i ∧ z i < left p B u i + width p B i

def Event (s N k : ℕ) (z : ℕ → ℝ) : Prop :=
  (∑ i ∈ Ico 1 s, z i) ≤ k/bed s N ∧
  k/bed s N + 1.1751 + centre s N k + 1/10^14 <
    (∑ i ∈ Ico 1 s, z i) + ∑ i ∈ indices, (z (2*i) - z i/2)

theorem slots_sum {M : Type} [AddCommMonoid M] (s : ℕ) [NeZero s] (f : ℕ → M)
    (h0 : f 0 = 0) : ∑ i : Fin s, f i.val = ∑ i ∈ Ico 1 s, f i := by
  rw [Fin.sum_univ_eq_sum_range f]
  simpa [h0] using (sum_range_add_sum_Ico f (NeZero.one_le : 1 ≤ s)).symm

theorem entry_val (u : Profile s k) (i : Fin s) : entry u i.val = (u i).val := by
  simp [entry, i.isLt]

theorem entry_base (u : Profile s k) : entry u 0 = 0 :=
  (entry_val u 0).trans (UniH16.base_zero u)

theorem sum_left (p : ℕ) (B : ℝ) (u : Profile s k) :
    (∑ i ∈ Ico 1 s, left p B u i) = heightWeight p u / B := by
  rw [← slots_sum _ _ (by simp [left,entry_base])]
  unfold heightWeight
  rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [left, entry_val, width, div_eq_mul_inv, mul_assoc]

private theorem floor_term (p : ℕ) {B : ℝ} (hB : 0 < B) (u : Profile s k) (i : ℕ) :
    left p B u (2*i) - left p B u i/2 ≤
      (p:ℝ)^(2*i)*((entry u (2*i):ℝ) - ((entry u i/(2*p^i):ℕ):ℝ))/B := by
  have hf : ((entry u i/(2*p^i):ℕ):ℝ)*(2*(p:ℝ)^i) ≤ entry u i := by
    exact_mod_cast Nat.div_mul_le_self (entry u i) (2*p^i)
  have hh := mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (p:ℝ)^i)
  unfold left width
  rw [two_mul i, pow_add]
  field_simp
  linarith

omit [NeZero s] in
private theorem double_cost {B : ℝ} (hB : 0 < B) (hs : 47 ≤ s) (p : ℕ) :
    (∑ i ∈ indices, width p B (2*i)) ≤ ∑ i ∈ Ico 1 s, width p B i := by
  have hi : Set.InjOn (2 * · : ℕ → ℕ) ↑indices := by
    intro i _ j _ h
    change 2*i = 2*j at h
    omega
  rw [← sum_image hi]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold width; positivity)
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨hl,hu⟩ := pairs.2.2.2 i hi
  exact mem_Ico.mpr ⟨by omega,by omega⟩

private theorem test_eq (s N k : ℕ) (hb : 0 < bed s N) :
    (2*(k:ℝ)-test s N 0 0 2)/bed s N = k/bed s N + 1.1751 + centre s N k := by
  norm_num [test,centre]
  field_simp
  ring

theorem reject_of_box {z : ℕ → ℝ} {u : Profile s k} (hs : 47 ≤ s)
    (hb : 0 < bed s N) (hm : 2*(∑ i ∈ Ico 1 s, width p (bed s N) i) < 1/10^14)
    (he : Event s N k z) (hx : Box p (bed s N) u z) : rejected p N u := by
  let B := bed s N
  have h1 : (∑ i ∈ Ico 1 s, z i) ≤ heightWeight p u/B + ∑ i ∈ Ico 1 s, width p B i := by
    rw [← sum_left, ← sum_add_distrib]
    exact sum_le_sum fun i hi => (hx i hi).2.le
  have h2 : (∑ i ∈ indices, (z (2*i) - z i/2)) ≤
      (∑ i ∈ indices, (p:ℝ)^(2*i) *
       ((entry u (2*i):ℝ)-((entry u i/(2*p^i):ℕ):ℝ)))/B + ∑ i ∈ Ico 1 s, width p B i := by
    apply le_trans _ (add_le_add le_rfl (double_cost hb hs p))
    rw [div_eq_mul_inv, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hl,hu⟩ := pairs.2.2.2 i hi
    rw [← div_eq_mul_inv]
    have hl' := (hx i (mem_Ico.mpr ⟨by omega,by omega⟩)).1
    have hu' := (hx (2*i) (mem_Ico.mpr ⟨by omega,by omega⟩)).2
    linarith only [hl',hu',floor_term p hb u i]
  constructor
  · apply (div_le_div_iff_of_pos_right hb).mp
    rw [← sum_left]
    exact le_trans (sum_le_sum fun i hi => (hx i hi).1) he.1
  · apply (div_lt_div_iff_of_pos_right hb).mp
    rw [test_eq _ _ _ hb, reflected, add_div]
    unfold B at h1 h2
    linarith only [h1,h2,he.2,hm]

set_option maxRecDepth 4096 in
theorem mesh {p : ℕ} [Fact p.Prime] (hr : rowH16.r < p) :
    let s := rowH16.s
    let N := rowH16.N*p^(s-1)/3
    2*(∑ i ∈ Ico 1 s, width p (bed s N) i) < 1/10^14 := by
  intro s N
  obtain ⟨_,_,_,hm,he,_,ht,_⟩ := mesh_losses hr
  rw [sum_Ico_eq_sum_range]
  simp only [width, add_comm 1]
  exact (mul_lt_mul_of_pos_left (hm.trans_eq he) (by norm_num : (0:ℝ) < 2)).trans ht

set_option maxRecDepth 4096 in
theorem reject_h16 {p : ℕ} [Fact p.Prime] [NeZero rowH16.s] (hr : rowH16.r < p)
    {u : Profile rowH16.s k} {z : ℕ → ℝ} :
    let s := rowH16.s
    let N := rowH16.N*p^(s-1)/3
    Event s N k z → Box p (bed s N) u z → rejected p N u :=
  reject_of_box (by decide +kernel) (mesh_losses hr).2.1 (mesh hr)

#print axioms slots_sum
#print axioms entry_val
#print axioms entry_base
#print axioms sum_left
#print axioms reject_of_box
#print axioms mesh
#print axioms reject_h16
end WittABC.Project11.JointRound
