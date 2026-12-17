import WittABC.Project11.JointListH16

/-! Positive iterated integrals dominated by a finite covering by half-open boxes. -/
noncomputable section
namespace WittABC.Project11.Joint
open Finset Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open MeasureTheory WittABC.Project11.Moment
open scoped ENNReal

open scoped Classical
variable {ι : Type}
def slots (L : List Slot) := (L.map Slot.j).toFinset

def prob (j : ℕ) (u v : ℝ) := exp (-(j:ℝ)*u) - exp (-(j:ℝ)*v)
def cell (q : Slot) (u v : ℝ) : ℝ → ℝ≥0∞ :=
  (Set.Ico (u/q.scale) (v/q.scale)).indicator (fun t => ENNReal.ofReal (weight q.rate t))

theorem cell_meas (q : Slot) (u v : ℝ) : Measurable (cell q u v) :=
  Measurable.indicator (by unfold weight; fun_prop) measurableSet_Ico

theorem cell_integral {q : Slot} (hq : q.Valid) {u v : ℝ} (huv : u ≤ v) :
    (∫⁻ t, cell q u v t) = ENNReal.ofReal (prob q.j u v) := by
  have hab := div_le_div_of_nonneg_right huv hq.1.le
  have hw : IntegrableOn (weight q.rate) (Set.Ioc (u/q.scale) (v/q.scale)) :=
    (Continuous.integrableOn_Icc (by unfold weight; fun_prop)).mono_set Set.Ioc_subset_Icc_self
  have ha (a : ℝ) : -((q.rate:ℝ)/3)*(a/q.scale) = -(q.j:ℝ)*a := by
    rw [← hq.2.2.1]
    have hs := hq.1
    field_simp
  unfold cell
  rw [lintegral_indicator measurableSet_Ico, Measure.restrict_congr_set (μ := volume) Ico_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hw (Filter.Eventually.of_forall
      (fun t => by unfold weight; positivity)), ← intervalIntegral.integral_of_le hab,
    density_int _ _ hq.2.1, ha, ha, prob]

def Covered (L : List Slot) (T : Finset ι) (A B : ι → ℕ → ℝ) (x d : ℝ) : Prop :=
  ∀ z : ℕ → ℝ, (∀ i ∈ slots L, 0 ≤ z i) → (∑ i ∈ slots L, z i) ≤ x+d →
    x+2*d < ∑ i ∈ slots L, slope i * z i →
    ∃ k ∈ T, ∀ i ∈ slots L, A k i ≤ z i ∧ z i < B k i

def eligible (q : Slot) (T : Finset ι) (A B : ι → ℕ → ℝ) (t : ℝ) :=
  T.filter (fun k => A k q.j ≤ q.scale*t ∧ q.scale*t < B k q.j)

theorem covered_tail {q : Slot} {L : List Slot} {T : Finset ι} {A B : ι → ℕ → ℝ}
    {x d t : ℝ} (hq : q.Valid) (ht : 0 < t) (hn : q.j ∉ slots L)
    (hc : Covered (q :: L) T A B x d) :
    Covered L (eligible q T A B t) A B (x-q.a*t) (d+q.b*t) := by
  intro z hz hu hv
  let w := Function.update z q.j (q.scale*t)
  have hw : w q.j = q.scale*t := Function.update_self _ _ _
  have he (i) (hi : i ∈ slots L) : w i = z i :=
    Function.update_of_ne (fun e : i = q.j => hn (e ▸ hi)) _ _
  have hh : slots (q :: L) = insert q.j (slots L) := by simp [slots]
  unfold Covered at hc
  rw [hh] at hc
  obtain ⟨k,hk,hb⟩ := hc w (by
    intro i hi
    rcases mem_insert.mp hi with h|h
    · rw [h,hw]; exact (mul_pos hq.1 ht).le
    · rw [he i h]; exact hz _ h)
    (by
      rw [sum_insert hn, hw, sum_congr rfl (fun i hi => he i hi)]
      unfold Slot.scale
      linarith only [hu])
    (by
      rw [sum_insert hn, hw, sum_congr rfl (fun i hi => congrArg (slope i * ·) (he i hi)),
        ← mul_assoc, ← hq.2.2.2]
      linarith only [hv])
  refine ⟨k,mem_filter.mpr ⟨hk, ?_⟩, fun i hi => ?_⟩
  · simpa only [hw] using hb q.j (mem_insert_self _ _)
  · simpa only [he i hi] using hb i (mem_insert_of_mem hi)

theorem boxes {L : List Slot} (hv : ∀ q ∈ L, Slot.Valid q) (hn : (L.map Slot.j).Nodup)
    {T : Finset ι} {A B : ι → ℕ → ℝ} (hab : ∀ k i, A k i ≤ B k i) {x d : ℝ}
    (hc : Covered L T A B x d) :
    run L x d ≤ ∑ k ∈ T, ∏ j ∈ slots L, ENNReal.ofReal (prob j (A k j) (B k j)) := by
  induction L generalizing T x d with
  | nil =>
    change empty x d ≤ _
    unfold empty
    split
    · rename_i h
      obtain ⟨k,hk,_⟩ := hc (fun _ => 0) (by simp) (by simpa [slots] using h.1)
        (by simpa [slots] using h.2)
      apply le_trans _ (single_le_sum (f := fun k => ∏ j ∈ slots [],
        ENNReal.ofReal (prob j (A k j) (B k j))) (fun _ _ => zero_le) hk)
      simp [slots]
    · exact zero_le
  | cons q l ih =>
    have hq := hv q List.mem_cons_self
    rw [List.map_cons,List.nodup_cons] at hn
    have hn' : q.j ∉ slots l := by simpa [slots] using hn.1
    let P (k : ι) := ∏ i ∈ slots l, ENNReal.ofReal (prob i (A k i) (B k i))
    let F (k : ι) (t : ℝ) := cell q (A k q.j) (B k q.j) t * P k
    change (∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (weight q.rate t) *
      run l (x-q.a*t) (d+q.b*t)) ≤ _
    apply le_trans (b := ∫⁻ t in Set.Ioi (0:ℝ), ∑ k ∈ T, F k t)
    · apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      have h := ih (fun v h => hv _ (List.mem_cons_of_mem _ h)) hn.2 (covered_tail hq ht hn' hc)
      refine le_trans (mul_le_mul_right h _) ?_
      change ENNReal.ofReal (weight q.rate t) * (∑ k ∈ eligible q T A B t, P k) ≤ _
      rw [eligible,mul_sum,sum_filter]
      refine sum_le_sum fun k _ => ?_
      split
      · rename_i hk
        have ht' : t ∈ Set.Ico (A k q.j/q.scale) (B k q.j/q.scale) :=
          ⟨(div_le_iff₀ hq.1).mpr (by rw [mul_comm]; exact hk.1),
            (lt_div_iff₀ hq.1).mpr (by rw [mul_comm]; exact hk.2)⟩
        unfold F cell
        rw [Set.indicator_of_mem ht']
      · exact zero_le
    · apply le_trans (b := ∫⁻ t, ∑ k ∈ T, F k t) (lintegral_mono' Measure.restrict_le_self le_rfl)
      rw [lintegral_finsetSum T (f := F) (fun k _ => (cell_meas _ _ _).mul measurable_const)]
      refine le_of_eq (sum_congr rfl ?_)
      intro k hk
      unfold F
      rw [lintegral_mul_const _ (cell_meas _ _ _), cell_integral hq (hab k q.j),
        show slots (q :: l) = insert q.j (slots l) by simp [slots], prod_insert hn']

#print axioms boxes
end WittABC.Project11.Joint
