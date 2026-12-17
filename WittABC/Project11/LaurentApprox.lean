import WittABC.Project11.LaurentTaylor
import WittABC.Project11.LaurentLoss
import WittABC.Project11.MeshIntegralH16

/-! Height §6, prop:alt-square. Transport four finite exponential sums
to the original signed quadratures. The errors are uniform up to and
including each cutoff. The interval beyond 5.5 is treated separately
by `tail_integral`. -/
noncomputable section
namespace WittABC.Project11.Laurent
open Real MeasureTheory Signed MeshIntegral
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private theorem integral_error {a b ε M V : ℝ} {f g F : ℝ → ℝ} (hab : a ≤ b)
    (hf : Span F M V) (he : ∀ v ∈ Set.Icc a b, f v = F v)
    (hg : Continuous g) (h : ∀ v ∈ Set.Icc a b, |f v - g v| ≤ ε) :
    |(∫ v in a..b, f v) - (∫ v in a..b, g v)| ≤ ε * (b-a) := by
  have eq : (∫ v in a..b, f v) = ∫ v in a..b, F v := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hab]
    exact he
  rw [eq, ← intervalIntegral.integral_sub (hf.integrable a b) (hg.intervalIntegrable a b),
    ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro v hv
  rw [Set.uIoc_of_le hab] at hv
  have hv' := Set.Ioc_subset_Icc_self hv
  rw [Real.norm_eq_abs, ← he v hv']
  exact h v hv'

private theorem product_error {x y X Y m e d : ℝ}
    (hx : |x| ≤ m) (hy : |y| ≤ 1) (he : |x-X| ≤ e) (hd : |y-Y| ≤ d) :
    |x*y-X*Y| ≤ e + (m+e)*d := by
  have hX : |X| ≤ m+e := by
    convert (abs_sub x (x-X)).trans (add_le_add hx he) using 2
    ring
  rw [show x*y-X*Y = (x-X)*y + X*(y-Y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy).trans he)
    (mul_le_mul hX hd (abs_nonneg _) ((abs_nonneg _).trans hX))

private theorem continuous_Tay (n : ℕ) : Continuous (Tay n) := by
  unfold Tay
  fun_prop

private theorem continuous_lossSum (j : Fin 3) : Continuous (lossSum j) := by
  unfold lossSum
  fun_prop

private def gainSum (v : ℝ) :=
  squareCredit 0.051671914 (exp (-2*(1.1751+v)) * (1-(11495/221)*exp (-4*(1.1751+v))))

private theorem continuous_gainSum : Continuous gainSum := by
  unfold gainSum squareCredit
  fun_prop

attribute [local fun_prop] continuous_Tay continuous_gainSum continuous_lossSum

private theorem gainSum_eq {v : ℝ} (h : v ≤ 4.754) : gain 0.051671914 v = gainSum v :=
  ite_eq_left h

private theorem abs_gain {v : ℝ} (h : 0.968 ≤ v) : |gain 0.051671914 v| ≤ 2 := by
  rw [← credit_eq _ h]
  exact (span_credit (by norm_num) (by norm_num)).1 v

private theorem center {v x X : ℝ} (hl : -1.0358 ≤ v) (hu : v ≤ 1.09179)
    (hx : |x| ≤ 2) (he : |x-X| ≤ 0.00000001) :
    |(A v-x)*H v-(Tay 6 v-X)*(Tay 6 (-v)-2*lossSum 1 (-v))| ≤ 0.00000012 := by
  have hA : |A v-x| ≤ 3 := (abs_sub _ _).trans
    ((add_le_add (span_A.1 v) hx).trans (by norm_num))
  have herr : |A v-x-(Tay 6 v-X)| ≤ 0.00000002 := by
    have ha := Tay6 (by linarith only [hl] : -1.09179 ≤ v)
    rw [abs_le] at ha he ⊢
    constructor <;> linarith only [ha,he]
  have hd := H_error hu (Tay6 (neg_le_neg hu))
  exact (product_error hA (H_abs hu) herr hd).trans (by norm_num)

private theorem left_error :
    |(∫ v in (-1.0358:ℝ)..0.968, (A v-loss 0 v)*H v) -
      (∫ v in (-1.0358:ℝ)..0.968, (Tay 6 v-lossSum 0 v)*(Tay 6 (-v)-2*lossSum 1 (-v)))| ≤
        0.00000012 * (0.968 - -1.0358) := by
  apply integral_error (by norm_num) span_left
  · intro v hv
    rw [left,clip_eq hv.1 (hv.2.trans (by norm_num))]
  · fun_prop
  intro v hv
  exact center hv.1 (hv.2.trans (by norm_num)) ((loss0_abs hv.1).trans (by norm_num))
    (loss0_error hv.1)

private theorem middle_error :
    |(∫ v in (0.968:ℝ)..1.09179, (A v-gain 0.051671914 v)*H v) -
      (∫ v in (0.968:ℝ)..1.09179, (Tay 6 v-gainSum v)*(Tay 6 (-v)-2*lossSum 1 (-v)))| ≤
        0.00000012 * (1.09179-0.968) := by
  apply integral_error (by norm_num)
    (span_core (R := 0.051671914) (by norm_num) (by norm_num))
  · intro v hv
    rw [core,clip_eq (by linarith only [hv.1]) hv.2, credit_eq _ hv.1]
  · fun_prop
  intro v hv
  apply center (by linarith only [hv.1]) hv.2 (abs_gain hv.1)
  rw [gainSum_eq (hv.2.trans (by norm_num)),sub_self,abs_zero]
  norm_num

private theorem negative_error :
    |(∫ v in (1.09179:ℝ)..5.5, A v*C v) -
      (∫ v in (1.09179:ℝ)..5.5, Tay 6 v*Tay 60 (-v))| ≤
        0.00000004 * (5.5-1.09179) := by
  apply integral_error (by norm_num) (span_A.mul span_A.reflect) (fun _ _ => rfl)
  · fun_prop
  intro v hv
  exact (product_error (span_A.1 v) (span_A.1 (-v))
    (Tay6 (by linarith only [hv.1])) (Tay60 (neg_le_neg hv.2))).trans (by norm_num)

private theorem positive_error :
    |(∫ v in (1.09179:ℝ)..4.754, gain 0.051671914 v*C v) -
      (∫ v in (1.09179:ℝ)..4.754, gainSum v*Tay 60 (-v))| ≤
        0.00000004 * (4.754-1.09179) := by
  apply integral_error (by norm_num)
    ((span_credit (R := 0.051671914) (by norm_num) (by norm_num)).mul span_A.reflect)
  · intro v hv
    rw [credit_eq _ (by linarith only [hv.1])]
    rfl
  · fun_prop
  intro v hv
  rw [← gainSum_eq hv.2]
  have hg := abs_gain (by linarith only [hv.1] : 0.968 ≤ v)
  exact (product_error hg (span_A.1 (-v)) (by rw [sub_self,abs_zero] : |gain 0.051671914 v -
    gain 0.051671914 v| ≤ 0) (Tay60 (by linarith only [hv.2] : -5.5 ≤ -v))).trans (by norm_num)

theorem approx
    (hx : 1.294900 ≤ ∫ v in (-1.0358:ℝ)..0.968,
      (Tay 6 v-lossSum 0 v)*(Tay 6 (-v)-2*lossSum 1 (-v)))
    (hy : -0.041541 ≤ ∫ v in (0.968:ℝ)..1.09179,
      (Tay 6 v-squareCredit 0.051671914
        (exp (-2*(1.1751+v)) * (1-(11495/221)*exp (-4*(1.1751+v)))))*
      (Tay 6 (-v)-2*lossSum 1 (-v)))
    (hz : (∫ v in (1.09179:ℝ)..5.5, Tay 6 v*Tay 60 (-v)) ≤ 1.2536195)
    (hc : 0.0002665 ≤ ∫ v in (1.09179:ℝ)..4.754,
      squareCredit 0.051671914
        (exp (-2*(1.1751+v)) * (1-(11495/221)*exp (-4*(1.1751+v)))) * Tay 60 (-v)) :
    (1.294899 ≤ ∫ v in (-1.0358:ℝ)..0.968, (A v-loss 0 v)*H v) ∧
    (-0.041542 ≤ ∫ v in (0.968:ℝ)..1.09179, (A v-gain 0.051671914 v)*H v) ∧
    ((∫ v in (1.09179:ℝ)..5.5, A v*C v) ≤ 1.253620) ∧
    (0.000266 ≤ ∫ v in (1.09179:ℝ)..4.754, gain 0.051671914 v*C v) := by
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [hx,(abs_le.mp left_error).1]
  · have he := (abs_le.mp middle_error).1
    unfold gainSum at he
    linarith only [hy,he]
  · linarith only [hz,(abs_le.mp negative_error).2]
  · have he := (abs_le.mp positive_error).1
    unfold gainSum at he
    linarith only [hc,he]

#print axioms approx

theorem combined_fine
    (hx : 1.2949001 ≤ ∫ v in (-1.0358:ℝ)..0.968,
      (Tay 6 v-lossSum 0 v)*(Tay 6 (-v)-2*lossSum 1 (-v)))
    (hy : -0.0415408 ≤ ∫ v in (0.968:ℝ)..1.09179,
      (Tay 6 v-squareCredit 0.051671914
        (exp (-2*(1.1751+v)) * (1-(11495/221)*exp (-4*(1.1751+v)))))*
      (Tay 6 (-v)-2*lossSum 1 (-v)))
    (hz : (∫ v in (1.09179:ℝ)..5.5, Tay 6 v*Tay 60 (-v)) ≤ 1.2536191)
    (hc : 0.0002668 ≤ ∫ v in (1.09179:ℝ)..4.754,
      squareCredit 0.051671914
        (exp (-2*(1.1751+v)) * (1-(11495/221)*exp (-4*(1.1751+v)))) * Tay 60 (-v)) :
    0.00000641 ≤ (∫ v in (-1.0358:ℝ)..0.968, (A v-loss 0 v)*H v) +
      (∫ v in (0.968:ℝ)..1.09179, (A v-gain 0.051671914 v)*H v) -
      (∫ v in (1.09179:ℝ)..5.5, A v*C v) +
      (∫ v in (1.09179:ℝ)..4.754, gain 0.051671914 v*C v) := by
  have hm := (abs_le.mp middle_error).1
  have hp := (abs_le.mp positive_error).1
  unfold gainSum at hm hp
  linarith only [hx,hy,hz,hc,(abs_le.mp left_error).1,hm,(abs_le.mp negative_error).2,hp]

end WittABC.Project11.Laurent
