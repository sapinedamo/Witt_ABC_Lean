import WittABC.Foundations.Towers
import WittABC.Foundations.Logs

/-! Transport, Theorem A. Specialization to the strongest pair at deficit 1/42.
The scalar estimate is unconditional. The arithmetic consequence requires the transfer. -/
noncomputable section
namespace WittABC.Transport
open Real WittABC.Analysis

set_option maxHeartbeats 2000000

def lengthAt (x : ℝ) : ℕ := ⌈max (10^5 : ℝ) (exp x)⌉₊
def coefficient (s : ℕ) : ℝ := if s < 10^40 then 12144040 else 2617250

def argument (s : ℕ) (β : ℝ) : ℝ :=
  coefficient s * (s : ℝ)^10 * (log s + β)^2 * log s

def row (δ β r : ℝ) : ℝ := argument (lengthAt (2*r/δ + 1.53 - β)) β

def bestPair (δ : ℝ) : ℝ :=
  min (row δ 2.70 1.2678240) (row δ 2.754 1.2681443)

/-- The integer ceiling changes the logarithm by at most 10⁻¹⁸ here. -/
theorem lengthBounds {x : ℝ} (h : 105 ≤ x) :
    10^40 ≤ lengthAt x ∧ x ≤ log (lengthAt x) ∧
    log (lengthAt x) ≤ x + 0.000000000000000001 := by
  have e : (10 : ℝ)^40 ≤ exp x := by
    calc
      _ ≤ (2 : ℝ)^140 := by norm_num
      _ = exp ((140 : ℕ) * log 2) := by rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ)<2)]
      _ ≤ _ := exp_le_exp.mpr (by push_cast; linarith [log_two_lt_d9])
  unfold lengthAt
  rw [max_eq_right (show (10:ℝ)^5 ≤ exp x by linarith)]
  have hs := Nat.le_ceil (exp x)
  have hp := lt_of_lt_of_le (exp_pos x) hs
  refine ⟨?_, (le_log_iff_exp_le hp).mpr hs, (log_le_iff_le_exp hp).mpr ?_⟩
  · exact_mod_cast e.trans hs
  · rw [exp_add]
    apply le_trans (Nat.ceil_lt_add_one (exp_pos x).le).le
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos x).le)
    linarith

/-- Normalize the three small logarithms before evaluating the large product. -/
theorem expandArgument {x β : ℝ} (hx : 105 ≤ x) (hb : 0 < β) :
    0 < argument (lengthAt x) β ∧
    log (argument (lengthAt x) β) =
      log (2617250 / 2^21) + 39*log 2 + 10*log (lengthAt x)
      + 2*log ((log (lengthAt x) + β) / 2^6) + log (log (lengthAt x) / 2^6) := by
  obtain ⟨hs, hl, _⟩ := lengthBounds hx
  have hp : 0 < (lengthAt x : ℝ) := by exact_mod_cast (show 0 < lengthAt x by omega)
  have hu : 0 < log (lengthAt x) := by linarith
  have hv : 0 < log (lengthAt x) + β := by positivity
  unfold argument coefficient
  rw [ite_eq_right (not_lt.mpr hs)]
  refine ⟨by positivity, ?_⟩
  rw [log_mul (by positivity) hu.ne', log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity), log_pow, log_pow,
    log_div (by norm_num) (by norm_num), log_div hv.ne' (by norm_num),
    log_div hu.ne' (by norm_num), log_pow, log_pow]
  push_cast
  ring

/-- A one-sided estimate for the perturbation caused by integer ceiling. -/
theorem perturbed {u t : ℝ} (hu : 1 ≤ u) (ht : u ≤ t) (he : t ≤ u + 0.000000000000000001) :
    log (u / 2^6) ≤ log (t / 2^6) ∧
    log (t / 2^6) ≤ log (u / 2^6) + 0.000000000000000001 := by
  have hu' : 0 < u := by linarith
  have ht' : 0 < t := by linarith
  rw [log_div hu'.ne' (by norm_num), log_div ht'.ne' (by norm_num)]
  have hl := Real.log_le_log hu' ht
  have hr := Real.log_le_sub_one_of_pos (div_pos ht' hu')
  rw [log_div ht'.ne' hu'.ne'] at hr
  have hd : t/u ≤ 1 + 0.000000000000000001 := (div_le_iff₀ hu').mpr (by linarith)
  constructor <;> linarith

/-- This is a bound on actual real logarithms. No transcendental estimates are hypotheses. -/
theorem h16_log :
    0 < row (1/42) 2.754 1.2681443 ∧
    1560.708830771063 * log 2 < log (row (1/42) 2.754 1.2681443) ∧
    log (row (1/42) 2.754 1.2681443) < 1560.708830771064 * log 2 := by
  unfold row
  rw [show (2:ℝ) * 1.2681443 / (1/42) + 1.53 - 2.754 = 105.3001212 by norm_num]
  obtain ⟨hp, h⟩ := expandArgument (x := 105.3001212) (β := 2.754) (by norm_num) (by norm_num)
  obtain ⟨_, hl, hu⟩ := lengthBounds (x := 105.3001212) (by norm_num)
  have h1 := perturbed (by norm_num : (1:ℝ) ≤ 105.3001212) hl hu
  have h2 := perturbed (by norm_num : (1:ℝ) ≤ 108.0541212)
    (t := log (lengthAt 105.3001212) + 2.754) (by linarith) (by linarith)
  refine ⟨hp, ?_, ?_⟩ <;>
    linarith [twoBounds, prefactorBounds, weightHBounds, scaleHBounds]

theorem g16_log :
    0 < row (1/42) 2.70 1.2678240 ∧
    1561 * log 2 < log (row (1/42) 2.70 1.2678240) := by
  unfold row
  rw [show (2:ℝ) * 1.2678240 / (1/42) + 1.53 - 2.70 = 105.327216 by norm_num]
  obtain ⟨hp, h⟩ := expandArgument (x := 105.327216) (β := 2.70) (by norm_num) (by norm_num)
  obtain ⟨_, hl, _⟩ := lengthBounds (x := 105.327216) (by norm_num)
  have h1 := Real.log_le_log (by norm_num : (0:ℝ) < 105.3001212 / 2^6)
    (y := log (lengthAt 105.327216) / 2^6) (by linarith)
  have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 108.027216 / 2^6)
    (y := (log (lengthAt 105.327216) + 2.70) / 2^6) (by linarith)
  refine ⟨hp, ?_⟩
  linarith [twoBounds, prefactorBounds, weightGBounds, scaleHBounds]

theorem winner : bestPair (1/42) = row (1/42) 2.754 1.2681443 := by
  obtain ⟨hg, hg'⟩ := g16_log
  obtain ⟨hh, _, hh'⟩ := h16_log
  exact min_eq_right ((Real.log_le_log_iff hh hg).mp (by linarith [log_two_gt_d9]))

theorem realEnclosure :
    1560.708830771063 < log (bestPair (1/42)) / log 2 ∧
    log (bestPair (1/42)) / log 2 < 1560.708830771064 := by
  rw [winner, lt_div_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2),
    div_lt_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)]
  exact h16_log.2

theorem towerBound : tower 3 (bestPair (1/42)) < tower 4 1561 := by
  rw [← tower_step 3, winner]
  apply tower_strictMono
  rw [← Real.log_lt_log_iff h16_log.1 (Real.rpow_pos_of_pos (by norm_num) _),
    Real.log_rpow (by norm_num : (0:ℝ) < 2)]
  linarith [h16_log.2.2, log_two_gt_d9]

/-- The precise, still unproved, two-row instance of the modified transfer.
The two external OpenAI results alone are insufficient to supply this argument. -/
def PairTransfer : Prop :=
  ∀ (t : Triple) (δ : ℝ), 0 < δ → δ < 1 → t.deficit δ →
    (t.c : ℝ) < tower 3 (bestPair δ)

theorem abc1561 (transfer : PairTransfer) (t : Triple)
    (h : (t.rad : ℝ) ≤ (t.c : ℝ) ^ (41/42 : ℝ)) :
    (t.c : ℝ) < tower 4 1561 :=
  lt_trans (transfer t (1/42) (by norm_num) (by norm_num)
    (t.deficit42.mpr h)) towerBound

#print axioms lengthBounds
#print axioms h16_log
#print axioms g16_log
#print axioms winner
#print axioms realEnclosure
#print axioms towerBound
#print axioms abc1561
end WittABC.Transport
