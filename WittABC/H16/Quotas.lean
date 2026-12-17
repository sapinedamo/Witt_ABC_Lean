import WittABC.H16.Groups
import OAI.NumberTheory.ABC.Rational.Transfer
import OAI.NumberTheory.ABC.Rational.ProbesDimensions
import OAI.NumberTheory.ABC.Residual.HassePower

/-! Transport §6. Two distinct reserves, ordinary polynomial probes,
and the divisor left after coefficient extraction. The divisibility
argument uses OpenAI's Residual.dvd_hasse_prod_pow_mul. -/
noncomputable section
namespace WittABC.H16
open Real OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.ABC.Rational.Probes
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Classical OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxHeartbeats 2000000

def ordinary (T : ℕ) := ⌊(T:ℝ)/digits⌋₊
def wittCut (T : ℕ) := ⌊radius*T⌋₊
def initialQuota (T : ℕ) (x : Fin levels) :=
  ⌊(T:ℝ) * (((powIdx x:ℝ)-1)*slope - (powIdx x:ℝ)/levels)⌋₊
def reserved (T : ℕ) (x : Fin levels) := initialQuota T x - wittCut T - ordinary T
def keptPower (T : ℕ) (x : Fin levels) := reserved T x - ordinary T

theorem initialQuota_eq (T : ℕ) (x : Fin levels) :
    initialQuota T x = ⌊(powIdx x:ℝ)*T*max (((1-1/(powIdx x:ℝ))*slope) - 1/levels) 0⌋₊ := by
  have hp : 0 < (powIdx x:ℝ) := by exact_mod_cast powIdx_pos x
  have he : (T:ℝ)*(((powIdx x:ℝ)-1)*slope-(powIdx x:ℝ)/levels) =
      (powIdx x:ℝ)*T*((1-1/(powIdx x:ℝ))*slope-1/levels) := by
    field_simp
  unfold initialQuota
  rw [he,mul_max_of_nonneg _ _ (by positivity),mul_zero]
  by_cases h : 0 ≤ (powIdx x:ℝ)*T*((1-1/(powIdx x:ℝ))*slope-1/levels)
  · rw [max_eq_left h]
  · rw [max_eq_right (le_of_not_ge h),Nat.floor_of_nonpos (le_of_not_ge h),Nat.floor_zero]

theorem reserved_le (T : ℕ) (x : Fin levels) : reserved T x ≤ powIdx x * T := by
  apply le_trans (show reserved T x ≤ initialQuota T x by unfold reserved; omega)
  apply Nat.floor_le_of_le
  rw [Nat.cast_mul,mul_comm (powIdx x:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : (1:ℝ) ≤ powIdx x := by exact_mod_cast powIdx_pos x
  have hs := mul_le_mul_of_nonneg_left probe_slopes.2.1 (sub_nonneg.mpr h)
  linarith [show 0 ≤ (powIdx x:ℝ)/levels by positivity]

theorem kept_lower {T : ℕ} (hT : digits^2 ≤ T) (x : Fin levels) :
    (T:ℝ) * (0.494131899*powIdx x - 0.49414124) ≤ keptPower T x := by
  have hd : (10:ℝ)^20 ≤ digits := by exact_mod_cast digits_large.1
  have ht : (10:ℝ)^20 ≤ T :=
    hd.trans (Nat.cast_le.mpr ((le_self_pow₀ (show 1 ≤ digits by have := digits_large.1; omega)
      (by decide : (2:ℕ) ≠ 0)).trans hT))
  have hu : (ordinary T:ℝ) ≤ 0.000000001 * T := by
    apply (Nat.floor_le (by positivity : (0:ℝ) ≤ T/digits)).trans
    rw [div_le_iff₀ digitPos]
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg T : (0:ℝ) ≤ T),
      Nat.cast_nonneg (α:=ℝ) T]
  have hw : (wittCut T:ℝ) ≤ 0.000009336*T :=
    (Nat.floor_le (mul_nonneg probe_slopes.2.2.1 (Nat.cast_nonneg T))).trans
      (mul_le_mul_of_nonneg_right probe_slopes.2.2.2 (by positivity))
  have hs : (10:ℝ)^40 ≤ len := by exact_mod_cast len_ge
  have hl : 10^9 ≤ (levels:ℝ) := by unfold levels; rw [Nat.cast_pow]; nlinarith
  have hy : (powIdx x:ℝ)/levels ≤ 0.000000001*powIdx x := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (powIdx x) : (0:ℝ) ≤ powIdx x)]
  have hp : (1:ℝ) ≤ powIdx x := by exact_mod_cast powIdx_pos x
  have hq : 0.494131899*(powIdx x:ℝ)-0.4941319 ≤
      ((powIdx x:ℝ)-1)*slope-(powIdx x:ℝ)/levels := by
    linarith only [hy,mul_le_mul_of_nonneg_left probe_slopes.1 (sub_nonneg.mpr hp)]
  have h0 : (initialQuota T x:ℝ) ≤ keptPower T x + (wittCut T:ℝ) + 2*ordinary T := by
    exact_mod_cast (show initialQuota T x ≤ keptPower T x + wittCut T + 2*ordinary T by
      unfold keptPower reserved; omega)
  have h1 : (T:ℝ)*(((powIdx x:ℝ)-1)*slope-(powIdx x:ℝ)/levels) < initialQuota T x + (1:ℝ) :=
    Nat.lt_floor_add_one _
  linarith only [ht,hu,hw,h0,h1,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg T)]

variable (t : Upstream.Ordered) (T : ℕ)

def divBlock (i : Fin 3) : ℕ := ∏ x, (factor t i).g x ^ keptPower T x
def factorPoly (i : Fin 3) :=
  ∏ x, (digitForm t).g i x ^ reserved T x
def factorDeg (i : Fin 3) :=
  ∑ x, reserved T x * (digitForm t).n i x
def allowance (i : Fin 3) : ℝ :=
  ((digitForm t).K - (if i = 0 then slope else 0) *
     ((digitForm t).K - ((digitForm t).k i:ℝ))) +
    ((digitForm t).K + (digits:ℝ) + 1)*radius
def rowDeg (i : Fin 3) :=
  ⌈allowance t i * T - factorDeg t T i⌉₊ + T

abbrev Rows := Σ i : Fin 3, Mon (Coord (widths t)) (rowDeg t T i)
abbrev Cols := Mon (Coord (widths t)) (ordinary T)

def probe (z : Coord (widths t) → ℤ) (i : Fin 3) : Matrix (Rows t T) (Cols t T) ℤ :=
  .of fun r c => if r.1 = i then
    (translate z (factorPoly t T i * monomial r.2.val 1)).coeff c.val else 0

theorem probe_dvd {z : Coord (widths t) → ℤ}
    (hz : ∀ i x, eval z ((digitForm t).g i x) = ((factor t i).g x : ℤ))
    (i : Fin 3) (r : Rows t T) (c : Cols t T) :
    (divBlock t T i:ℤ) ∣ probe t T z i r c := by
  rw [probe, Matrix.of_apply]
  split
  case isFalse => exact dvd_zero _
  unfold factorPoly divBlock keptPower
  rw [coeff_translate, Nat.cast_prod]
  simp_rw [Nat.cast_pow, ← hz, ← map_pow, ← map_prod]
  exact map_dvd _ (OAI.NumberTheory.ABC.Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ c.le)

theorem divisor_base (i : Fin 3) : divBlock t T i ∣ (t.val i)^T := by
  conv_rhs => rw [← (factor t i).prod_pow, ← Finset.prod_pow]
  refine Finset.prod_dvd_prod_of_dvd _ _ (fun x _ => ?_)
  rw [← pow_mul]
  exact pow_dvd_pow _ ((Nat.sub_le ..).trans (reserved_le T x))

theorem divisor_pairs : Pairwise (fun i j => (divBlock t T i).Coprime (divBlock t T j)) := by
  intro i j hij
  exact ((entriesCoprime t hij).pow T T).of_dvd (divisor_base t T _) (divisor_base t T _)

theorem divisor_log (hT : digits^2 ≤ T) (i : Fin 3) :
    T * (0.494131899 * log (t.val i) - 0.49414124 * ∑ x, log ((factor t i).g x)) ≤
      log (divBlock t T i) := by
  rw [← (factor t i).sum_log,divBlock,(factor t i).log_prod,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  linarith only [mul_le_mul_of_nonneg_right (kept_lower hT x) ((factor t i).log_nonneg x)]

end WittABC.H16
