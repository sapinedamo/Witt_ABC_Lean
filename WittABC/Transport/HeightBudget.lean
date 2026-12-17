import WittABC.Transport.Rows
import WittABC.Transport.Iteration
import WittABC.TensorTransfer.T2Overhead

/-! Transport §§7, 13. Match both scalar regimes with the tensor
budget. The estimates here use the actual rounded clocks and lengths. -/
noncomputable section
namespace WittABC.Transport
open Real

def regime (s : ℕ) : TensorTransfer.Design := if s < 10^40 then .I else .II
def tilt (s : ℕ) : ℝ := 0.318 / (s:ℝ)^2
def volumeScale (s : ℕ) (β : ℝ) := bStar s β * (s:ℝ)^2
def blockSize (s : ℕ) (β H : ℝ) : ℕ := blockLength (workA s β) * ⌈H^3⌉₊

theorem regime_correct {s : ℕ} (hs : 10^5 ≤ s) :
    (regime s).smin ≤ s ∧ (regime s).mu = rate s ∧ (regime s).cB = costB s ∧
    0 ≤ (regime s).mu ∧ (regime s).mu ≤ 116644 ∧ 0 ≤ (regime s).loss ∧
    (regime s).loss < 15000 := by
  unfold regime rate costB
  split
  · exact ⟨by change (10:ℝ)^5 ≤ s; exact_mod_cast hs, by norm_num [TensorTransfer.Design.smin, TensorTransfer.Design.mu,
      TensorTransfer.Design.cB, TensorTransfer.Design.loss, TensorTransfer.Design.uL,
      TensorTransfer.Design.lambdaR]⟩
  · rename_i h
    exact ⟨by change (10:ℝ)^40 ≤ s; exact_mod_cast (le_of_not_gt h), by norm_num [TensorTransfer.Design.mu,
      TensorTransfer.Design.cB, TensorTransfer.Design.loss, TensorTransfer.Design.uL,
      TensorTransfer.Design.lambdaR]⟩

set_option maxHeartbeats 1000000

theorem scale_aux {s : ℕ} {β : ℝ} (hs : 10^5 ≤ s) (hb : 0 ≤ β) :
    0 < tilt s ∧ tilt s ^ 2 ≤ 1 ∧ (s:ℝ)^3 ≤ volumeScale s β ∧
    1 ≤ (blockLength (workA s β) : ℝ) ∧
    (blockLength (workA s β) : ℝ) ≤ mass s β := by
  have hp : (10:ℝ)^5 ≤ s := by exact_mod_cast hs
  have h1 : (1:ℝ) ≤ s := by linarith
  have hl : 1 ≤ log s := (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_d9])
  have ht : 0 < tilt s := div_pos (by norm_num) (by positivity)
  have ht' : tilt s ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hw := (work_bounds hs hb).2.1
  have hy := (scale_bounds hs hb).1
  refine ⟨ht, by nlinarith, ?_, ?_, ?_⟩
  · unfold volumeScale bStar
    rw [pow_succ' (s:ℝ) 2]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  · have hx : blockLength (workA s β) ≠ 0 := by
      intro hx
      norm_num [mass,hx] at hy
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)

theorem clocks_at_height {μ H y : ℝ} (hm : μ ≤ 116644)
    (hy : 10^5 ≤ y) (hh : exp (120000000*y) ≤ H) :
    10000 ≤ H ∧ 2*y ≤ H ∧ (marking μ y : ℝ) ≤ H ∧ (steps μ y : ℝ) ≤ H := by
  have hl := add_one_le_exp (120000000*y)
  have aux (r : ℝ) (h : r ≤ 116645) : (⌈exp (r*y)⌉₊ : ℝ) ≤ H := by
    have hr : r*y + 1 ≤ 120000000*y := by nlinarith
    have h2 : 2 ≤ exp 1 := by linarith [exp_one_gt_d9]
    by_cases he : exp (r*y) ≤ 1
    · exact (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith)
    · apply le_trans (Nat.ceil_lt_add_one (exp_pos _).le).le
      apply le_trans _ ((exp_le_exp.mpr hr).trans hh)
      rw [exp_add]
      nlinarith
  exact ⟨by linarith,by linarith,aux _ (by linarith),aux _ (by linarith)⟩

theorem block_at_height {s : ℕ} {β H : ℝ} (hs : 10^5 ≤ s) (hb : 0 ≤ β)
    (hh : exp (120000000 * mass s β) ≤ H) :
    (blockSize s β H : ℝ) ≤ H^5 := by
  obtain ⟨hp,h2,_,_⟩ := clocks_at_height (μ := 0) (by norm_num) (scale_bounds hs hb).1 hh
  have h1 : 1 ≤ H := by linarith
  have hn := (scale_aux hs hb).2.2.2.2
  have h3 : 1 ≤ H^3 := one_le_pow₀ h1
  have hh' : (⌈H^3⌉₊:ℝ) ≤ 2 * H^3 :=
    (Nat.ceil_lt_add_one (by linarith : 0 ≤ H^3)).le.trans (by linarith)
  unfold blockSize
  rw [Nat.cast_mul]
  calc
    _ ≤ (H/2) * (2 * H^3) := mul_le_mul (by linarith) hh' (by positivity) (by positivity)
    _ = H^4 := by ring
    _ ≤ H^5 := pow_le_pow_right₀ h1 (by decide)

theorem charge_at_scale {s : ℕ} {β R w v bp : ℝ} (hs : 10^5 ≤ s) (hb : 0 ≤ β)
    (hR : 0 ≤ R) (hR' : R ≤ (regime s).gap * volumeScale s β + 2)
    (hw : 0 ≤ w) (hw' : w ≤ (regime s).gap * volumeScale s β + 3)
    (hvol : v-bp ≤ (regime s).cv * blockLength (workA s β) * s^2 * log s) :
    R * (v - bp) < (regime s).volume * (tilt s ^ 2 * mass s β) ∧
    (1+300*s*(w+1)) + 3*w*log 2 + 1 < 0.01 * (tilt s ^ 2 * mass s β) := by
  obtain ⟨_,_,hv,hn,_⟩ := scale_aux hs hb
  have h := (regime s).overhead (regime_correct hs).1 hv hn hR hR' hw hw' hvol
  rw [(regime_correct hs).2.2.1] at h
  exact ⟨h.1,h.2.2.1⟩


theorem marking_ge_two {s : ℕ} {y : ℝ} (hy : 10^5 ≤ y) :
    2 ≤ marking (regime s).mu y := by
  have h : 1 ≤ (regime s).mu := by
    unfold regime
    split <;> norm_num [TensorTransfer.Design.mu]
  have he : (2:ℝ) ≤ exp ((regime s).mu * y) :=
    le_trans (by nlinarith) (add_one_le_exp _)
  exact_mod_cast he.trans (Nat.le_ceil _)

end WittABC.Transport
