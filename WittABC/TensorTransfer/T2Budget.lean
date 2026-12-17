import WittABC.TensorTransfer.T2Savings
import WittABC.TensorTransfer.T2Overhead
import OAI.NumberTheory.ABC.Cost.UpperDefs

/-!
# Restoration and summation in a single upper price
Transport §12. The rank inputs at the two packet cuts feed the same
word cost. The final sum rule charges the carrier width exactly once.
-/
noncomputable section
namespace WittABC.TensorTransfer
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.Tensor
open Real
set_option maxHeartbeats 2400000

/-- Bounds for the two flattenings, including the one-off list charge. -/
def horizontal (xD h lb D U : ℝ) := xD + h*lb - D + U
def vertical (s D U : ℝ) := 1.57*s^2*D + U

/-- Cost after the active packet wires, then the outer wires and
the inactive channels. The factor h counts both kinds of active slot. -/
def routed (s a g xD h n lb lv D U pc : ℝ) :=
  (horizontal xD h lb D U + (0.318/s^2)*vertical s D U + log 2 +
      (a*(h*lb)+g*(h*lv))) +
    (pc - xD + (n-h)*(1+a+g)*lv)

theorem packet_bound {a g h n lb lv : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hl : lb ≤ lv) :
    h*((1+a)*lb+g*lv) + (n-h)*(1+a+g)*lv ≤ (1+a+g)*(n*lv) := by
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ h*(1+a) by positivity)]

theorem routed_bound {s a g xD h n lb lv D U pc : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (hh : 0 ≤ h) (hl : lb ≤ lv) (hD : 0 ≤ D) :
    routed s a g xD h n lb lv D U pc ≤
      pc + (1+a+g)*(n*lb) + (1+a+g)*(n*lv-n*lb) +
      log 2 - D/2 + (1+0.318/s^2)*U := by
  have h1 : (0.318/s^2)*(1.57*s^2*D) = 0.318*1.57*D := by field_simp
  unfold routed horizontal vertical
  linarith only [h1, hD, packet_bound (g := g) (n := n) ha hh hl]

namespace Design
variable (r : Design) {n : ℕ}

/-- A retained pattern after refining the common channels. Inactive and
individual slots do not use the corresponding entries of `step`. -/
structure Pattern (r : Design) (n : ℕ) (s b B : ℝ) where
  word : Word n
  survives : word ∈ survivors n (r.d b n) (r.e b n)
  step : Fin n → ℝ
  cost : ∀ i, word i = 1 → B/(1.57*s^2) ≤ step i

namespace Pattern
variable {r : Design} {s b B : ℝ} (p : r.Pattern n s b B)
def active := (exceptional p.word).card
def loss := r.totalLoss b B p.word p.step
def charge := listCharge ⌈exp ((r.mu+0.01)*(n*B))⌉₊ p.word

theorem loss_nonneg (hs : 0 < s) (hb : 0 < b) (hB : 0 < B) :
    0 ≤ p.loss := by
  obtain ⟨_, _, _, hx, _⟩ := r.positive
  have h := common_sum p.word p.step p.cost
  have h' := le_trans (by positivity) h
  unfold loss totalLoss
  positivity

end Pattern

theorem pattern_bound {s b B a g xD lb lv pc : ℝ}
    (hs : r.smin ≤ s) (hb : 0 < b) (hc : b/s^2 ≤ r.cap)
    (hB : 0 < B) (hy : 100 ≤ n*B)
    (ha : 0 ≤ a) (hl : lb ≤ lv)
    (hv : (1+a+g)*(n*lv-n*lb) ≤ r.volume*((0.318/s^2)^2*(n*B)))
    (h2 : log 2 ≤ 0.001*((0.318/s^2)^2*(n*B)))
    (p : r.Pattern n s b B) :
    routed s a g xD p.active n lb lv p.loss p.charge pc ≤
      pc + (1+a+g)*(n*lb) - (r.saving + 0.001)*((0.318/s^2)^2*(n*B)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsmin⟩ := r.positive
  have hs0 : 0 < s := by linarith
  have hd : 0 < (0.318/s^2)^2*(n*B) :=
    mul_pos (by positivity) (by linarith)
  refine (routed_bound hs0 ha (Nat.cast_nonneg _) hl (p.loss_nonneg hs0 hb hB)).trans ?_
  have h := r.wordSaving hs hb hc hB hy p.word p.survives p.step p.cost
  dsimp only [Pattern.loss, Pattern.charge]
  dsimp only at h
  linarith only [hv, h2, hd, h]

theorem error_sum {F X I : Type} [Field F] [Finite X] [Fintype I]
    (R : UpperPrice F) (L : Layout Plane X) (T : I → X → F)
    {sites : Finset Plane} (hsite : sites.Nonempty) (hL : L.supp ⊆ sites)
    {s b B a g xD lb lv pc : ℝ}
    (hs : r.smin ≤ s) (hb : 0 < b) (hc : b/s^2 ≤ r.cap)
    (hB : 0 < B) (hy : 100 ≤ n*B)
    (ha : 0 ≤ a) (hl : lb ≤ lv)
    (hv : (1+a+g)*(n*lv-n*lb) ≤ r.volume*((0.318/s^2)^2*(n*B)))
    (h2 : log 2 ≤ 0.001*((0.318/s^2)^2*(n*B)))
    (hw : 0 ≤ Flat.width sites)
    (hsum : 4*Flat.width sites*n*log s ≤ 0.001*((0.318/s^2)^2*(n*B)))
    (hcard : (Fintype.card I : ℝ) ≤ (s^3+4)^n)
    (p : I → r.Pattern n s b B)
    (h : ∀ i, R.Cheap L (T i)
      (routed s a g xD (p i).active n lb lv (p i).loss (p i).charge pc)) :
    R.Cheap L (∑ i, T i)
      (pc + (1+a+g)*(n*lb) - r.saving*((0.318/s^2)^2*(n*B))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsmin⟩ := r.positive
  have hs2 : 2 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hlog : log (Fintype.card I) ≤ n * (4 * log s) := by
    by_cases hI : Fintype.card I = 0
    · rw [hI, Nat.cast_zero, log_zero]
      have := log_nonneg (show 1 ≤ s by linarith)
      positivity
    have h4 : s^3+4 ≤ s^4 := by
      have h1 := pow_le_pow_left₀ (by norm_num) hs2 3
      have h2' := mul_le_mul_of_nonneg_right hs2 (show 0 ≤ s^3 by positivity)
      linarith
    have hI' : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hI
    have h' := log_le_log hI' (hcard.trans (pow_le_pow_left₀ (by positivity) h4 n))
    simpa only [log_pow, Nat.cast_ofNat] using h'
  have h' := R.sum hsite hL (fun i => R.mono' (h i)
    (r.pattern_bound hs hb hc hB hy ha hl hv h2 (p i)))
  exact R.mono' h' (by linarith only [hsum, mul_le_mul_of_nonneg_left hlog hw])

#print axioms Pattern.loss_nonneg
#print axioms pattern_bound
#print axioms error_sum
end Design
#print axioms packet_bound
#print axioms routed_bound
end WittABC.TensorTransfer
