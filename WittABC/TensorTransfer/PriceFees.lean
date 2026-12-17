import WittABC.TensorTransfer.PriceMarked
import OAI.NumberTheory.ABC.Cost.LogCard

/-! Transport §13. Count the grouped coordinates of the actual stack and
the marked tensor. The scale is kept free so that the two designs and
all list lengths use the same size identity. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.HeightPrice (Menu)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Real
open scoped Classical

set_option maxHeartbeats 1800000

variable {n N m j : ℕ} {s b g lambdaR h : ℝ}
variable (α D δ R C : Type) [Finite R] [Finite C] [Finite D] [Finite α] [Finite δ]
variable [Nonempty R] [Nonempty C] [Nonempty D] [Nonempty α] [Nonempty δ]

def intercept (n N : ℕ) (s b g lambdaR : ℝ) : ℝ :=
  n*b + log N + log s + lambdaR*n*g*b

def threshold (n N m : ℕ) (s b g lambdaR : ℝ) : ℝ :=
  s*(16 + 8*(log m + m*(intercept n N s b g lambdaR + 2*n)))

theorem formatSize (n N : ℕ) [NeZero N] :
    size (Format n N α D δ R C) =
      n*size α + n*size δ + 2*(n*size D) + log N + log 3 + size C + size R := by
  unfold Format Middle OAI.NumberTheory.ABC.Cost.StackBound.Shape size
  simp only [log_nat_card_prod,log_nat_card_fun,Nat.card_fin,Nat.cast_ofNat]
  ring

theorem markedSize (hn : 1 ≤ n) (hN : 1 ≤ N) (hs : 3 ≤ s)
    (hj : 1 ≤ j) (hjm : j ≤ m) (hin : size α ≤ b) (hout : size δ ≤ lambdaR*g*b)
    (hbig : threshold n N m s b g lambdaR * (1 + (size R + size C + size D)) ≤ h) :
    16 + 8*log (Nat.card (Fin j × (Fin j → Format n N α D δ R C))) ≤ (1/s)*h := by
  let instN : NeZero N := ⟨by omega⟩
  let instJ : NeZero j := ⟨by omega⟩
  have hs' : 0 < s := by linarith
  let L := size R + size C + size D
  let I := intercept n N s b g lambdaR
  have hL : 0 ≤ L := add_nonneg (add_nonneg (logSize R) (logSize C)) (logSize D)
  have hI : 0 ≤ I := by
    have h1 := mul_nonneg (Nat.cast_nonneg n) ((logSize α).trans hin)
    have h2 := mul_nonneg (Nat.cast_nonneg n) ((logSize δ).trans hout)
    unfold I intercept
    linarith only [h1,h2,log_natCast_nonneg N,log_nonneg (show 1 ≤ s by linarith)]
  have hX : size (Format n N α D δ R C) ≤ I + 2*n*L := by
    rw [formatSize]
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 := mul_le_mul_of_nonneg_right (show 1 ≤ 2*(n:ℝ) by linarith) (add_nonneg (logSize R) (logSize C))
    unfold I L intercept
    linarith only [mul_le_mul_of_nonneg_left hin (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hout (Nat.cast_nonneg n), log_le_log (by norm_num) hs, h2]
  rw [log_nat_card_prod,log_nat_card_fun,Nat.card_fin]
  calc
    _ ≤ 16 + 8*(log m + m*(I + 2*n*L)) := by
      have hlog := log_le_log (show (0:ℝ) < j by exact_mod_cast hj) (Nat.cast_le.mpr hjm)
      have hl := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg j)
      have hu := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjm) (show 0 ≤ I + 2*n*L by positivity)
      linarith only [hlog,hl,hu]
    _ ≤ (16 + 8*(log m + m*(I + 2*n)))*(1+L) := by
      have hm : 0 ≤ 16 + 8*(log m + m*I) := by
        have := log_natCast_nonneg m
        positivity
      linarith only [mul_nonneg hm hL,show (0:ℝ) ≤ m*(n:ℝ) by positivity]
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_left hbig (show 0 ≤ 1/s by positivity)
      rw [threshold, ← mul_assoc, ← mul_assoc, one_div_mul_cancel hs'.ne',one_mul] at h'
      exact h'

#print axioms formatSize
#print axioms markedSize

end WittABC.StackPrice
