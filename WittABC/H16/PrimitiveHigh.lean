import WittABC.H16.PrimitiveLift
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Transport 6.1. Simultaneous adjustment at exponents above one. -/
namespace WittABC.H16
open Finset
set_option maxHeartbeats 1800000

variable {E : ℕ} [NeZero E] {p s : ℕ} {Y : ℤ}

def high (u : Fin E → ℤ) := ∏ j ∈ univ.erase (0 : Fin E), u j ^ (j.val+1)
def row (v : Slot E → ℤ) (i : Fin 3) (j : Fin E) := v (.inl (i,j))

theorem entry_eq (v : Slot E → ℤ) (i : Fin 3) :
    entry v i = high (row v i) * row v i 0 := by
  unfold entry high row
  rw [← prod_erase_mul _ _ (mem_univ (0 : Fin E))]
  simp

theorem highCongr (u w : Fin E → ℤ) (M : ℤ) (h : ∀ j, w j ≡ u j [ZMOD M]) :
    high w ≡ high u [ZMOD M] := by
  unfold high
  generalize univ.erase (0 : Fin E) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact ((h a).pow _).mul ih

structure Block (v : Slot E → ℤ) (i : Fin 3) (M Y : ℤ) (w : Fin E → ℤ) : Prop where
  pos : ∀ j, 0 < w j
  bound : ∀ j, w j ≤ 3*(M*Y)
  congr : ∀ j, w j ≡ row v i j [ZMOD M]
  upper : high w ≤ (3*(M*Y))^(E^2)
  cop : IsCoprime (high w) Y

theorem highPos {w : Fin E → ℤ} (h : ∀ j, 0 < w j) : 0 < high w :=
  prod_pos fun j _ => pow_pos (h j) _

theorem highLift (v : Slot E → ℤ) (i : Fin 3) (hp : p.Prime) (hs : 0 < s)
    (hy : 0 < Y) (hc : (p:ℤ) ∣ Y → IsCoprime (entry v i) (p:ℤ)) :
    ∃ w, Block v i ((p:ℤ)^s) Y w := by
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have h (j : Fin E) : (p:ℤ) ∣ Y → IsCoprime (row v i j) (p:ℤ) := by
    intro hpy
    apply (hc hpy).of_isCoprime_of_dvd_left
    exact dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero j.val)) (dvd_prod_of_mem
      (fun j => row v i j ^ (j.val+1)) (mem_univ j))
  choose w hw using fun j => lifted hp hs hy (show (0:ℤ)<1 by decide) isCoprime_one_left (h j)
  simp only [mul_one] at hw
  have hpos (j) := hy.trans (hw j).2.2.1
  have hup (j) := (hw j).2.2.2
  refine ⟨w,hpos,hup,fun j => (hw j).1,?_,IsCoprime.prod_left
    (fun j _ => (hw j).2.1.pow_left)⟩
  let b := 3*((p:ℤ)^s*Y)
  have hb : 0 < b := by unfold b; positivity
  have hb1 : 1 ≤ b := by omega
  calc
    high w ≤ ∏ _ ∈ univ.erase (0 : Fin E), b ^ E := by
      apply prod_le_prod₀ (fun j _ => (pow_pos (hpos j) _).le)
      intro j _
      exact (pow_le_pow_left₀ (hpos j).le (hup j) _).trans (pow_le_pow_right₀ hb1 j.isLt)
    _ ≤ b^(E^2) := by
      rw [prod_const,← pow_mul,sq]
      apply pow_le_pow_right₀ hb1
      exact Nat.mul_le_mul_left _ (by simp)

#print axioms entry_eq
#print axioms highCongr
#print axioms highPos
#print axioms highLift
end WittABC.H16