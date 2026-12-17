import Std

namespace WittABC.Height

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Scale used to bound the total rounding error by at most 65536 / 10⁹. -/
def unitScale : Nat := 10^9

def down (r e : Nat) : Nat :=
  if e < r then
    let t := (r-1)/(r-e)
    min (unitScale/2) (2*unitScale*((r-1)%(r-e))/((r+1)*t))
  else 0

def lowerBlock (r : Nat) : Nat → Nat → Nat
  | 0, i => down r i
  | n+1, i => lowerBlock r n i + lowerBlock r n (i+2^n)


/-- Height, eq:thin-weight, written with the equivalent Euclidean remainder
(r-1) mod (r-e) in place of (r-1) - ((r-1)/(r-e))*(r-e). Padded with zeros. -/
def weight (r e : Nat) : Rat :=
  if e < r then
    let t := (r-1)/(r-e)
    min (1/2) (((2*((r-1)%(r-e))) : Nat) / (((r+1)*t : Nat) : Rat))
  else 0

/-- A balanced sum over e = i, ..., i + 2^n - 1. -/
def weightBlock (r : Nat) : Nat → Nat → Rat
  | 0, i => weight r i
  | n+1, i => weightBlock r n i + weightBlock r n (i+2^n)

theorem divBracket (a b : Nat) (hb : 0 < b) :
    ((a/b : Nat) : Rat) ≤ (a : Rat)/b ∧ (a : Rat)/b < ((a/b : Nat) : Rat)+1 := by
  have hb' : 0 < (b : Rat) := Rat.natCast_pos.mpr hb
  constructor
  · apply Rat.le_of_mul_le_mul_right _ hb'
    rw [Rat.div_mul_cancel (Rat.ne_of_lt hb' |>.symm), ← Rat.natCast_mul, Rat.natCast_le_natCast]
    exact Nat.div_mul_le_self a b
  · rw [Rat.div_lt_iff hb']
    have h : a < (a/b+1)*b := by
      rw [← Nat.div_lt_iff_lt_mul hb]
      omega
    have := Rat.natCast_lt_natCast.mpr h
    simpa [Rat.natCast_mul, Rat.natCast_add] using this

theorem minBracket (a b : Nat) (x y s : Rat) (hs : 0 < s)
    (hx : (a : Rat) ≤ s*x ∧ s*x < (a : Rat)+1)
    (hy : (b : Rat) ≤ s*y ∧ s*y < (b : Rat)+1) :
    ((min a b : Nat) : Rat) ≤ s*min x y ∧ s*min x y < ((min a b : Nat) : Rat)+1 := by
  rw [Nat.min_def, Rat.min_def]
  split
  · rename_i hab
    have ha := Rat.natCast_le_natCast.mpr hab
    split
    · exact hx
    · rename_i h
      have := Rat.mul_lt_mul_of_pos_left (Rat.not_le.mp h) hs
      grind
  · rename_i hba
    have hb := Rat.natCast_le_natCast.mpr (Nat.le_of_not_ge hba)
    split
    · rename_i h
      have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hs)
      grind
    · exact hy

theorem downBracket (r e : Nat) (he : 2 ≤ e) :
    (down r e : Rat) ≤ (unitScale : Rat)*weight r e ∧
    (unitScale : Rat)*weight r e < (down r e : Rat)+1 := by
  unfold down weight
  split
  · rename_i h
    have ht : 0 < (r-1)/(r-e) := Nat.div_pos (by omega) (by omega)
    have hx := divBracket (2*unitScale*((r-1)%(r-e))) ((r+1)*((r-1)/(r-e)))
      (Nat.mul_pos (by omega) ht)
    have hy : (((unitScale/2 : Nat) : Rat) ≤ (unitScale : Rat)*(1/2)) ∧
        (unitScale : Rat)*(1/2) < ((unitScale/2 : Nat) : Rat)+1 := by decide +kernel
    have hp : 0 < (unitScale : Rat) := by decide +kernel
    have hc : ((2*unitScale*((r-1)%(r-e)) : Nat) : Rat) =
        (unitScale : Rat)*((2*((r-1)%(r-e)) : Nat) : Rat) := by
      rw [← Rat.natCast_mul, Nat.mul_comm 2 unitScale, Nat.mul_assoc]
    rw [hc, Rat.div_def, Rat.mul_assoc, ← Rat.div_def] at hx
    dsimp only
    exact minBracket _ _ _ _ _ hp hy hx
  · simp
    decide +kernel

theorem blockBracket (r n i : Nat) (hi : 2 ≤ i) :
    (lowerBlock r n i : Rat) ≤ (unitScale : Rat)*weightBlock r n i ∧
    (unitScale : Rat)*weightBlock r n i < (lowerBlock r n i : Rat) + 2^n := by
  induction n generalizing i with
  | zero => simpa [lowerBlock, weightBlock] using downBracket r i hi
  | succ n ih =>
    have ha := ih i hi
    have hb := ih (i+2^n) (Nat.le_trans hi (Nat.le_add_right ..))
    rw [lowerBlock, weightBlock, Rat.natCast_add, Rat.mul_add, Rat.pow_succ]
    grind

theorem deletionCount (r d n : Nat) (h₁ : d*unitScale ≤ lowerBlock r n 2)
    (h₂ : lowerBlock r n 2 + 2^n < (d+1)*unitScale) :
    1 + (weightBlock r n 2).floor = (d : Int) + 1 := by
  have hs : 0 < (unitScale : Rat) := by decide +kernel
  have hlo := Rat.natCast_le_natCast.mpr h₁
  have hhi := Rat.natCast_lt_natCast.mpr h₂
  rw [Nat.mul_comm, Rat.natCast_mul] at hlo
  rw [Nat.mul_comm, Rat.natCast_mul, Rat.natCast_add, Rat.natCast_add,
      Rat.natCast_pow] at hhi
  have h := blockBracket r n 2 (by decide)
  have h₃ : (d : Int) ≤ (weightBlock r n 2).floor :=
    Rat.le_floor_iff.mpr (Rat.le_of_mul_le_mul_left (Rat.le_trans hlo h.1) hs)
  have h₄ : (weightBlock r n 2).floor < (d : Int)+1 := by
    apply Rat.floor_lt_iff.mpr
    rw [Rat.intCast_add, Rat.intCast_natCast]
    apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt hs)
    grind
  omega

#print axioms minBracket
#print axioms divBracket
#print axioms downBracket
#print axioms blockBracket
#print axioms deletionCount

/- Sequential checking keeps the four large reductions from competing
for memory. We sum from e = 2, with all e ≥ r contributing zero. -/
set_option Elab.async false

theorem deletionH16 : 1 + (weightBlock 56886 16 2).floor = 12934 := by
  have h : 12933*unitScale ≤ lowerBlock 56886 16 2 ∧
      lowerBlock 56886 16 2 + 2^16 < (12933+1)*unitScale := by decide +kernel
  exact deletionCount 56886 12933 16 h.1 h.2

#print axioms deletionH16

end WittABC.Height
