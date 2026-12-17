import WittABC.ABC.Third

/-! Campana §3.4 and Transport §14. Thresholds travel with their entries.
One sorts the three thresholds, independently of the order of the magnitudes. -/
namespace WittABC.Campana

def Full (m x : ℕ) : Prop := 0 < x ∧ ∀ p : ℕ, Nat.Prime p → p ∣ x → p ^ m ∣ x

theorem Full.lower {m k x : ℕ} (h : Full m x) (hle : k ≤ m) : Full k x :=
  ⟨h.1, fun p hp hd => (pow_dvd_pow p hle).trans (h.2 p hp hd)⟩

def Hyperbolic (u v w : ℕ) : Prop :=
  2 ≤ u ∧ u ≤ v ∧ v ≤ w ∧ (1:ℝ)/u + 1/v + 1/w < 1

theorem classify {u v w : ℕ} (h : Hyperbolic u v w) :
    (3 ≤ u ∧ 3 ≤ v ∧ 4 ≤ w) ∨ (2 ≤ u ∧ 4 ≤ v ∧ 5 ≤ w) ∨
    (2 ≤ u ∧ 3 ≤ v ∧ 7 ≤ w) := by
  obtain ⟨hu, hv, hw, h⟩ := h
  have ne : 3 ≤ v := by
    by_contra! hn
    have u2 : u = 2 := by omega
    have v2 : v = 2 := by omega
    subst u v
    norm_num at h
    linarith [show (0:ℝ) ≤ 1 / w by positivity]
  have bad3 : ¬ (u = 3 ∧ v = 3 ∧ w = 3) := by
    rintro ⟨rfl,rfl,rfl⟩
    norm_num at h
  have bad4 : ¬ (u = 2 ∧ v = 4 ∧ w = 4) := by
    rintro ⟨rfl,rfl,rfl⟩
    norm_num at h
  have bad6 : ¬ (u = 2 ∧ v = 3 ∧ w ≤ 6) := by
    rintro ⟨rfl,rfl,h6⟩
    have hw' : 0 < w := by omega
    have h' : (1:ℝ)/6 ≤ 1/w := by gcongr; exact_mod_cast h6
    norm_num at h h'
    linarith
  omega

/-- The extremal reciprocal sum is attained at (2,3,7). -/
theorem deficit {u v w : ℕ} (h : Hyperbolic u v w) :
    (1:ℝ)/u + 1/v + 1/w ≤ 41/42 := by
  rcases classify h with h3|h4|h7
  · obtain ⟨a,b,c⟩ := h3
    calc
      _ ≤ (1:ℝ)/3 + 1/3 + 1/4 := by gcongr <;> assumption_mod_cast
      _ ≤ _ := by norm_num
  · obtain ⟨a,b,c⟩ := h4
    calc
      _ ≤ (1:ℝ)/2 + 1/4 + 1/5 := by gcongr <;> assumption_mod_cast
      _ ≤ _ := by norm_num
  · obtain ⟨a,b,c⟩ := h7
    calc
      _ ≤ (1:ℝ)/2 + 1/3 + 1/7 := by gcongr <;> assumption_mod_cast
      _ ≤ _ := by norm_num

/-- Any of the three entries may be the largest. -/
def PrimitiveSum (x y z : ℕ) := x.Coprime y ∧ x.Coprime z ∧ y.Coprime z ∧
  (x+y=z ∨ x+z=y ∨ y+z=x)

def Cap (i j k J : ℕ) : Prop :=
  ∀ x y z : ℕ, PrimitiveSum x y z → Full i x → Full j y → Full k z →
    Real.log (max (max x y) z : ℕ) < 2^J

theorem uniform (h3 : Cap 3 3 4 (heightExponent 10 930))
    (h4 : Cap 2 4 5 (heightExponent 11 2500))
    (h7 : Cap 2 3 7 (heightExponent 12 9300))
    {x y z u v w : ℕ} (h : Hyperbolic u v w) (hs : PrimitiveSum x y z)
    (hx : Full u x) (hy : Full v y) (hz : Full w z) :
    ((max (max x y) z : ℕ) : ℝ) < tower 3 54.065 := by
  have hp : (0:ℝ) < ((max (max x y) z : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hz.1 (le_max_right (max x y) z)
  rcases classify h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact lt_trans (cap334 hp (h3 _ _ _ hs (hx.lower a) (hy.lower b) (hz.lower c)))
      (tower_strictMono 3 (by norm_num))
  · exact lt_trans (cap245 hp (h4 _ _ _ hs (hx.lower a) (hy.lower b) (hz.lower c)))
      (tower_strictMono 3 (by norm_num))
  · exact cap237 hp (h7 _ _ _ hs (hx.lower a) (hy.lower b) (hz.lower c))

#print axioms classify
#print axioms deficit
#print axioms uniform
end WittABC.Campana
