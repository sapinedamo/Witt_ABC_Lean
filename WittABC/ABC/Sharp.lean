import WittABC.ABC.Compare

/-! A strict, unrounded enclosure at the same deficit as Transport, Theorem A. -/
namespace WittABC.Transport

/-- Both sides apply to the scalar threshold, with the actual integer length. -/
theorem sharpTower :
    tower 4 1560.708830771063 < tower 3 (bestPair (1/42)) ∧
    tower 3 (bestPair (1/42)) < tower 4 1560.708830771064 := by
  rw [← tower_step 3, ← tower_step 3, winner]
  constructor
  · apply tower_strictMono
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos (by norm_num) _) h16_log.1,
      Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    exact h16_log.2.1
  · apply tower_strictMono
    rw [← Real.log_lt_log_iff h16_log.1 (Real.rpow_pos_of_pos (by norm_num) _),
      Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    exact h16_log.2.2

/-- The least natural fourth argument dominating this particular expression. -/
theorem integerCut (n : ℕ) :
    tower 3 (bestPair (1/42)) < tower 4 n ↔ 1561 ≤ n := by
  constructor
  · intro h
    by_contra! hn
    have hn' : (n : ℝ) ≤ 1560 := by exact_mod_cast (show n ≤ 1560 by omega)
    exact (not_lt_of_ge hn') (lt_trans (by norm_num : (1560:ℝ) < 1560.708830771063)
      ((tower_strictMono 4).lt_iff_lt.mp (lt_trans sharpTower.1 h)))
  · intro h
    exact lt_of_lt_of_le towerBound ((tower_strictMono 4).monotone (by exact_mod_cast h))

/-- The unproved arithmetic input is explicit. -/
theorem abcSharp (transfer : PairTransfer) (t : Triple) (h : t.rad ^ 42 ≤ t.c ^ 41) :
    (t.c : ℝ) < tower 4 1560.708830771064 :=
  lt_trans (transfer t (1/42) (by norm_num) (by norm_num) (t.integer42.mpr h)) sharpTower.2

#print axioms sharpTower
#print axioms integerCut
#print axioms abcSharp
end WittABC.Transport
