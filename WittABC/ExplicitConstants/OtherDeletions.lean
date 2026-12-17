import WittABC.ExplicitConstants.Deletion

/-!
The remaining three full deletion counts of Height, thm:finite.
Run separately via lake env lean WittABC/ExplicitConstants/OtherDeletions.lean.
Serial elaboration limits peak memory on machines checking the long sums.
-/
namespace WittABC.Height
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem deletionIII : 1 + (weightBlock 54653 16 2).floor = 12426 := by
  have h : 12425*unitScale ≤ lowerBlock 54653 16 2 ∧
      lowerBlock 54653 16 2 + 2^16 < (12425+1)*unitScale := by decide +kernel
  exact deletionCount 54653 12425 16 h.1 h.2

#print axioms deletionIII

theorem deletionF : 1 + (weightBlock 56972 16 2).floor = 12954 := by
  have h : 12953*unitScale ≤ lowerBlock 56972 16 2 ∧
      lowerBlock 56972 16 2 + 2^16 < (12953+1)*unitScale := by decide +kernel
  exact deletionCount 56972 12953 16 h.1 h.2

#print axioms deletionF

theorem deletionH : 1 + (weightBlock 56928 16 2).floor = 12944 := by
  have h : 12943*unitScale ≤ lowerBlock 56928 16 2 ∧
      lowerBlock 56928 16 2 + 2^16 < (12943+1)*unitScale := by decide +kernel
  exact deletionCount 56928 12943 16 h.1 h.2

#print axioms deletionH

end WittABC.Height
