import WittABC.Project11.SquareEnergy
import WittABC.Project11.RankH16

/-!
# Restoring the square test at a finite Witt length

Height, proof of prop:fourpairs, normalization of the positive slots.
A square solution in the actual K₀,k has normalized output weight at
most 2k − Q₂, including when the directional cutoff forces zero.
-/
noncomputable section
namespace WittABC.Project11.SquareH16
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial Finset WittABC.H16
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {p s k N : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

def ordinary (p j : ℕ) := (p:ℝ)^j

def normalize (p s : ℕ) [Fact p.Prime] (K : Type) [Field K] :
    WP (Fin 2) s K →ₐ[K] MvPolynomial ℕ K :=
  waeval ![normal p s K, 0]

def action (p : ℕ) [Fact p.Prime] (K : Type) [Field K] :
    MvPolynomial ℕ K →ₐ[K] MvPolynomial ℕ K := aeval (psi p)

omit [NeZero s] in
theorem normalize_X (j : Fin s) : normalize p s K (X (0,j)) = z j.val := by
  rw [normalize, waeval_X]
  rfl

theorem normalize_square (F : WP (Fin 2) s K) :
    normalize p s K (powX p 2 F) = action p K (normalize p s K F) := by
  suffices he : (normalize p s K).comp (powX p 2) =
      (action p K).comp (normalize p s K) from DFunLike.congr_fun he F
  apply MvPolynomial.algHom_ext
  rintro ⟨a,j⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, normalize, waeval_powX, waeval_X, waeval_X]
  fin_cases a
  · change (normal p s K ^ 2).slot j = action p K (z j.val)
    by_cases h : j = 0
    · subst j
      rw [← W.base_apply, map_pow, W.base_apply]
      simp [normal,z]
    have hj : 0 < j.val := Nat.pos_of_ne_zero (fun hj => h (Fin.ext hj))
    rw [z, ite_eq_right hj.ne', action, aeval_X, psi_slot j hj]
  · change (0 : W p s (MvPolynomial ℕ K)).slot j =
      action p K ((0 : W p s (MvPolynomial ℕ K)).slot j)
    rw [W.slot_zero, map_zero]

private theorem normalize_degree {d : ℝ} {F : WP (Fin 2) s K}
    (h : Deg (wt p - xBase) d F) : Deg (ordinary p) d (normalize p s K F) := by
  rw [normalize, waeval]
  refine h.aeval ?_
  rintro ⟨a,j⟩
  fin_cases a
  · change Deg (ordinary p) (wt p ((0:Fin 2),j) - xBase (0,j)) (z j.val)
    by_cases hj : j = 0
    · subst j
      simp only [z, Fin.val_zero]
      exact Deg.one (by simp [wt, xBase])
    have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rw [z, ite_eq_right hj']
    exact Deg.X (by simp [xBase, wt, ordinary, hj])
  · change Deg _ _ ((0 : W p s (MvPolynomial ℕ K)).slot j)
    rw [W.slot_zero]
    exact Deg.zero

theorem power_output {f : forms p s k K} (h : f ∈ powerBlock p s N k K 0) :
    Deg (ordinary p) (2*(k:ℝ)-test s N 0 0 2)
      (action p K (normalize p s K f.val)) := by
  rw [← normalize_square]
  by_cases hk : (k:ℝ) < dir s N 0 0
  · rw [powerBlock, ite_eq_left hk, Submodule.mem_bot] at h
    subst f
    rw [Submodule.coe_zero, map_zero, map_zero]
    exact Deg.zero
  obtain ⟨hu, hp⟩ := (powerBlock_iff (not_lt.mp hk) f).mp h
  apply normalize_degree
  intro m hm
  have hw := (power_weight f hu (show 1 ≤ 2 by decide) m hm).1
  rw [weight_sub, ← slotWeight_cast, hw, Nat.cast_mul, Nat.cast_ofNat]
  exact sub_le_sub_left (hp 2 le_rfl m hm) _

#print axioms normalize_X
#print axioms normalize_square
#print axioms power_output
end WittABC.Project11.SquareH16
