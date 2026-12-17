import WittABC.AuxiliaryForms.Affine

/-! Transport A.3, Step 4. The diagonal block of each Witt level
is the entrywise Frobenius power of the base matrix. -/
noncomputable section
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {s p : ℕ} [Fact p.Prime] [NeZero s] {R : Type} [CommRing R] [CharP R p]

theorem high_mul (a v : W p s R) (j : Fin s) (hv : W.Starts j.val v) :
    (a * v).slot j = W.base a ^ (p ^ j.val) * v.slot j := by
  let b : W p s R := W.teich (W.base a)
  have hb : W.Starts 1 (a - b) := W.starts_one_iff.mpr (by simp [b])
  have h := hb.mul hv
  have h' : W.Starts j.val ((a-b)*v) := h.mono (by omega)
  calc
    _ = (b*v + (a-b)*v).slot j := by rw [sub_mul, add_sub_cancel]
    _ = _ := by rw [W.slot_add_of_starts _ j h', h _ (by omega), add_zero]; exact W.slot_teich_mul ..

omit [CharP R p] [NeZero s] in
theorem split_vector (i : Fin 2) (j : Fin s) :
    ∃ u v : W p s (WP (Fin 2) s R), wx i = u + v ∧
      WDeg (wt p + energy p) j.val u ∧ W.Starts j.val v ∧ v.slot j = X (i,j) := by
  let u : W p s (WP (Fin 2) s R) := W.mk fun k => if k.val < j.val then X (i,k) else 0
  let v : W p s (WP (Fin 2) s R) := W.mk fun k => if k.val < j.val then 0 else X (i,k)
  refine ⟨u,v,?_,?_,?_,by simp [v]⟩
  · ext k
    rw [W.slot_add_of_disjoint _ _ (fun k => by
      by_cases hk : k.val < j.val <;> simp [u,v,hk])]
    by_cases hk : k.val < j.val <;> simp [u,v,hk]
  · intro k
    by_cases hk : k.val < j.val
    · simp only [u, ite_eq_left hk]
      apply Deg.X
      have hkj : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hk
      simp only [Pi.add_apply, energy, wt]
      nlinarith [mul_le_mul_of_nonneg_right hkj (pow_nonneg (Nat.cast_nonneg (α := ℝ) p) k.val)]
    · simp [u, hk]
  · intro k hk
    simp [v, hk]

set_option maxHeartbeats 750000 in
theorem affine_leading {K : Type} [Field K] [Algebra K R]
    (M : MatW p s R) (b : Fin 2 → W p s R) (i : Fin 2) (j : Fin s) :
    Deg (wt p + energy p) ((j.val : ℝ) * (p:ℝ)^j.val)
      (affine (K := K) M b (X (i,j)) -
        (C ((W.base (M i 0))^(p^j.val)) * X (0,j) +
         C ((W.base (M i 1))^(p^j.val)) * X (1,j))) := by
  obtain ⟨u,v,hx,hu,hv,hj⟩ := split_vector (p := p) (R := R) 0 j
  obtain ⟨z,t,hy,hz,ht,hk⟩ := split_vector (p := p) (R := R) 1 j
  let a : W p s (WP (Fin 2) s R) := W.map C (M i 0)
  let c : W p s (WP (Fin 2) s R) := W.map C (M i 1)
  let d : W p s (WP (Fin 2) s R) := W.map C (b i)
  have ha : W.Starts j.val (a*v) := mul_comm v a ▸ hv.mul_right a
  have hc : W.Starts j.val (c*t) := mul_comm t c ▸ ht.mul_right c
  have h : WDeg (wt p + energy p) (j.val:ℝ) (d + (a*u + c*z)) := by
    apply WDeg.add (WDeg.map_C.mono (Nat.cast_nonneg _))
    apply WDeg.add
    · exact (WDeg.map_C.mul hu).mono (by simp)
    · exact (WDeg.map_C.mul hz).mono (by simp)
  rw [affine, waeval_X]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
  change Deg _ _ ((d + (a * wx 0 + c * wx 1)).slot j - _)
  rw [hx,hy,mul_add,mul_add,show d+(a*u+a*v+(c*z+c*t)) = d+(a*u+c*z)+(a*v+c*t) by abel,
    W.slot_add_of_starts _ j (ha.add hc), W.slot_add_of_starts _ j hc,
    high_mul a v j hv, high_mul c t j ht, hj, hk, map_pow, map_pow]
  have ha' : C (W.base (M i 0)) = W.base a := rfl
  have hc' : C (W.base (M i 1)) = W.base c := rfl
  rw [ha', hc', add_sub_cancel_right]
  exact h j

end WittABC.Generic
