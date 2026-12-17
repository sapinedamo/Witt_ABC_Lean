import WittABC.ExcessMultiplicities.Reduced

/-!
Height, Lemma 8.1. Regroup the existing blocks according to a map f
that can lower the exponent. All powers lost in the move go into the
residual factor. The entire block at 1 also goes into the residual.
-/
namespace WittABC.Excess
open Real Finset

/-- A retained block always divides the corresponding entry of the triple. -/
theorem blockDvd {x : ℕ} {E : Finset ℕ} (z : ThinFactors x E) {e : ℕ}
    (he : e ∈ E) (hp : 0 < e) : z.block e ∣ x := by
  calc
    z.block e ∣ (z.block e)^e := dvd_pow_self _ hp.ne'
    _ ∣ ∏ d ∈ E, (z.block d)^d := Finset.dvd_prod_of_mem (fun d => (z.block d)^d) he
    _ ∣ z.rest * ∏ d ∈ E, (z.block d)^d := dvd_mul_left _ _
    _ = x := z.decomp.symm

/-- A retained location with empty preimage receives the unit factor. -/
def regroup (r x : ℕ) (f : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∏ e ∈ Icc 1 r with f e = d, u r x e

theorem regroupPos (r x : ℕ) (f : ℕ → ℕ) (d : ℕ) :
    0 < regroup r x f d := by
  exact prod_pos fun e _ => (positive r x e).2

theorem regroupCoprime (r x : ℕ) (f : ℕ → ℕ) {d k : ℕ} (hne : d ≠ k) :
    Nat.Coprime (regroup r x f d) (regroup r x f k) := by
  unfold regroup
  refine Nat.Coprime.prod_left fun e he => Nat.Coprime.prod_right fun g hg => ?_
  apply disjointFactors
  intro h
  exact hne (((mem_filter.mp he).2).symm.trans ((congrArg f h).trans (mem_filter.mp hg).2))

theorem regroupProduct {r : ℕ} {F : Finset ℕ} (x : ℕ) (f : ℕ → ℕ)
    (hf : ∀ e ∈ Icc 1 r, f e ∈ F) :
    (∏ d ∈ F, (regroup r x f d)^d) = ∏ e ∈ Icc 1 r, (u r x e)^(f e) := by
  refine Eq.trans ?_ (prod_fiberwise_of_maps_to (s := Icc 1 r) (t := F)
    (g := f) hf (fun e => (u r x e)^(f e)))
  refine prod_congr rfl fun d _ => ?_
  unfold regroup
  rw [← Finset.prod_pow]
  exact prod_congr rfl fun e he => by rw [(mem_filter.mp he).2]

theorem regroupScore {r : ℕ} {F : Finset ℕ} (x : ℕ) (f : ℕ → ℕ)
    (hf : ∀ e ∈ Icc 1 r, f e ∈ F) :
    (∑ d ∈ F, ((d : ℝ)-1) * log (regroup r x f d)) =
      ∑ e ∈ Icc 1 r, ((f e : ℝ)-1) * log (u r x e) := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s := Icc 1 r) (t := F)
    (g := f) hf (fun e => ((f e : ℝ)-1) * log (u r x e)))
  refine sum_congr rfl fun d _ => ?_
  unfold regroup
  rw [Nat.cast_prod, Real.log_prod (fun e _ => Nat.cast_ne_zero.mpr (positive r x e).2.ne'),
    Finset.mul_sum]
  exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]

/-- The residual factor includes all excess powers and the zero-score
block 1. Regrouping works even if several original locations merge. -/
theorem reassign {r x : ℕ} (hr : 2 ≤ r) (hx : x ≠ 0) {E : Finset ℕ}
    (f : ℕ → ℕ) (hf : ∀ e ∈ Icc 1 r, f e ≤ e ∧ (f e = 1 ∨ f e ∈ E))
    (hE : E ⊆ Icc 2 r) :
    ∃ z : ThinFactors x E, thinPoints z =
      ∑ e ∈ Icc 1 r, ((f e : ℝ)-1) * log (u r x e) := by
  have h₁ : 1 ∉ E := fun h => by
    have := (mem_Icc.mp (hE h)).1
    omega
  have hmap : ∀ e ∈ Icc 1 r, f e ∈ insert 1 E :=
    fun e he => mem_insert.mpr (hf e he).2
  let R := w r x * ∏ e ∈ Icc 1 r, (u r x e)^(e-f e)
  have hR : 0 < R := Nat.mul_pos (positive r x 1).1
    (prod_pos fun e _ => pow_pos (positive r x e).2 _)
  have hp : x = R * regroup r x f 1 * ∏ d ∈ E, (regroup r x f d)^d := by
    calc
      x = w r x * ∏ e ∈ Icc 1 r, (u r x e)^e := factor hr hx
      _ = R * ∏ e ∈ Icc 1 r, (u r x e)^(f e) := by
        unfold R
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        refine congrArg (fun m => w r x * m) (prod_congr rfl fun e he => ?_)
        rw [← pow_add, Nat.sub_add_cancel (hf e he).1]
      _ = R * ∏ d ∈ insert 1 E, (regroup r x f d)^d := by
        rw [regroupProduct x f hmap]
      _ = _ := by rw [prod_insert h₁, pow_one, ← mul_assoc R (regroup r x f 1)]
  refine ⟨⟨R * regroup r x f 1, regroup r x f, Nat.mul_pos hR (regroupPos r x f 1),
    fun d _ => regroupPos r x f d, hp, fun _ _ _ _ h => regroupCoprime r x f h⟩, ?_⟩
  have hs := regroupScore x f hmap
  rw [sum_insert h₁, Nat.cast_one, sub_self, zero_mul, zero_add] at hs
  exact hs

#print axioms blockDvd
#print axioms regroupPos
#print axioms regroupCoprime
#print axioms regroupProduct
#print axioms regroupScore
#print axioms reassign
end WittABC.Excess
