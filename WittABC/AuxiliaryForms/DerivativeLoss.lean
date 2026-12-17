import WittABC.AuxiliaryForms.Affine

/-! A.3, eq:span-translation. First work at an arbitrary vector, then
take the universal vector after extending coefficients. -/
noncomputable section
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {R : Type} [CommRing R] [CharP R p]

omit [CharP R p] [NeZero s] in
theorem shift_pull (M : MatW p s R) (v : Fin 2 → W p s R) (f : WP (Fin 2) s R) :
    shift v (pull M f) = pull M (shift (M.mulVec v) f) := by
  rw [shift, waeval_pull, pull, waeval_shift]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_add, Finset.sum_add_distrib,
    map_sum, map_mul, algebraMap_eq]

omit [CharP R p] [NeZero s] in
theorem scaled_coefficient (M N : MatW p s R) (d : R)
    (hn : M * N = W.teich (p := p) (s := s) (d ^ s) • (1 : MatW p s R))
    (v : Fin 2 → W p s R) (m : Slots s →₀ ℕ) (f : WP (Fin 2) s R) :
    coeff m (pull N (shift v (pull M f))) =
      d ^ (s * slotWeight p m) * waeval (M.mulVec v) (invDeriv p m f) := by
  rw [shift_pull, pull_pull, hn, pull, Matrix.map_smul' _ _ _ (map_mul _),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.smul_mulVec, Matrix.one_mulVec,
    pow_mul, waeval_invDeriv_self]
  exact coeff_scale (d ^ s) m _

omit [Fact p.Prime] [CharP R p] [NeZero s] in
theorem waeval_map_C (v : Fin 2 → W p s (WP (Fin 2) s R)) (f : WP (Fin 2) s R) :
    waeval v (map (C (σ := Slots s)) f) = waeval v f := by
  rw [waeval, ← algebraMap_eq, aeval_map_algebraMap]
  rfl

theorem pull_derivative_dvd (M : MatW p s R) (m : Slots s →₀ ℕ) (f : WP (Fin 2) s R)
    {a : R} (h : C a ∣ pull M f) :
    C a ∣ C (detBase M) ^ (s * slotWeight p m) * pull M (invDeriv p m f) := by
  let A := WP (Fin 2) s R
  let M' : MatW p s A := M.map (W.map C)
  have hd : detBase M' = C (detBase M) := by
    unfold detBase M'
    exact congrArg (W.base (p := p) (s := s) (R := A))
      ((W.map (p := p) (s := s) (C (σ := Slots s))).map_det M).symm
  obtain ⟨N, hn⟩ := adjugate_substitution M'
  have hh := map_dvd (map (C (σ := Slots s))) h
  rw [map_C, map_pull] at hh
  have hs := map_dvd (shift (p := p) wx) hh
  rw [shift, waeval_C, algebraMap_eq] at hs
  have ht := map_dvd (pull N) hs
  rw [pull, waeval_C, algebraMap_eq] at ht
  have ht' := (C_dvd_iff_dvd_coeff _ _).mp ht m
  change C a ∣ coeff m (pull N (shift wx (pull M' (map C f)))) at ht'
  rw [scaled_coefficient M' N _ hn, hd, ← map_invDeriv, waeval_map_C] at ht'
  exact ht'

theorem affine_derivative_dvd {K : Type} [Field K] [Algebra K R] (M : MatW p s R)
    (b : Fin 2 → W p s R) (m : Slots s →₀ ℕ) (f : WP (Fin 2) s K)
    {a : R} (h : C a ∣ affine M b f) :
    C a ∣ C (detBase M) ^ (s * slotWeight p m) * affine M b (invDeriv p m f) := by
  rw [affine_eq] at h ⊢
  rw [map_invDeriv, shift_invDeriv]
  exact pull_derivative_dvd M m _ h


/-- Cancel the exact prime content of the determinant factor, including
the case in which the loss exceeds the available order. -/
theorem subtract_loss {B : Type} [CommRing B] [IsDomain B] {t d z : B}
    (ht : Prime t) {n e q : ℕ} (hd : ¬t^(e+1) ∣ d) (h : t^n ∣ d^q*z) :
    t^(n-e*q) ∣ z := by
  by_cases hle : n ≤ e*q
  · simp [Nat.sub_eq_zero_of_le hle]
  induction q generalizing n with
  | zero => simpa using h
  | succ q ih =>
    have one_step {k : ℕ} {y : B} (hn : e < k) (hk : t^k ∣ d*y) : t^(k-e) ∣ y := by
      have haux {i j : ℕ} (hi : i < j) {x : B} (hx : ¬t^(i+1) ∣ x)
          (hxy : t^j ∣ x*y) : t^(j-i) ∣ y := by
        induction i generalizing j x with
        | zero =>
          rw [Nat.sub_zero]
          exact ht.pow_dvd_of_dvd_mul_left _ (by simpa using hx) hxy
        | succ i ih' =>
          by_cases hx' : t ∣ x
          · obtain ⟨b, rfl⟩ := hx'
            cases j with
            | zero => omega
            | succ j =>
              rw [pow_succ', mul_assoc] at hxy
              rw [Nat.succ_sub_succ_eq_sub]
              apply ih' (by omega) (x := b)
              · intro hb
                exact hx (by rw [pow_succ']; exact mul_dvd_mul_left _ hb)
              · exact (mul_dvd_mul_iff_left ht.ne_zero).mp hxy
          · exact (pow_dvd_pow t (Nat.sub_le _ _)).trans
              (ht.pow_dvd_of_dvd_mul_left _ hx' hxy)
      exact haux hn hd hk
    rw [Nat.mul_succ] at hle ⊢
    rw [pow_succ', mul_assoc] at h
    rw [Nat.add_comm, ← Nat.sub_sub]
    exact ih (one_step (by omega) h) (by omega)

theorem generator_order {K : Type} [Field K] [Algebra K R] [IsDomain R]
    (M : MatW p s R) (b : Fin 2 → W p s R) {τ : R} {e u A : ℕ}
    (ht : Prime (C τ : WP (Fin 2) s R))
    (hd : ¬ (C τ : WP (Fin 2) s R)^(e+1) ∣ C (detBase M))
    {f g : WP (Fin 2) s K} (hu : C τ ^ u ∣ affine M b f) (hg : g ∈ generators p (f ^ A)) :
    C τ ^ (A * u - s * e * p^(s-1)) ∣ affine M b g := by
  obtain ⟨m, hm, j, rfl⟩ := hg
  have hh : C (τ ^ (A * u)) ∣ affine M b (f ^ A) := by
    rw [map_pow, map_pow, Nat.mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd hu _
  have hc := affine_derivative_dvd M b m _ hh
  rw [map_pow] at hc
  have ho := subtract_loss ht hd hc
  have le : e * (s * slotWeight p m) ≤ s * e * p^(s-1) := by
    rw [← mul_assoc, mul_comm e]
    exact Nat.mul_le_mul_left _ hm
  rw [map_mul]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le_sub_left le _)).trans ho) _

end WittABC.Generic
