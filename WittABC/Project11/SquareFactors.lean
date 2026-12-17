import WittABC.Project11.SquarePivots

/-!
# Two-point factors for the sixteen shears

Height, prop:fourpairs and prop:alt-square. Work directly with the
restored numerator of each factor. This avoids inverting slot variables.
With u = 1/2 in the coefficient field, the corrected variable
u (X₂ᵢ − (u Xᵢ)^(2pⁱ)) maps to X₂ᵢ under the leading substitution.
-/
noncomputable section
namespace WittABC.Project11.SquareH16
open OAI.NumberTheory.ABC.Witt MvPolynomial Finset ReflectionH16
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {p i : ℕ} {K : Type} [Field K]

def q (p i : ℕ) := 2*p^i

def factor (p i a : ℕ) (u : K) : MvPolynomial ℕ K :=
  if i ∈ indices then
    (C u * X i)^(a % q p i) * (C u*(X (2*i)-(C u * X i)^(q p i)))^(a / q p i)
  else if i ∈ doubles then X i^a else (C u * X i)^a

def peak (p i a : ℕ) : ℕ →₀ ℕ :=
  if i ∈ indices then Finsupp.single i (a % q p i) + Finsupp.single (2*i) (a / q p i)
  else if i ∈ doubles then Finsupp.single (i/2) (q p (i/2)*a)
  else Finsupp.single i a

def reflectedTerm (p i a : ℕ) : ℝ :=
  (a:ℝ)*(p:ℝ)^i + (if i ∈ doubles then (a:ℝ)*(p:ℝ)^i else 0)
    - (if i ∈ indices then ((a / q p i : ℕ):ℝ)*(p:ℝ)^(2*i) else 0)

theorem factor_homog {M : Type} [AddCommMonoid M] {w : ℕ → M}
    (h : ∀ j ∈ indices, q p j • w j = w (2*j)) (u : K) (i a : ℕ) :
    IsWeightedHomogeneous w (factor p i a u) (a • w i) := by
  have hx := (isWeightedHomogeneous_X K w i).C_mul u
  unfold factor
  split
  · next hi =>
    have hy := (((isWeightedHomogeneous_X K w (2*i)).sub
      (show IsWeightedHomogeneous w ((C u*X i)^q p i) (w (2*i)) from
        h i hi ▸ hx.pow (q p i))).C_mul u)
    convert (hx.pow (a % q p i)).mul (hy.pow (a/q p i)) using 1
    rw [← h i hi, ← mul_smul, ← add_smul, mul_comm (a / _), Nat.mod_add_div]
  · split
    · exact (isWeightedHomogeneous_X K w i).pow a
    · exact hx.pow a

theorem qE (p i : ℕ) : q p i • E p i = E p (2*i) := by
  simp only [E, q, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    two_mul i, pow_add, Nat.cast_add]
  ring

theorem qScore (p : ℕ) (i : ℕ) (hi : i ∈ indices) :
    q p i • slotScore p i = slotScore p (2*i) := by
  have hi' := (pairs.2.2.2 i hi).1
  have he := (weight_comparison hi' hi').2.mpr ⟨rfl,hi⟩
  rw [two_mul i, slotScore, slotScore, ← he, pow_add, q, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_pow]
  ring

private theorem peak_weight (p i a : ℕ) :
    Finsupp.weight (fun j : ℕ => (p:ℝ)^j) (peak p i a) = reflectedTerm p i a := by
  by_cases hi : i ∈ indices
  · have hd := disjoint_left.mp pairs.2.2.1 hi
    have he : (a:ℝ) = ((a % q p i:ℕ):ℝ) + (q p i:ℝ)*((a/q p i:ℕ):ℝ) := by
      exact_mod_cast (Nat.mod_add_div a (q p i)).symm
    simp only [peak, reflectedTerm, ite_eq_left hi, ite_eq_right hd, Finsupp.weight_single,
      nsmul_eq_mul, map_add]
    rw [he, show (q p i:ℝ) = 2*(p:ℝ)^i by simp [q], two_mul i, pow_add]
    ring
  by_cases hd : i ∈ doubles
  · obtain ⟨j, hj, rfl⟩ := double_iff.mp hd
    have hd' : 2*j ∈ doubles := double_iff.mpr ⟨j,hj,rfl⟩
    simp only [peak, reflectedTerm, ite_eq_right hi, ite_eq_left hd', Finsupp.weight_single,
      nsmul_eq_mul, show 2*j/2=j by omega, q, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    rw [two_mul j, pow_add]
    ring
  simp [peak, reflectedTerm, hi, hd, Finsupp.weight_single, nsmul_eq_mul]

private theorem init_peak (p i a : ℕ) :
    Initial (fun j : ℕ => (p:ℝ)^j) (reflectedTerm p i a)
      (monomial (peak p i a) (1:K)) (monomial (peak p i a) 1) :=
  ⟨isWeightedHomogeneous_monomial _ _ _ (peak_weight p i a), by rw [sub_self]; exact OnSupp.zero⟩

private theorem unscale {u : K} (hu : 2*u=1) (x : MvPolynomial ℕ K) :
    C u * (2*x) = x := by
  have he : (2 : MvPolynomial ℕ K)*C u = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg (C (σ := ℕ)) hu
  rw [← mul_assoc, mul_comm (C u), he, one_mul]

theorem factor_column {u : K} (hu : 2*u=1) (hp : 0 < p) (i a : ℕ) (h0 : i = 0 → a = 0) :
    Column p (factor p i a u) (monomial (peak p i a) 1)
      (a • E p i) (a • slotScore p i) (reflectedTerm p i a) := by
  refine ⟨factor_homog (fun i _ => qE p i) u i a, factor_homog (qScore p) u i a, ?_⟩
  by_cases hi : i ∈ indices
  · have hp' := leading_pair hp hi (X : ℕ → MvPolynomial ℕ K)
    rw [leading_eq_shear hp] at hp'
    have he : aeval (shear p (X : ℕ → MvPolynomial ℕ K)) (factor p i a u) = monomial (peak p i a) 1 := by
      simp only [factor, peak, ite_eq_left hi, map_mul, map_pow, map_sub, aeval_C, algebraMap_eq,
        aeval_X, hp'.1, hp'.2, q, unscale hu, add_sub_cancel_right]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [he]
    exact init_peak p i a
  by_cases hd : i ∈ doubles
  · obtain ⟨j, hj, rfl⟩ := double_iff.mp hd
    have hd' : 2*j ∈ doubles := double_iff.mpr ⟨j,hj,rfl⟩
    have hp' := (leading_pair hp hj (X : ℕ → MvPolynomial ℕ K)).2
    rw [leading_eq_shear hp] at hp'
    have hx : Initial (fun i : ℕ => (p:ℝ)^i) ((q p j:ℝ)*(p:ℝ)^j)
        (shear p (X : ℕ → MvPolynomial ℕ K) (2*j)) (X j^q p j) := by
      constructor
      · simpa only [nsmul_eq_mul] using
          (isWeightedHomogeneous_X K (fun i : ℕ => (p:ℝ)^i) j).pow (q p j)
      rw [hp', q, add_sub_cancel_right]
      intro m hm
      have hw := ((Deg.X (w := fun i : ℕ => (p:ℝ)^i) (i := 2*j) le_rfl).C_mul (2:K))
      rw [map_ofNat] at hw
      apply (hw m hm).trans_lt
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, two_mul j, pow_add]
      have hpos : 0 < (p:ℝ)^j := by positivity
      linarith only [mul_pos hpos hpos]
    rw [factor, ite_eq_right hi, ite_eq_left hd', map_pow, aeval_X]
    have he := hx.pow a
    rw [← pow_mul, X_pow_eq_monomial] at he
    rw [peak, ite_eq_right hi, ite_eq_left hd', show 2*j/2=j by omega]
    convert he using 1
    rw [reflectedTerm, ite_eq_right hi, ite_eq_left hd', nsmul_eq_mul,
      q, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, two_mul j, pow_add]
    ring
  have he : aeval (shear p (X : ℕ → MvPolynomial ℕ K)) (factor p i a u) = monomial (peak p i a) 1 := by
    by_cases hz : i = 0
    · simp [factor, peak, hi, hd, h0 hz]
    simp only [factor, peak, ite_eq_right hi, ite_eq_right hd, map_pow, map_mul, aeval_C,
      algebraMap_eq, aeval_X, shear, ite_eq_right hz, unscale hu, X_pow_eq_monomial]
  rw [he]
  exact init_peak p i a

#print axioms factor_homog
#print axioms qE
#print axioms qScore
#print axioms factor_column
end WittABC.Project11.SquareH16
