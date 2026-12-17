import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Campana §3.2, Lemma 3.2 in the chart y = 1.
For F = A + B L we construct both coefficients by a kernel argument.
The second row comes from the polynomial derivation in the manuscript.
Independence follows by clearing the denominator of the derivative of A/B. -/

noncomputable section
namespace WittABC.Campana.Determinant
open Polynomial Module
variable {K : Type*} [Field K]

private theorem addOne_ne : (X + 1 : K[X]) ≠ 0 := by
  simpa using X_add_C_ne_zero (1 : K)

private theorem addOne_monic : (X + 1 : K[X]).Monic := by
  simpa using monic_X_add_C (1 : K)

private theorem addOne_degree : (X + 1 : K[X]).natDegree = 1 := by
  simp

private theorem product_degree (a b : ℕ) :
    ((X : K[X]) ^ a * (X + 1) ^ b).natDegree = a + b := by
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ addOne_ne),
    natDegree_X_pow, natDegree_pow, addOne_degree, mul_one]

private theorem joint_dvd {a b : ℕ} {P : K[X]} (hx : X ^ a ∣ P)
    (hz : (X + 1) ^ b ∣ P) : X ^ a * (X + 1) ^ b ∣ P := by
  have h : IsCoprime (X : K[X]) (X + 1) := ⟨-1, 1, by ring⟩
  exact h.pow.mul_dvd hx hz

private def residue {d : ℕ} {P : K[X]} (hm : P.Monic) (hd : P.natDegree = d) :
    K[X] →ₗ[K] degreeLT K d :=
  (modByMonicHom P).codRestrict (degreeLT K d) fun f => by
    apply mem_degreeLT.mpr
    rw [← hd, ← degree_eq_natDegree hm.ne_zero]
    exact degree_modByMonic_lt f hm

private theorem bounds_of_member {d : ℕ} (A : degreeLT K (d + 1)) :
    A.val.natDegree ≤ d := by
  by_cases h : A.val = 0
  · simp [h]
  exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h).2 (mem_degreeLT.mp A.property))

/-- The two affine vanishing conditions cost at most d₀ + d₂.
The bound on the degree of A already imposes order d₁ at infinity. -/
theorem coefficient_pair (carry : K[X]) {d₀ d₂ m n : ℕ}
    (hdim : m + n + 1 = d₀ + d₂) :
    ∃ A B : K[X], A.natDegree ≤ m ∧ B.natDegree ≤ n ∧ B ≠ 0 ∧
      X ^ d₀ ∣ A ∧ (X + 1) ^ d₂ ∣ A + carry * B := by
  let U := degreeLT K (m + 1)
  let V := degreeLT K (n + 1)
  let first : U × V →ₗ[K] K[X] := U.subtype.comp (LinearMap.fst K U V)
  let second : U × V →ₗ[K] K[X] := V.subtype.comp (LinearMap.snd K U V)
  have mz : ((X + 1 : K[X]) ^ d₂).Monic := addOne_monic.pow _
  have dz : ((X + 1 : K[X]) ^ d₂).natDegree = d₂ := by
    rw [natDegree_pow, addOne_degree, mul_one]
  let conditions : U × V →ₗ[K] degreeLT K d₀ × degreeLT K d₂ :=
    ((residue (monic_X_pow d₀) (natDegree_X_pow d₀)).comp first).prod
      ((residue mz dz).comp (first + (LinearMap.mulLeft K carry).comp second))
  have hdim' : finrank K (degreeLT K d₀ × degreeLT K d₂) < finrank K (U × V) := by
    rw [finrank_eq_card_basis (degreeLT.basisProd K d₀ d₂),
        finrank_eq_card_basis (degreeLT.basisProd K (m+1) (n+1)), Fintype.card_fin,
        Fintype.card_fin]
    omega
  obtain ⟨⟨A, B⟩, hker, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := conditions) hdim')
  have hzero := LinearMap.mem_ker.mp hker
  have hx : X ^ d₀ ∣ A.val := (modByMonic_eq_zero_iff_dvd (monic_X_pow _)).mp
    (congrArg (fun r => r.1.val) hzero)
  have hz : (X + 1) ^ d₂ ∣ A.val + carry * B.val := (modByMonic_eq_zero_iff_dvd mz).mp
    (congrArg (fun r => r.2.val) hzero)
  have ha := bounds_of_member (d := m) A
  refine ⟨A.val, B.val, ha, bounds_of_member B, ?_, hx, hz⟩
  intro hb
  rw [hb, mul_zero, add_zero] at hz
  have ha0 : A.val ≠ 0 := fun e => hn (Prod.ext (Subtype.ext e) (Subtype.ext hb))
  have hle := natDegree_le_of_dvd (joint_dvd hx hz) ha0
  rw [product_degree] at hle
  omega

variable {p : ℕ}

/-- The carry is formed by division over the integers, before mapping to K. -/
theorem exists_integral_carry (hp : p.Prime) :
    ∃ T : ℤ[X], (X + 1)^p - X^p - 1 = C (p : ℤ) * T := by
  let : Fact p.Prime := ⟨hp⟩
  let P : ℤ[X] := (X + 1)^p - X^p - 1
  have h : P.map (Int.castRingHom (ZMod p)) = 0 := by
    simp only [P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, map_X,
      Polynomial.map_one, add_pow_char, one_pow]
    ring
  apply (C_dvd_iff_dvd_coeff (p : ℤ) P).mpr
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  have hc := congrArg (fun F : (ZMod p)[X] => F.coeff i) h
  simpa using hc

theorem carry_derivative (K : Type*) [Field K] (hp : 0 < p) {T : ℤ[X]}
    (hT : (X + 1)^p - X^p - 1 = C (p : ℤ) * T) :
    derivative (T.map (Int.castRingHom K)) = (X+1)^(p-1) - X^(p-1) := by
  have hc : C (p : ℤ) ≠ 0 := C_ne_zero.mpr (by exact_mod_cast hp.ne')
  have h := congrArg derivative hT
  rw [map_sub, map_sub, derivative_pow, map_add, derivative_one, derivative_X, add_zero,
      mul_one, derivative_X_pow, sub_zero, derivative_C_mul, ← mul_sub] at h
  rw [derivative_map, mul_left_cancel₀ hc h.symm]
  simp

def secondConstant (p : ℕ) (A B : K[X]) :=
  X * (X + 1) * (derivative A - X ^ (p - 1) * B)

def secondLinear (B : K[X]) := X * (X + 1) * derivative B

def det (p : ℕ) (A B : K[X]) := A * secondLinear B - B * secondConstant p A B

private theorem det_eq (p : ℕ) (A B : K[X]) :
    det p A B = X * (X + 1) *
      (A * derivative B - B * derivative A + X ^ (p - 1) * B ^ 2) := by
  unfold det secondLinear secondConstant
  ring

/-- A derivative has zero coefficient in every degree congruent to −1 mod p.
Here the leading term of the alleged derivative is in precisely that degree. -/
theorem derivative_obstruction [CharP K p] (hp : 0 < p) {B : K[X]} (hb : B ≠ 0)
    (F : K[X]) : derivative F ≠ X ^ (p - 1) * B ^ p := by
  intro he
  have hn : X ^ (p - 1) * B ^ p ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hb)
  have hcoeff := leadingCoeff_ne_zero.mpr hn
  rw [← coeff_natDegree, natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hb),
    natDegree_X_pow, natDegree_pow] at hcoeff
  have hz : ((p - 1 + p * B.natDegree : ℕ) : K) + 1 = 0 := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one,
      show p - 1 + p * B.natDegree + 1 = p + p * B.natDegree by omega,
      Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero K p, zero_mul, zero_add]
  apply hcoeff
  rw [← he, coeff_derivative, hz, mul_zero]

theorem det_ne_zero [CharP K p] (hp : 0 < p) (A : K[X]) {B : K[X]} (hb : B ≠ 0) :
    det p A B ≠ 0 := by
  intro he
  rw [det_eq] at he
  have h := (mul_eq_zero.mp he).resolve_left (mul_ne_zero X_ne_zero addOne_ne)
  have hpow : B ^ (p - 1) * B = B ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp]
  have hprod : A * B ^ (p - 1) * B = A * B ^ p := by rw [mul_assoc, hpow]
  have hd := congrArg derivative hprod
  rw [derivative_mul, derivative_mul (f := A) (g := B ^ p), derivative_pow B p,
    CharP.cast_eq_zero K p,
    map_zero, zero_mul, zero_mul, mul_zero, add_zero] at hd
  apply derivative_obstruction hp hb (A * B ^ (p - 1))
  apply mul_right_cancel₀ hb
  calc
    _ = derivative A * B ^ p - A * B ^ (p - 1) * derivative B := eq_sub_of_add_eq hd
    _ = (-(A * derivative B - B * derivative A)) * B ^ (p - 1) := by
      rw [← hpow]
      ring
    _ = (X ^ (p - 1) * B ^ 2) * B ^ (p - 1) := by
      rw [show -(A * derivative B - B * derivative A) = X ^ (p - 1) * B ^ 2 by
        exact neg_eq_iff_add_eq_zero.mpr h]
    _ = X ^ (p - 1) * B ^ p * B := by
      rw [← hpow]
      ring

private theorem scaled_dvd {A U : K[X]} {d : ℕ} (hd : d ≤ p)
    (h : U ^ d ∣ A) (V B : K[X]) :
    U ^ d ∣ U * V * (derivative A - U ^ (p - 1) * B) := by
  have hp : U ^ (d-1) ∣ U ^ (p-1) := pow_dvd_pow U (by omega)
  have hm : U ^ (d-1) ∣ derivative A - U ^ (p-1) * B :=
    (pow_sub_one_dvd_derivative_of_pow_dvd h).sub (hp.mul_right _)
  have hu : U ^ d ∣ U * U ^ (d-1) := by
    rw [← pow_succ']
    exact pow_dvd_pow _ (by omega)
  rw [mul_right_comm]
  exact (hu.trans (mul_dvd_mul_left _ hm)).mul_right _

/-- Translation to L₂ preserves the determinant and both divisibility tests.
The translated constant coefficient is A + carry·B. -/
theorem translated_divisibility {d₀ d₂ : ℕ} (h₀ : d₀ ≤ p) (h₂ : d₂ ≤ p)
    (A B carry : K[X]) (hc : derivative carry = (X+1)^(p-1) - X^(p-1))
    (hx : X^d₀ ∣ A) (hz : (X+1)^d₂ ∣ A + carry * B) :
    X^d₀ ∣ secondConstant p A B ∧
    (X+1)^d₂ ∣ secondConstant p A B + carry * secondLinear B ∧
    X^d₀ * (X+1)^d₂ ∣ det p A B := by
  have hfirst : X^d₀ ∣ secondConstant p A B := scaled_dvd h₀ hx (X+1) B
  have hsecond : (X+1)^d₂ ∣ secondConstant p A B + carry * secondLinear B := by
    convert scaled_dvd h₂ hz X B using 1
    unfold secondConstant secondLinear
    rw [map_add, derivative_mul, hc]
    ring
  refine ⟨hfirst, hsecond, joint_dvd ((hx.mul_right _).sub (hfirst.mul_left _)) ?_⟩
  have he : det p A B = (A + carry * B) * secondLinear B -
      B * (secondConstant p A B + carry * secondLinear B) := by unfold det; ring
  rw [he]
  exact (hz.mul_right _).sub (hsecond.mul_left _)

private theorem second_degrees {m n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (hgap : n + p ≤ m) {A B : K[X]} (ha : A.natDegree ≤ m) (hb : B.natDegree ≤ n) :
    (secondConstant p A B).natDegree ≤ m + 1 ∧ (secondLinear B).natDegree ≤ n + 1 := by
  have hfront : (X * (X + 1) : K[X]).natDegree ≤ 2 :=
    natDegree_mul_le_of_le natDegree_X.le addOne_degree.le
  have hda : (derivative A).natDegree ≤ m - 1 :=
    (natDegree_derivative_le _).trans (by omega)
  have hdb : (derivative B).natDegree ≤ n - 1 :=
    (natDegree_derivative_le _).trans (by omega)
  have hm := natDegree_sub_le_of_le hda (natDegree_mul_le_of_le
    (natDegree_X_pow (R := K) (p-1)).le hb)
  exact ⟨(natDegree_mul_le_of_le hfront hm).trans (by omega),
    (natDegree_mul_le_of_le hfront hdb).trans (by omega)⟩

/-- Exact product of the finite root factors, with a nonzero scalar. -/
theorem factorization [CharP K p] (hp : 0 < p) {m n d₀ d₂ : ℕ} (hn : 0 < n)
    (hgap : n + p ≤ m) (hdim : m + n + 1 = d₀ + d₂)
    {A B : K[X]} (ha : A.natDegree ≤ m) (hb : B.natDegree ≤ n) (hb0 : B ≠ 0)
    (hdvd : X ^ d₀ * (X + 1) ^ d₂ ∣ det p A B) :
    ∃ c : K, c ≠ 0 ∧ det p A B = X ^ d₀ * (X + 1) ^ d₂ * C c := by
  obtain ⟨ha', hb'⟩ := second_degrees hp hn hgap ha hb
  have hbound : (det p A B).natDegree ≤ d₀ + d₂ :=
    (natDegree_sub_le_of_le (natDegree_mul_le_of_le ha hb')
      (natDegree_mul_le_of_le hb ha')).trans (by omega)
  have hne := det_ne_zero hp A hb0
  obtain ⟨Q, he⟩ := hdvd
  rw [he] at hne hbound
  have hq : Q ≠ 0 := right_ne_zero_of_mul hne
  rw [natDegree_mul (left_ne_zero_of_mul hne) hq, product_degree] at hbound
  have hc := eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega)
  exact ⟨Q.coeff 0, fun e => hq (hc.trans (by rw [e, map_zero])), he.trans (congrArg _ hc)⟩

/-- In a chart with x, x+1 nonzero the two t-th powers cannot both vanish. -/
theorem one_power_ne_zero {A B : K[X]} {d₀ d₂ : ℕ} {c : K} (hc : c ≠ 0)
    (he : det p A B = X ^ d₀ * (X + 1) ^ d₂ * C c)
    {x : K} (hx : x ≠ 0) (hz : x + 1 ≠ 0) (L : K) (t : ℕ) :
    (A.eval x + B.eval x * L) ^ t ≠ 0 ∨
      ((secondConstant p A B).eval x + (secondLinear B).eval x * L) ^ t ≠ 0 := by
  have hd : (det p A B).eval x ≠ 0 := by
    rw [he]
    simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hz)) hc
  by_cases h : A.eval x + B.eval x * L = 0
  · refine Or.inr (pow_ne_zero _ ?_)
    intro hg
    apply hd
    unfold det
    rw [eval_sub, eval_mul, eval_mul, eq_neg_of_add_eq_zero_left h,
      eq_neg_of_add_eq_zero_left hg]
    ring
  exact Or.inl (pow_ne_zero _ h)

/-- Campana Lemma 3.2 in the affine chart y=1, with m=D−d₁, n=D−2p.
The two rows work uniformly in the chart point and fibre coordinate. -/
theorem exists_pair [CharP K p] (hp : 0 < p) {m n d₀ d₂ : ℕ}
    (hn : 0 < n) (hgap : n + p ≤ m) (hdim : m + n + 1 = d₀ + d₂)
    (h₀ : d₀ ≤ p) (h₂ : d₂ ≤ p) (carry : K[X])
    (hc : derivative carry = (X+1)^(p-1) - X^(p-1)) :
    ∃ A B : K[X], A.natDegree ≤ m ∧ B.natDegree ≤ n ∧ X^d₀ ∣ A ∧
      (X+1)^d₂ ∣ A + carry * B ∧ (secondConstant p A B).natDegree ≤ m + 1 ∧
      (secondLinear B).natDegree ≤ n + 1 ∧ X^d₀ ∣ secondConstant p A B ∧
      (X+1)^d₂ ∣ secondConstant p A B + carry * secondLinear B ∧
      (∀ x : K, x ≠ 0 → x+1 ≠ 0 → ∀ L : K, (A.eval x + B.eval x * L)^24 ≠ 0 ∨
        ((secondConstant p A B).eval x + (secondLinear B).eval x * L)^24 ≠ 0) := by
  obtain ⟨A, B, ha, hb, hb0, hx, hz⟩ := coefficient_pair carry hdim
  obtain ⟨ha', hb'⟩ := second_degrees hp hn hgap ha hb
  obtain ⟨hx', hz', hd⟩ := translated_divisibility h₀ h₂ A B carry hc hx hz
  obtain ⟨c, hne, he⟩ := factorization hp hn hgap hdim ha hb hb0 hd
  exact ⟨A, B, ha, hb, hx, hz, ha', hb', hx', hz', fun _ hu hv L =>
    one_power_ne_zero hne he hu hv L 24⟩

#print axioms coefficient_pair
#print axioms exists_integral_carry
#print axioms carry_derivative
#print axioms derivative_obstruction
#print axioms det_ne_zero
#print axioms translated_divisibility
#print axioms factorization
#print axioms one_power_ne_zero
#print axioms exists_pair
end WittABC.Campana.Determinant
