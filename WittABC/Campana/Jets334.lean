import WittABC.Campana.Transfer334
import Mathlib.Algebra.Polynomial.Homogenize

/-! Campana §§3.2–3.3. A concrete polynomial membership problem for the
two weights D and D+1. No vanishing hypothesis enters the local problem. -/
noncomputable section
namespace WittABC.Campana.OneRow
open ArithmeticProofFramework Project11 Polynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ResidueGeometry

def Orders (m : Fin 3 → ℕ) (p d₀ d₁ d₂ D : ℕ) : Prop :=
  d₀ ≤ p ∧ d₁ ≤ p ∧ d₂ ≤ p ∧ 2*p < D ∧
  2*D+1 = 2*p + d₀ + d₁ + d₂ ∧
  G m 0 * p ≤ 24*d₀ ∧ G m 1 * p ≤ 24*d₁ ∧ G m 2 * p ≤ 24*d₂ ∧
  24000 * (D+1) ≤ 49065*p

theorem orders {m : Fin 3 → ℕ} (hm : Signature m) {p : ℕ} (hp : 930 < p) :
    ∃ d₀ d₁ d₂ D, Orders m p d₀ d₁ d₂ D := by
  let a := (2*p+2)/3
  let b := (3*p+3)/4
  let parity := (a+a+b+1)%2
  let D := p + (a+a+b)/2
  rcases hm with rfl|rfl
  · refine ⟨a, a+parity, b, D, ?_⟩
    norm_num [Orders, G, a, b, parity, D]
    omega
  · refine ⟨b, a+parity, a, D, ?_⟩
    norm_num [Orders, G, a, b, parity, D]
    omega

abbrev RingAt (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime] :=
  idealMvPowerSeries (PrimeFieldClosure p) (fun _ : Slot m => 2)

variable (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime]

def base (i : Fin 3) : RingAt m p :=
  ∏ j : Fin (m i), MvPolynomial.X
    (⟨(⟨i,j⟩,0), Nat.zero_lt_succ 1⟩ : elimInr (fun _ : Slot m => 2)) ^ (m i + j.val)

def slotOne (i : Fin 3) : RingAt m p :=
  (MvPolynomial.aeval (aevalIdentity p (fun _ : Slot m => 2)
    (PrimeFieldClosure p)) (mono m i)).coeff 1

def alternating : RingAt m p :=
  base m p 1 ^ p * slotOne m p 0 - base m p 0 ^ p * slotOne m p 1

def lifted (D : ℕ) (A B : (PrimeFieldClosure p)[X]) : RingAt m p :=
  let subst := MvPolynomial.aeval ![base m p 0, base m p 1]
  subst (A.homogenize D) + subst (B.homogenize (D-2*p)) * alternating m p

/-- What remains of §3.3, entirely in polynomial spaces. The single carry
must work for both weights and for every pair satisfying the chart orders.
There is no lower bound on the height, and no conclusion about evaluation. -/
def JetMembership : Prop :=
  ∀ (m x : Fin 3 → ℕ), Signature m → (∀ i, Full (m i) (x i)) → x 0 + x 1 = x 2 →
    ∀ (p : ℕ) [Fact p.Prime], 930 < p →
      ∀ T : ℤ[X], (X + 1)^p - X^p - 1 = C (p:ℤ) * T →
      let c := T.map (Int.castRingHom (PrimeFieldClosure p))
      ∀ d₀ d₁ d₂ D, Orders m p d₀ d₁ d₂ D →
      ∀ e, (e = D ∨ e = D+1) →
      ∀ A B : (PrimeFieldClosure p)[X], A.natDegree ≤ e-d₁ → B.natDegree ≤ e-2*p →
        X^d₀ ∣ A → (X+1)^d₂ ∣ A + c*B →
        lifted m p e A B ^ 24 ∈ (input m x).space 2 930 1 p

theorem base_eval {x : Fin 3 → ℕ} (hm : Signature m)
    (hf : ∀ i, Full (m i) (x i)) (i : Fin 3) :
    (input m x).atPoint 2 p (base m p i) = (x i : PrimeFieldClosure p) := by
  have eq (a : ℤ) : (a : WittVector p (PrimeFieldClosure p)).coeff 0 =
      (a : PrimeFieldClosure p) := map_intCast WittVector.constantCoeff a
  erw [base, map_prod]
  have h := congrArg (fun n : ℕ => (n : PrimeFieldClosure p))
    (coord_product (hf i) (by have := hm.lower i; omega))
  rw [Nat.cast_prod] at h
  refine Eq.trans (Finset.prod_congr rfl fun j _ => ?_) h
  erw [map_pow, Nat.cast_pow, System.atPoint, ev, MvPolynomial.aeval_X]
  change ((↑(coord (m i) (x i) j) : ℤ) : WittVector p (PrimeFieldClosure p)).coeff 0 ^ _ = _
  rw [eq, Int.cast_natCast]

theorem eval_lifted {D : ℕ} (hD : 2*p ≤ D) (f : RingAt m p →ₐ[PrimeFieldClosure p] PrimeFieldClosure p)
    (hy : f (base m p 1) ≠ 0) {A B : (PrimeFieldClosure p)[X]} (ha : A.natDegree ≤ D)
    (hb : B.natDegree ≤ D-2*p) :
    let z := f (base m p 0) / f (base m p 1)
    let L := f (alternating m p) / f (base m p 1)^(2*p)
    f (lifted m p D A B) = (A.eval z + B.eval z * L) * f (base m p 1)^D := by
  let v : Fin 2 → RingAt m p := ![base m p 0, base m p 1]
  have eq (P : MvPolynomial (Fin 2) (PrimeFieldClosure p)) :
      f (MvPolynomial.aeval v P) = MvPolynomial.eval (f ∘ v) P := by
    have hh : f.comp (MvPolynomial.aeval v) = MvPolynomial.aeval (f ∘ v) := by
      ext i
      simp
    exact DFunLike.congr_fun hh P
  dsimp only [lifted]
  rw [map_add, map_mul, eq, eq, eval_homogenize ha (f ∘ v) hy, eval_homogenize hb (f ∘ v) hy]
  simp only [Function.comp_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [pow_sub₀ _ hy hD]
  ring

#print axioms orders
#print axioms base_eval
#print axioms eval_lifted
end WittABC.Campana.OneRow
