import WittABC.Campana.MergedDirect
import WittABC.Campana.BoundsExtra

/-!
The two direct groups use disjoint variables. Multiply their divisibilities
in the slot ring, before taking any quotient by the relation. The sum
column remains separate and uses the original low-jet argument.
-/
noncomputable section
namespace WittABC.Campana.Merged
open Extra Extra.Assembly ArithmeticProofFramework ResidueGeometry Polynomial
open PrimePowerModules.WittCoordinatePolynomials
open OneRow (RingAt Wt lifted)
set_option maxHeartbeats 1600000

variable {r : Row} {m x : Fin 3 → ℕ} {p : ℕ} [Fact p.Prime]

theorem disjoint (r : Row) (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime] :
    IsRelPrime (gen r m p 1) (gen r m p 0) := by
  rw [gen_eq, gen_eq]
  refine IsRelPrime.prod_left fun j _ => IsRelPrime.prod_right fun l _ => ?_
  apply IsRelPrime.pow
  unfold OneRow.Assembly.factor
  apply MvPolynomial.X_prime.irreducible.isRelPrime_iff_not_dvd.mpr
  rw [MvPolynomial.X_dvd_X]
  intro he
  have hs := congrArg (fun v : elimInr (fun _ : Slot m => 2) => v.val.1.1) he
  exact (show (1 : Fin 3) ≠ 0 by decide) hs

theorem directGen (hm : Signature r m) (p : ℕ) [Fact p.Prime] :
    grpOver p _ (PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _) (direct r m)) ^ 2 =
      gen r m p 0 * gen r m p 1 := by
  simp only [gen, direct, column, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    ite_false, map_mul, map_pow, mul_pow, ← pow_mul, twice hm]

theorem directMem {P : RingAt m p} (hm : Signature r m) (hw : Wt p 1 r.k P)
    (h0 : gen r m p 0 ∣ P) (h1 : gen r m p 1 ∣ P) :
    P ∈ (Submodule.span (PrimeFieldClosure p) {
        grpOver p _ (PrimeFieldClosure p) (MvPolynomial.map (Int.castRingHom _) (direct r m)) ^ 2}
        ⊔ rel r m p) * submoduleDep p _ (PrimeFieldClosure p) 1 r.k := by
  obtain ⟨Q,hQ,hP⟩ := quotient 0 hw h0
  rw [hP] at h1
  obtain ⟨R,hR,eq⟩ := quotient 1 hQ ((disjoint r m p).dvd_of_dvd_mul_left h1)
  rw [directGen hm, hP, eq, ← mul_assoc]
  exact Submodule.mul_mem_mul (Submodule.mem_sup_left
    (Submodule.subset_span (Set.mem_singleton _))) hR

theorem jets (hm : Signature r m) (hf : ∀ i, Full (m i) (x i))
    (hs : x 0 + x 1 = x 2) {T : ℤ[X]} (hT : (X+1)^p-X^p-1=C (p:ℤ)*T)
    {d₀ d₁ d₂ D : ℕ} (hD : Orders r m p d₀ d₁ d₂ D) (e : ℕ) (he : e = D ∨ e = D+1)
    (A B : (PrimeFieldClosure p)[X]) (ha : A.natDegree ≤ e-d₁) (hb : B.natDegree ≤ e-2*p)
    (hx : X^d₀ ∣ A) (hz : (X+1)^d₂ ∣ A + T.map (Int.castRingHom (PrimeFieldClosure p))*B) :
    lifted m p e A B ^ r.t ∈ (pair r m x).space 2 r.k 1 p := by
  obtain ⟨hw,hlog⟩ := lifted_weights hm hf hs hD he ha hx B
  unfold Project11.System.space
  rw [Arithmetic.null]
  apply Submodule.mem_sup_right
  refine ⟨⟨hw,hlog⟩,(Submodule.mem_iInf _).mpr ?_⟩
  intro i
  rw [Arithmetic.null, sup_bot_eq]
  fin_cases i
  · have dvd (l : Fin 3) (hl : l ≠ 2) : gen r m p l ∣ lifted m p e A B ^ r.t := by
      apply gen_dvd
      intro j
      rw [Assembly.exponent, ite_eq_right hl]
      obtain ⟨hd0,hd1,_,hep,_,h0,h1,_⟩ := hD
      exact direct_dvd hm (by omega : d₀+d₁ ≤ e) ha hx h0 h1 l hl j
    exact directMem hm hw (dvd 0 (by decide)) (dvd 1 (by decide))
  · exact sum_column hm hT hD he ha hb hz

theorem obstruction (hm : Signature r m) (hf : ∀ i, Full (m i) (x i))
    (hs : x 0 + x 1 = x 2) :
    ¬ ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p:ℤ) ∣ (pair r m x).avoid ∧ r.k < p ∧
      ∀ F ∈ (pair r m x).space 2 r.k 1 p, (pair r m x).atPoint 2 p F = 0 :=
  no_vanishing_family hm hf hs (fun p _ F => F ∈ (pair r m x).space 2 r.k 1 p)
    (jets hm hf hs)

#print axioms jets
#print axioms obstruction
end WittABC.Campana.Merged
