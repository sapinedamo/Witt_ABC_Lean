import WittABC.Campana.Sum334
import WittABC.Campana.Weights334
import WittABC.Campana.Bound334

/-! Campana Lemma 3.3 for (3,3,4), both normalizations and both degrees.
The final application uses only the global prime theorem of Project 11. -/
noncomputable section
namespace WittABC.Campana.OneRow.Assembly
open ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Finset

variable {m : Fin 3 → ℕ} {p : ℕ} [Fact p.Prime]

open Polynomial
set_option maxHeartbeats 1600000

theorem sum_column (hm : Signature m) {d₀ d₁ d₂ D e : ℕ}
    {A B : (PrimeFieldClosure p)[X]} {T : ℤ[X]}
    (hT : (X+1)^p-X^p-1=C (p:ℤ)*T) (hD : Orders m p d₀ d₁ d₂ D)
    (he : e = D ∨ e = D+1) (ha : A.natDegree ≤ e-d₁) (hb : B.natDegree ≤ e-2*p)
    (hz : (X+1)^d₂ ∣ A + T.map (Int.castRingHom (PrimeFieldClosure p))*B) :
    lifted m p e A B ^ 24 ∈ test m p 2 := by
  obtain ⟨_,hd1,hd2,hpD,_,_,hg1,hg2,hw⟩ := hD
  have h1 : 16*p ≤ 24*d₁ := by
    rw [show G m 1 = 16 by rcases hm with rfl|rfl <;> rfl] at hg1
    exact hg1
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hlim : 24000*(e:ℝ) ≤ 49065*(p:ℝ) := by
    exact_mod_cast (show 24000*e ≤ 49065*p by omega)
  have h1' : 16*(p:ℝ) ≤ 24*d₁ := by exact_mod_cast h1
  obtain ⟨Q,_,qeq⟩ := hom_sum (by omega : 2*p ≤ e) hd1 (by omega : d₂+d₁ ≤ e)
    ha hb (carry_degree (Fact.out : p.Prime).pos hT (PrimeFieldClosure p)) hz
  let x := base m p 0
  let y := base m p 1
  let L := hom (e-2*p) B x y
  let M := y^d₁ * hom (e-d₂-d₁) Q x y
  have hM : Wt p 1 (38.75-d₂*(22/p)) M := by
    refine (((baseWt1 hm p).pow d₁).mul
      ((baseWt hm p 0).homog (baseWt hm p 1) (e-d₂-d₁) Q)).mono ?_
    rw [Nat.cast_sub (by omega : d₁ ≤ e-d₂), Nat.cast_sub (by omega : d₂ ≤ e)]
    field_simp
    linarith only [h1', hlim, hp]
  have hL : Wt p 1 4.75 L := by
    refine ((baseWt hm p 0).homog (baseWt hm p 1) (e-2*p) B).mono ?_
    rw [Nat.cast_sub (by omega : 2*p ≤ e), Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    linarith only [hlim,hp]
  have eq : lifted m p e A B = (x+y)^d₂*M +
      L*(alternating m p-y^p * hom p (T.map (Int.castRingHom (PrimeFieldClosure p))) x y) := by
    change hom e A x y + L*alternating m p = _
    unfold M
    rw [← mul_assoc, ← qeq x y]
    unfold L
    ring
  rw [eq]
  exact sum_test hm hg2 hM hL hT

end WittABC.Campana.OneRow.Assembly

namespace WittABC.Campana.OneRow
open ArithmeticProofFramework Project11 ResidueGeometry Assembly
set_option maxHeartbeats 1600000

theorem jetMembership : JetMembership := by
  intro m x hm hf hs p inst hp T hT c d₀ d₁ d₂ D hD e he A B ha hb hx hz
  obtain ⟨hw,hlog⟩ := lifted_weights hm hf hs hD he ha hx B
  unfold Project11.System.space
  rw [Arithmetic.null]
  apply Submodule.mem_sup_right
  refine ⟨⟨hw,hlog⟩,(Submodule.mem_iInf _).mpr ?_⟩
  intro i
  rw [Arithmetic.null, sup_bot_eq]
  change lifted m p e A B ^ 24 ∈ test m p i
  by_cases hi : i = 2
  · subst i
    exact sum_column hm hT hD he ha hb hz
  · apply column_mem i hw
    apply gen_dvd
    intro j
    rw [Assembly.exponent, if_neg hi]
    obtain ⟨hd0,hd1,_,hep,_,h0,h1,_⟩ := hD
    exact direct_dvd hm (by omega : d₀+d₁ ≤ e) ha hx h0 h1 i hi j

theorem campanaClosed (source : Uniform)
    {a b c : ℕ} (hs : PrimitiveSum a b c) (ha : Full 3 a) (hb : Full 3 b) (hc : Full 4 c) :
    ((max (max a b) c : ℕ) : ℝ) < tower 3 53.449 :=
  campana53449 source jetMembership hs ha hb hc

#print axioms jetMembership
#print axioms campanaClosed
end WittABC.Campana.OneRow
