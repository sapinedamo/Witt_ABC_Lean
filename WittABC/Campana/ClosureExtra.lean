import WittABC.Campana.SumExtra
import WittABC.Campana.WeightsExtra

/-! Campana, Lemma 3.3 and the logarithmic estimate of §3.4.
The two degrees and the two lifts use one and the same prime. -/
noncomputable section
namespace WittABC.Campana.Extra
open ArithmeticProofFramework ResidueGeometry Polynomial
open OneRow (Wt lifted base alternating hom hom_sum carry_degree)

variable {r : Row} {m x : Fin 3 → ℕ} {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 1600000

namespace Assembly

theorem sum_column (hm : Signature r m) {d₀ d₁ d₂ D e : ℕ}
    {A B : (PrimeFieldClosure p)[X]} {T : ℤ[X]}
    (hT : (X+1)^p-X^p-1=C (p:ℤ)*T) (hD : Orders r m p d₀ d₁ d₂ D)
    (he : e = D ∨ e = D+1) (ha : A.natDegree ≤ e-d₁) (hb : B.natDegree ≤ e-2*p)
    (hz : (X+1)^d₂ ∣ A + T.map (Int.castRingHom (PrimeFieldClosure p))*B) :
    lifted m p e A B ^ r.t ∈ test r m p 2 := by
  obtain ⟨_,hd1,hd2,hpD,_,_,hg1,hg2,hw⟩ := hD
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have ht : 0 < (r.t:ℝ) := Nat.cast_pos.mpr r.t_pos
  have h1 : (G r m 1:ℝ)*p ≤ r.t*(d₁:ℝ) := by exact_mod_cast hg1
  have hs : 0 ≤ (r.deg:ℝ) - second m := sub_nonneg.mpr (Nat.cast_le.mpr (second_le hm))
  have hw' : (r.t:ℝ)*e ≤ r.W*p :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show e ≤ D+1 by omega)) ht.le).trans hw
  have hlim : e*(r.deg:ℝ) - d₁*((r.deg:ℝ)-second m) ≤ r.allowance*p := by
    apply le_of_mul_le_mul_left _ ht
    rw [← mul_assoc (r.t:ℝ) r.allowance, r.total]
    linarith only [mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg r.deg),
      mul_le_mul_of_nonneg_right h1 hs, mul_le_mul_of_nonneg_right (discount hm) hp.le]
  obtain ⟨Q,_,qeq⟩ := hom_sum (by omega : 2*p ≤ e) hd1 (by omega : d₂+d₁ ≤ e)
    ha hb (carry_degree (Fact.out : p.Prime).pos hT (PrimeFieldClosure p)) hz
  let x := base m p 0
  let y := base m p 1
  let L := hom (e-2*p) B x y
  let M := y^d₁ * hom (e-d₂-d₁) Q x y
  have hM : Wt p 1 (r.allowance-d₂*((r.deg:ℝ)/p)) M := by
    refine (((second_group m p).1.pow d₁).mul
      ((unit_group hm p 0).1.homog (unit_group hm p 1).1 (e-d₂-d₁) Q)).mono ?_
    rw [Nat.cast_sub (by omega : d₁ ≤ e-d₂), Nat.cast_sub (by omega : d₂ ≤ e)]
    field_simp
    linarith only [hlim]
  have hL : Wt p 1 (r.allowance-r.deg-second m) L := by
    refine ((unit_group hm p 0).1.homog (unit_group hm p 1).1 (e-2*p) B).mono ?_
    rw [Nat.cast_sub (by omega : 2*p ≤ e), Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    linarith only [hlim, mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hd1) hs]
  have eq : lifted m p e A B = (x+y)^d₂*M +
      L*(alternating m p-y^p * hom p (T.map (Int.castRingHom (PrimeFieldClosure p))) x y) := by
    change hom e A x y + L*alternating m p = _
    unfold M
    rw [← mul_assoc, ← qeq x y]
    unfold L
    ring
  rw [eq]
  exact sum_test hm hg2 hM hL hT

end Assembly

open Assembly

theorem jetMembership (hm : Signature r m) (hf : ∀ i, Full (m i) (x i))
    (hs : x 0 + x 1 = x 2) {T : ℤ[X]} (hT : (X+1)^p-X^p-1=C (p:ℤ)*T)
    {d₀ d₁ d₂ D : ℕ} (hD : Orders r m p d₀ d₁ d₂ D) (e : ℕ) (he : e = D ∨ e = D+1)
    (A B : (PrimeFieldClosure p)[X]) (ha : A.natDegree ≤ e-d₁) (hb : B.natDegree ≤ e-2*p)
    (hx : X^d₀ ∣ A) (hz : (X+1)^d₂ ∣ A + T.map (Int.castRingHom (PrimeFieldClosure p))*B) :
    lifted m p e A B ^ r.t ∈ (input r m x).space 2 r.k 1 p := by
  obtain ⟨hw,hlog⟩ := lifted_weights hm hf hs hD he ha hx B
  unfold Project11.System.space
  rw [Arithmetic.null]
  apply Submodule.mem_sup_right
  refine ⟨⟨hw,hlog⟩,(Submodule.mem_iInf _).mpr ?_⟩
  intro i
  rw [Arithmetic.null, sup_bot_eq]
  change lifted m p e A B ^ r.t ∈ test r m p i
  by_cases hi : i = 2
  · subst i
    exact sum_column hm hT hD he ha hb hz
  · apply column_mem i hw
    apply gen_dvd
    intro j
    rw [Assembly.exponent, if_neg hi]
    obtain ⟨hd0,hd1,_,hep,_,h0,h1,_⟩ := hD
    exact direct_dvd hm (by omega : d₀+d₁ ≤ e) ha hx h0 h1 i hi j

#print axioms Assembly.sum_column
#print axioms jetMembership
end WittABC.Campana.Extra
