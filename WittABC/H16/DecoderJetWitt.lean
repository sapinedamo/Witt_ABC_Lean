import WittABC.H16.DecoderJetTaylor
import OAI.NumberTheory.ABC.Witt.Bounds
import OAI.NumberTheory.ABC.Witt.JetBasic
import OAI.NumberTheory.ABC.Certificate

/-!
# Weighted inversion and discarded terms in the correction

Transport, thm:bezout, "Division before truncation" and "Reassembly
of the certificate". The jet radius is inclusive. Translation by a
Witt constant has weight cost zero by OpenAI Witt.Bounds.
-/
noncomputable section
namespace WittABC.H16.DecoderJet
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC
open MvPolynomial
open scoped Classical
set_option maxHeartbeats 900000

variable {p s : ℕ} [Fact p.Prime] {k σ τ : Type} [Field k]

/-- Truncating in coordinates centered at z loses no coefficient of
weight at most d. The result is then written back in the original chart. -/
theorem truncate_at (z : σ → W p s k) (d : ℝ) (f : WP σ s k) :
    ∃ g, Deg (wt p) d g ∧ Jet z d g f := by
  let P := fun m : σ × Fin s →₀ ℕ => Finsupp.weight (wt p) m ≤ d
  let h := keep P (shift z f)
  have he : Deg (wt p) d h := onSupp_keep _ _
  refine ⟨shift (-z) h,he.shift _,Jet.iff_coeff.mpr ?_⟩
  intro m hm
  rw [shift_shift_neg]
  exact (coeff_keep P (shift z f) m).trans (ite_eq_left hm)

/-- An inverse of weight at most the radius, for any nonzero value.
Only the finite geometric series through floor d is needed. -/
theorem witt_inverse (z : σ → W p s k) {d : ℝ} (f : WP σ s k)
    (hne : waeval z f ≠ 0) :
    ∃ g, Deg (wt p) d g ∧ Jet z d (g*f) 1 := by
  obtain ⟨U,hU⟩ := geometric (shift z f) (by rwa [constantCoeff_shift]) ⌊d⌋₊
  obtain ⟨g,hg,hg'⟩ := truncate_at z d (shift (-z) U)
  refine ⟨g,hg,(hg'.mul_right f).trans (Jet.iff_coeff.mpr ?_)⟩
  intro m hm
  rw [map_mul,shift_shift_neg,map_one,mul_comm]
  refine hU m (Nat.le_floor ?_)
  rw [← weight_one]
  exact (weight_mono (w := (1 : σ × Fin s → ℝ)) (one_le_wt p) m).trans hm

/-- Evaluate an integral polynomial on formal Witt variables. -/
def liftPoly (p s : ℕ) [Fact p.Prime] (k : Type) [Field k] :
    MvPolynomial σ ℤ →+* W p s (WP σ s k) :=
  eval₂Hom (Int.castRingHom _) wx

/-- The Witt difference of P(y+U) and P(y) is of slotwise order one.
The proof uses separate homogeneity, so it is valid also in the
presence of carries at the nonzero constant. -/
theorem shifted_difference (y : σ → ℤ) (P : MvPolynomial σ ℤ) :
    WLow (wt p) 1
      (W.map (shift (fun i => (y i : W p s k))) (liftPoly p s k P) -
        (eval y P : W p s (WP σ s k))) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [liftPoly]
  | add P Q hP hQ =>
    rw [map_add,map_add,map_add,Int.cast_add,add_sub_add_comm]
    exact hP.add hQ
  | mul_X P i hP =>
    let A := W.map (shift (fun i => (y i : W p s k))) (liftPoly p s k P)
    let a := (eval y P : W p s (WP σ s k))
    let x := (y i : W p s (WP σ s k))
    have e : W.map (shift (fun j => (y j : W p s k))) (liftPoly p s k (X i)) =
        x + wx i := by simp [liftPoly,x]
    rw [map_mul,map_mul,e,map_mul,eval_X,Int.cast_mul]
    change WLow _ _ (A * (x + wx i) - a * x)
    rw [mul_add,add_sub_right_comm,← sub_mul]
    have hx : WLow (wt p) 0 x := WLow.any (wt_nonneg p)
    have hA : WLow (wt p) 0 A := WLow.any (wt_nonneg p)
    exact (show WLow (wt p) 1 ((A-a)*x) by simpa using hP.mul hx).add
      (by simpa using hA.mul (WLow.wx (i := i)))

theorem shifted_vanishing (y : σ → ℤ) {P : MvPolynomial σ ℤ} (h : eval y P = 0) :
    WLow (wt p) 1 (W.map (shift (fun i => (y i : W p s k))) (liftPoly p s k P)) := by
  simpa only [h, Int.cast_zero, sub_zero] using shifted_difference (p:=p) (s:=s) (k:=k) y P

/-- The cutoff can count only the error variables by taking v zero
on all other variables. The discarded terms then vanish through d. -/
theorem truncate_substitution (z : σ → W p s k) (d : ℝ)
    (x : τ → W p s (WP σ s k)) (v : τ → ℝ)
    (hv : ∀ i, WLow (wt p) (v i) (W.map (shift z) (x i))) (f : WP τ s k) :
    Jet z d (waeval x f)
      (waeval x (keep (fun m => Finsupp.weight (scaledWt p v) m ≤ d) f)) := by
  let P := fun m : τ × Fin s →₀ ℕ => Finsupp.weight (scaledWt p v) m ≤ d
  have h : High (scaledWt p v) d (f - keep P f) :=
    fun m hm => lt_of_not_ge (onSupp_sub_keep P f m hm)
  rw [Jet,← map_sub,algHom_waeval]
  exact h.waeval_scaled hv

/-- A common unnormalized result of reassembly can be normalized at any
one label where the scalar is a unit on jets. The other products remain
equal. The extra degree allowance is exactly the inclusive radius. -/
theorem normalize {L A R D : Type} [Fintype R] [DecidableEq D]
    {z : L → σ → W p s k} {S : L → A → Matrix R D k} {a : A} {l : L}
    {d r : ℝ} {f : WP σ s k} (hn : waeval (z l) f ≠ 0)
    (G : Matrix D R (WP σ s k)) (hg : ∀ u v, Deg (wt p) d (G u v))
    (he : ∀ i b u v, Jet (z i) r ((G * (S i a).map (C (σ := σ × Fin s))) u v) ((G * (S i b).map (C (σ := σ × Fin s))) u v))
    (hf : ∀ u v, Jet (z l) r ((G * (S l a).map (C (σ := σ × Fin s))) u v)
      (f * (1 : Matrix D D (WP σ s k)) u v)) :
    HasCert z S a l (d+r) r := by
  obtain ⟨g,hg',hgf⟩ := witt_inverse (d:=r) (z l) f hn
  refine ⟨g • G,?_,?_,?_⟩
  · intro u v
    rw [add_comm]
    exact hg'.mul (hg u v)
  · intro i b u v
    rw [Matrix.smul_mul,Matrix.smul_mul]
    exact (he i b u v).mul_left g
  · intro u v
    rw [Matrix.smul_mul]
    refine ((hf u v).mul_left g).trans ?_
    rw [← mul_assoc]
    have he' := hgf.mul_right ((1 : Matrix D D (WP σ s k)) u v)
    rw [one_mul] at he'
    exact he'

#print axioms truncate_at
#print axioms witt_inverse
#print axioms shifted_difference
#print axioms shifted_vanishing
#print axioms truncate_substitution
#print axioms normalize
end WittABC.H16.DecoderJet
