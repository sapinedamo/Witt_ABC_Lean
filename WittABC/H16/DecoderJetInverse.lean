import WittABC.H16.DecoderJetTaylor
import WittABC.H16.Correction
import WittABC.H16.PolarMinor

/-!
# One ordinary inverse on the three disjoint arithmetic blocks

S. Pineda Montoya, Transport §6 (Zenodo 3.0.0), thm:bezout.
Here each of the three block polynomials is inverted separately at one
label. The arithmetic validity identities guarantee that all three
constant terms survive at every sufficiently large prime. This supplies
a label-dependent inverse, with no Witt weight claim across labels.
-/
noncomputable section
namespace WittABC.H16.DecoderJet
open NumberField MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Classical
set_option maxHeartbeats 1400000

def red (p : ℕ) : 𝓞 ℚ →+* ZMod p :=
  (Int.castRingHom (ZMod p)).comp Rat.ringOfIntegersEquiv.toRingHom

theorem red_surjective (p : ℕ) : Function.Surjective (red p) := by
  intro x
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  exact ⟨(a : 𝓞 ℚ), map_intCast (red p) a⟩

variable (t : Upstream.Ordered) (T : ℕ)

/-- The conclusion holds for the replacements as well as the initial
triple and does not require positivity of the signed digits. -/
theorem factor_nonzero {y : Coord (widths t) → ℤ} (hy : Valid (read y)) (i : Fin 3) :
    eval y (factorPoly t T i) ≠ 0 := by
  have nz := hy.1 i
  unfold entry at nz
  unfold factorPoly
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro x hx
  rw [map_pow,evalDigit]
  refine pow_ne_zero _ ?_
  intro he
  have h := Finset.prod_ne_zero_iff.mp nz x hx
  rw [he,zero_pow (by omega : x.val+1 ≠ 0)] at h
  exact h rfl

theorem room (i : Fin 3) : ordinary T ≤ rowDeg t T i := by
  apply le_trans _ (Nat.le_add_left T _)
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ digitPos]
  have h : (1:ℝ) ≤ digits := by exact_mod_cast (show 1 ≤ digits by have := digits_large.1; omega)
  exact le_mul_of_one_le_right (by positivity) h

variable {k : Type} [Field k]

/-- Actual reduced probes, with the three polynomial blocks assembled
before the alternative is chosen. -/
theorem inverse_at_label (y : Coord (widths t) → ℤ) (r : 𝓞 ℚ →+* k)
    (hn : ∀ i, (eval y (factorPoly t T i) : k) ≠ 0) :
    ∃ C : Matrix (Cols t T) (Rows t T) k, ∀ i,
      C * (integralProbe t T y i).map r = 1 := by
  let φ := Int.castRingHom k
  let A := fun i => MvPolynomial.map φ (factorPoly t T i)
  have ha (i) : eval (φ ∘ y) (A i) ≠ 0 := by
    unfold A
    rw [← map_eval]
    exact hn i
  choose Q hQ hInv using fun (i : Fin 3) (u : Cols t T) =>
    ordinary_inverse (A i) (φ ∘ y) (ha i) u
  refine ⟨Matrix.of fun u a => (Q a.1 u).coeff a.2.val, ?_⟩
  intro i
  ext u v
  rw [Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · refine Eq.trans ?_ ((reassemble (A i) (Q i u) (φ ∘ y)
      ((hQ i u).trans (room t T i)) v.val).trans ((hInv i u v).trans (by
        by_cases e : u = v <;> simp [Matrix.one_apply, e])))
    refine Finset.sum_congr rfl ?_
    intro m _
    simp only [integralProbe,Matrix.of_apply,Matrix.map_apply,probe,ite_true,map_intCast]
    congr 1
    change φ _ = _
    rw [← coeff_map_apply,map_translate,map_mul,map_monomial,map_one]
  · intro j _ hj
    simp [integralProbe,probe,hj]

theorem eventually_inverse {L : Type} [Fintype L] (y : L → Coord (widths t) → ℤ)
    (hy : ∀ l, Valid (read (y l))) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p → ∀ l,
      ∃ C : Matrix (Cols t T) (Rows t T) (ZMod p), ∀ i,
        C * (integralProbe t T (y l) i).map (red p) = 1 := by
  let b := fun a : L × Fin 3 => (eval (y a.1) (factorPoly t T a.2)).natAbs
  refine ⟨Finset.univ.sup b, ?_⟩
  intro p inst hp l
  apply inverse_at_label
  intro i
  exact Polar.Minor.survives _ (factor_nonzero t T (hy l) i)
    ((Finset.le_sup (f := b) (Finset.mem_univ (l,i))).trans_lt hp)

#print axioms red_surjective
#print axioms factor_nonzero
#print axioms room
#print axioms inverse_at_label
#print axioms eventually_inverse
end WittABC.H16.DecoderJet
