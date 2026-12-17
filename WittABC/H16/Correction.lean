import WittABC.H16.Separation

/-! Transport §6. The polynomial correction precedes substitution into
the Witt ring. Its errors vanish at every label, including replacements. -/
noncomputable section
namespace WittABC.H16
open MvPolynomial Real OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.ABC.Rational.Probes
open OAI.NumberTheory.Transcendence.PolyAction
open Transport (primePool)
open scoped Classical
set_option maxHeartbeats 400000

section Polynomial
variable {σ : Type} (A : Fin 3 → MvPolynomial σ ℤ) (V : Fin 2 → MvPolynomial σ ℤ)

def unity := A 0 * V 0 + A 1 * V 1
def defectPoly := A 0 + A 1 - A 2
def multiplier (i : Fin 3) := unity A V -
  (if i = 0 then V 0 else if i = 1 then V 1 else 0) * defectPoly A

theorem corrected_identity :
    multiplier A V 0 * A 0 + multiplier A V 1 * A 1 = multiplier A V 2 * A 2 := by
  simp [multiplier,unity,defectPoly]
  ring

theorem degree_error {K d : ℕ} (ha : ∀ i, (A i).totalDegree ≤ K)
    (hb : ∀ j, (V j).totalDegree ≤ d) (i : Fin 3) :
    (multiplier A V i - 1).totalDegree ≤ K+d := by
  have he : (defectPoly A).totalDegree ≤ K := by
    unfold defectPoly
    exact (totalDegree_sub ..).trans (max_le ((totalDegree_add ..).trans
      (max_le (ha 0) (ha 1))) (ha 2))
  have hu : (unity A V).totalDegree ≤ K+d := by
    unfold unity
    exact (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (add_le_add (ha 0) (hb 0)))
      ((totalDegree_mul ..).trans (add_le_add (ha 1) (hb 1))))
  have hv : (if i = 0 then V 0 else if i = 1 then V 1 else 0).totalDegree ≤ d := by
    split
    · exact hb _
    · split
      · exact hb _
      · simp
  unfold multiplier
  refine (totalDegree_sub ..).trans (max_le ((totalDegree_sub ..).trans (max_le hu ?_)) ?_)
  · exact (totalDegree_mul ..).trans ((add_le_add hv he).trans_eq (add_comm _ _))
  · simp

end Polynomial

variable (t : Upstream.Ordered)

def signedBlock (i : Fin 2) : MvPolynomial (Coord (widths t)) ℤ :=
  Digits.poly none (fun j : Fin (widths t (.inr i)) => some ⟨.inr i,j⟩)

theorem unit_on_label {z : Coord (widths t) → ℤ} (h : Valid (read z)) (i : Fin 3) :
    eval z (multiplier (digitForm t).a (signedBlock t) i - 1) = 0 := by
  have ha (j : Fin 3) : eval z ((digitForm t).a j) = entry (read z) j := by
    simp only [Form.a,map_prod,map_pow,evalDigit,entry,powIdx]
  have hb (j : Fin 2) : eval z (signedBlock t j) = read z (.inr j) := by
    simp [signedBlock,Digits.poly,read]
  rw [multiplier,map_sub,map_one,map_sub,map_mul,defectPoly,map_sub,map_add,ha,ha,ha,h.2.1,
    sub_self,mul_zero,sub_zero,unity,map_add,map_mul,map_mul,ha,ha,hb,hb,h.2.2,sub_self]

theorem degree_on_digits (i : Fin 3) :
    (multiplier (digitForm t).a (signedBlock t) i - 1).totalDegree ≤ (digitForm t).K + (digits+1) := by
  refine degree_error _ _ ?_ ?_ i
  · intro j
    unfold Form.a
    exact (totalDegree_finsetProd ..).trans ((Finset.sum_le_sum fun x _ =>
      (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ ((digitForm t).deg j x))).trans
        ((digitForm t).bound j))
  · intro j
    unfold signedBlock
    exact Digits.degree _ _

theorem full_congruence (T : ℕ) {z y : Coord (widths t) → ℤ} {p : ℕ}
    (hc : ∀ j, (p:ℤ)^len ∣ z j-y j) (i : Fin 3) (r : Rows t T) (c : Cols t T) :
    (p:ℤ)^len ∣ probe t T z i r c - probe t T y i r c := by
  simp only [probe,Matrix.of_apply]
  split
  · rw [coeff_translate,coeff_translate]
    rw [← Nat.cast_pow]
    apply evaluation_congr
    simpa only [Nat.cast_pow] using hc
  · simp

end WittABC.H16
