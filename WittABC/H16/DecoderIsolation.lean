import WittABC.H16.DecoderSeparator
import WittABC.H16.DecoderJetInverse

/-! An ordinary decoder on a list of bounded distinct support.
It works with scalar sections and arbitrary errors in every channel. -/
noncomputable section
namespace WittABC.H16.Direct
open NumberField Real StackPrice TensorTransfer Filter
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.HeightPrice (Menu)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open WittABC.Transport (primePool marking steps regime regime_correct scale_aux volumeScale mass workB)
open scoped Classical
set_option maxHeartbeats 1700000

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
variable {k L : Type} [Field k]

/-- The number of distinct centres, allowing any repetition and any ordering. -/
def supportSize {ι : Type} [DecidableEq ι] [Fintype L] (y : L → ι) := (Finset.univ.image y).card

theorem scalar_decode {R C δ : Type} [Fintype R] [DecidableEq C]
    (S : L → Fin 3 → Matrix R C k) (n : ℕ) (β : ℝ)
    (h : ∀ a, ∃ U : Matrix C R k, (∀ b i, U * S b 0 = U * S b i) ∧ U * S a 0 = 1) :
    HasDecode β S 0 (1 : Matrix Unit Unit k) (fun _ (_ : Fin n) (_ : δ) => 1) := by
  intro a _
  obtain ⟨U,hU,ha⟩ := h a
  refine ⟨(1 : Matrix (Fin n → Unit) (Fin n → Unit) k) ⊗ₖ U, ?_⟩
  intro b P _ _ _
  constructor
  · intro i
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_sub, hU b i, sub_self, Matrix.kronecker_zero]
  · intro e
    subst b
    rw [← Matrix.mul_kronecker_mul, ha, Matrix.one_mul]
    simp only [Matrix.one_mul]

variable (t : Upstream.Ordered) (T : ℕ) [Fintype L]

/-- No separation of reductions is required. A collision makes the two
reduced probes equal, and both receive the target row. -/
theorem isolate (y : L → Coord (widths t) → ℤ) (r : 𝓞 ℚ →+* k)
    (hsize : (supportSize y - 1) * (ordinary T + 1) + ordinary T ≤ T)
    (a : L) (hn : ∀ i, (eval (y a) (factorPoly t T i) : k) ≠ 0) :
    ∃ U : Matrix (Cols t T) (Rows t T) k, ∀ b i,
      U * (integralProbe t T (y b) i).map r =
        if (Int.castRingHom k) ∘ y b = (Int.castRingHom k) ∘ y a then 1 else 0 := by
  let φ := Int.castRingHom k
  let A := fun i => MvPolynomial.map φ (factorPoly t T i)
  let z := fun b => φ ∘ y b
  let s := Finset.univ.image z
  have hs (l : L) : z l ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ l)
  have hcard : s.card ≤ supportSize y := by
    rw [show s = (Finset.univ.image y).image (fun x => φ ∘ x) from
      by rw [Finset.image_image]; rfl]
    unfold supportSize
    exact Finset.card_image_le (f:=fun x : Coord (widths t) → ℤ => φ ∘ x)
      (s:=Finset.univ.image y)
  have ha (i) : eval (z a) (A i) ≠ 0 := by
    unfold z A
    rw [← map_eval]
    exact hn i
  choose Q hQ hInv using fun (i : Fin 3) (u : Cols t T) =>
    isolated_row s (z a) (hs a) (A i) (ha i) u
  have hd (i : Fin 3) (u : Cols t T) : (Q i u).totalDegree ≤ rowDeg t T i := by
    exact (hQ i u).trans ((Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hcard 1)) _).trans
        (hsize.trans (Nat.le_add_left ..)))
  refine ⟨Matrix.of fun u b => (Q b.1 u).coeff b.2.val, ?_⟩
  intro b i
  ext u v
  rw [Matrix.mul_apply,Fintype.sum_sigma,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · refine Eq.trans ?_ ((DecoderJet.reassemble (A i) (Q i u) (z b)
      (hd i u) v.val).trans ((hInv i u (z b) (hs b) v).trans ?_))
    · refine Finset.sum_congr rfl ?_
      intro m _
      simp only [integralProbe,Matrix.of_apply,Matrix.map_apply,probe,ite_true,map_intCast]
      congr 1
      change φ _ = _
      rw [← coeff_map_apply,map_translate,map_mul,map_monomial,map_one]
    · unfold z φ
      split <;> simp [Matrix.one_apply]
  · intro j _ hj
    simp [integralProbe,probe,hj]

theorem decode_large (y : L → Coord (widths t) → ℤ) (hy : ∀ l, Valid (read (y l)))
    (hsize : (supportSize y - 1) * (ordinary T + 1) + ordinary T ≤ T) :
    ∃ cutoff : ℕ, ∀ (p : ℕ) [Fact p.Prime], cutoff < p → ∀ (δ : Type) (n : ℕ) (β : ℝ),
      HasDecode β (fun l i => (integralProbe t T (y l) i).map (DecoderJet.red p))
        0 (1 : Matrix Unit Unit (ZMod p)) (fun _ (_ : Fin n) (_ : δ) => 1) := by
  let b := fun a : L × Fin 3 => (eval (y a.1) (factorPoly t T a.2)).natAbs
  refine ⟨Finset.univ.sup b, ?_⟩
  intro p inst hp δ n β
  apply scalar_decode
  intro a
  obtain ⟨U,hU⟩ := isolate t T y (DecoderJet.red p) hsize a (fun i =>
    Polar.Minor.survives _ (DecoderJet.factor_nonzero t T (hy a) i)
      ((Finset.le_sup (f := b) (Finset.mem_univ (a,i))).trans_lt hp))
  exact ⟨U,fun l i => (hU l 0).trans (hU l i).symm,by rw [hU, ite_eq_left rfl]⟩

#print axioms scalar_decode
#print axioms isolate
#print axioms decode_large
end WittABC.H16.Direct
