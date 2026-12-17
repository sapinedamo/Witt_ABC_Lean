import WittABC.H16.DecoderJetWitt
import OAI.NumberTheory.ABC.Decoder.Decode

/-!
# From a scalar packet test and a Witt certificate to HasDecode

Transport §10, lines 3980–4002. The scalar tests are independent of the
probe matrices, the alternatives, and the choice of target. The matrix
on packets and probe columns is constructed entry by entry.
-/
noncomputable section
namespace WittABC.H16.DecoderJet
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC
open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Decoder
open Matrix MvPolynomial
open scoped Kronecker
set_option maxHeartbeats 800000

variable {k σ L A R D B V M : Type} [Field k] {n p s : ℕ} [Fact p.Prime]
  [Fintype V] [Fintype R] [DecidableEq D]
  {z : L → σ → W p s k} {d r β : ℝ}
  {π : Matrix B V k} {F : L → Fin n → M → Matrix V B k}
  {S : L → A → Matrix R D k} {a : A}

/-- The scalar implication required of polarization and the periodic
packet tests. It has no probe index or target argument. -/
def ScalarTest (z : L → σ → W p s k) (d r β : ℝ)
    (π : Matrix B V k) (F : L → Fin n → M → Matrix V B k) : Prop :=
  ∀ mask : Fin n → M,
  ∃ ψ : WP σ s k →ₗ[k] Matrix (Fin n → B) (Fin n → V) k,
    ∀ (l : L) (P : Fin n → Matrix V B k) (J : Finset (Fin n)),
    (J.card : ℝ) ≤ β*n → (∀ j ∉ J, P j = F l j (mask j)) →
    (ψ 1 * piKronecker P = piKronecker (fun j => π * P j)) ∧
    ∀ f, Deg (wt p) d f → Jet (z l) r f 0 → ψ f * piKronecker P = 0

def assemble (ψ : WP σ s k →ₗ[k] Matrix (Fin n → B) (Fin n → V) k)
    (G : Matrix D R (WP σ s k)) :
    Matrix ((Fin n → B) × D) ((Fin n → V) × R) k :=
  Matrix.of fun x y => ψ (G x.2 y.2) x.1 y.1

omit [DecidableEq D] in
theorem assemble_entry (ψ : WP σ s k →ₗ[k] Matrix (Fin n → B) (Fin n → V) k)
    (G : Matrix D R (WP σ s k)) (P : Matrix (Fin n → V) (Fin n → B) k)
    (U : Matrix R D k) (x y : Fin n → B) (u v : D) :
    (assemble ψ G * (P ⊗ₖ U)) (x,u) (y,v) =
    (ψ ((G * U.map (C (σ := σ × Fin s))) u v) * P) x y := by
  have h (i : R) : G u i * C (U i v) = U i v • G u i := by
    rw [mul_comm,C_mul']
  simp only [Matrix.mul_apply,assemble,Matrix.of_apply,Fintype.sum_prod_type,
    kronecker_apply,Matrix.map_apply,h,map_sum,map_smul,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

omit [Fact p.Prime] [DecidableEq D] in
theorem column_degree {G : Matrix D R (WP σ s k)}
    (h : ∀ i j, Deg (wt p) d (G i j)) (U : Matrix R D k) (u v : D) :
    Deg (wt p) d ((G * U.map (C (σ := σ × Fin s))) u v) := by
  rw [Matrix.mul_apply]
  refine Deg.sum fun j _ => ?_
  rw [mul_comm]
  exact (h u j).C_mul _

theorem decode_of_certificate (hd : 0 ≤ d) (ht : ScalarTest z d r β π F)
    (hcert : ∀ l, HasCert z S a l d r) : HasDecode β S a π F := by
  intro l mask
  obtain ⟨G,hG,he,hi⟩ := hcert l
  obtain ⟨ψ,hψ⟩ := ht mask
  refine ⟨assemble ψ G, ?_⟩
  intro i P J hj hp
  obtain ⟨h₁,h₀⟩ := hψ i P J hj hp
  have eq (U W : Matrix R D k) (u v : D)
      (hj' : Jet (z i) r ((G * U.map (C (σ := σ × Fin s))) u v)
        ((G * W.map (C (σ := σ × Fin s))) u v)) :
      ψ ((G * U.map (C (σ := σ × Fin s))) u v) * piKronecker P =
      ψ ((G * W.map (C (σ := σ × Fin s))) u v) * piKronecker P := by
    have hz := h₀ _ ((column_degree hG U u v).sub (column_degree hG W u v))
      (Jet.sub_zero_iff.mpr hj')
    rwa [map_sub, Matrix.sub_mul, sub_eq_zero] at hz
  constructor
  · intro b
    have hs : piKronecker P ⊗ₖ (S i a - S i b) =
        piKronecker P ⊗ₖ S i a - piKronecker P ⊗ₖ S i b := by
      ext ⟨x,u⟩ ⟨y,v⟩
      simp [mul_sub]
    rw [hs,Matrix.mul_sub,sub_eq_zero]
    ext ⟨x,u⟩ ⟨y,v⟩
    rw [assemble_entry,assemble_entry,eq _ _ _ _ (he i b u v)]
  · intro e
    subst i
    ext ⟨x,u⟩ ⟨y,v⟩
    have hI : Deg (wt p) d ((1 : Matrix D D (WP σ s k)) u v) := by
      rw [Matrix.one_apply]
      split
      · exact Deg.one hd
      · exact Deg.zero
    have hz := h₀ _ ((column_degree hG (S l a) u v).sub hI)
      (Jet.sub_zero_iff.mpr (hi u v))
    rw [map_sub,Matrix.sub_mul,sub_eq_zero] at hz
    rw [assemble_entry,hz,kronecker_apply,Matrix.one_apply,Matrix.one_apply]
    split
    · rw [h₁,mul_one]
    · simp

#print axioms assemble_entry
#print axioms column_degree
#print axioms decode_of_certificate
end WittABC.H16.DecoderJet
