import WittABC.H16.DecoderJetTaylor

/-! Ordinary separation of the centres actually present in a list.
Repeated labels do not consume any extra degree. -/
noncomputable section
namespace WittABC.H16.Direct
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.ABC.Residual
open scoped Classical
set_option maxHeartbeats 600000

variable {σ k : Type} [Field k]

/-- Use a linear factor at every other distinct centre. -/
theorem separator (s : Finset (σ → k)) (a : σ → k) (ha : a ∈ s) (d : ℕ) :
    ∃ G : MvPolynomial σ k, G.totalDegree ≤ (s.card - 1) * (d+1) ∧
      eval a G ≠ 0 ∧ ∀ b ∈ s, b ≠ a → ∀ Q : MvPolynomial σ k,
      ∀ v : Mon σ d, (translate b (G * Q)).coeff v.val = 0 := by
  let u := s.erase a
  have ex (b : σ → k) : ∃ P : MvPolynomial σ k, P.totalDegree ≤ 1 ∧
      eval a P ≠ 0 ∧ (b ≠ a → eval b P = 0) := by
    by_cases h : b = a
    · exact ⟨1,by simp,by simp,by simp [h]⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨X i - C (b i), (totalDegree_sub ..).trans (by simp),
      by simpa using sub_ne_zero.mpr (Ne.symm hi),by simp⟩
  choose P hd he hz using ex
  refine ⟨∏ b ∈ u, P b ^ (d+1), ?_, ?_, ?_⟩
  · refine (totalDegree_finsetProd ..).trans ((Finset.sum_le_sum fun b _ =>
      (totalDegree_pow ..).trans ((Nat.mul_le_mul_left (d+1) (hd b)).trans_eq
        (Nat.mul_one _))).trans ?_)
    simp [u,Finset.card_erase_of_mem ha]
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b _ => by rw [map_pow]; exact pow_ne_zero _ (he b)
  · intro b hb hba Q v
    simp only [map_mul,map_prod,map_pow]
    have h := dvd_coeff_prod_pow_mul u (fun c => translate b (P c))
      (fun _ => d+1) (translate b Q) v.val v.le
    have e : (∏ c ∈ u, constantCoeff (translate b (P c)) ^ (d+1-d)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hba,hb⟩ : b ∈ u)
      simp [constantCoeff_translate,hz b hba]
    rw [e,zero_dvd_iff] at h
    exact h

variable [Finite σ]

/-- One row polynomial returns the required coordinate at the target
and vanishes through the full ordinary order at every other centre. -/
theorem isolated_row (s : Finset (σ → k)) (a : σ → k) (ha : a ∈ s)
    (A : MvPolynomial σ k) (h : eval a A ≠ 0) {d : ℕ} (c : Mon σ d) :
    ∃ Q : MvPolynomial σ k, Q.totalDegree ≤ (s.card - 1) * (d+1) + d ∧
      ∀ b ∈ s, ∀ v : Mon σ d, (translate b (A * Q)).coeff v.val =
        if b = a then (if c = v then 1 else 0) else 0 := by
  obtain ⟨G,hG,h₀,h₁⟩ := separator s a ha d
  obtain ⟨Q,hQ,h₂⟩ := DecoderJet.ordinary_inverse (A*G) a
    (by rw [map_mul]; exact mul_ne_zero h h₀) c
  refine ⟨G * Q,(totalDegree_mul ..).trans (add_le_add hG hQ),?_⟩
  intro b hb v
  split
  · next hba => subst b; rw [← mul_assoc]; exact h₂ v
  · next hba => rw [mul_left_comm]; exact h₁ b hb hba _ v

#print axioms separator
#print axioms isolated_row
end WittABC.H16.Direct
