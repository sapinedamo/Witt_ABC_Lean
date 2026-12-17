import WittABC.H16.DecoderJetInverse
import WittABC.H16.DecoderJetSupports

/-!
# Robust decoding on the actual arithmetic probes

Uses the labels, Taylor matrices and inclusive cutoffs of Transport
§6, the number of channels and b_* in §7 and the robust conclusion
in §10. The support construction below admits arbitrary input matrices
in corrupted channels. Its repetition instance spends one block per
label. It makes no assertion about the volume or transport budgets.
-/
noncomputable section
namespace WittABC.H16.DecoderJet
open OAI.NumberTheory.ABC.Decoder
open scoped Classical
set_option maxHeartbeats 1500000

variable (t : Upstream.Ordered) (T : ℕ) {L : Type} [Fintype L]
  (y : L → Coord (widths t) → ℤ) (hy : ∀ l, Valid (read (y l)))

include hy in
theorem decode_readable :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p →
    ∀ {V B M : Type} [Fintype V] {n : ℕ} {β : ℝ}
      {π : Matrix B V (ZMod p)} {F : L → Fin n → M → Matrix V B (ZMod p)},
      Readable β π F →
      HasDecode β (fun l i => (integralProbe t T (y l) i).map (red p)) 0 π F := by
  obtain ⟨N,h⟩ := eventually_inverse t T y hy
  refine ⟨N,?_⟩
  intro p inst hp V B M _ n β π F hs
  exact decode_of_readable hs (h p hp)

include hy in
theorem decode_code :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p →
    ∀ (B M Γ : Type) [Fintype B] [Fintype Γ] {n : ℕ} {β : ℝ} (w : L → Fin n → Γ),
      (∀ i l, i ≠ l → 2 * (β*n) < (distance w i l : ℝ)) →
      (∀ l j m, collapse (ZMod p) B Γ * codeSection (ZMod p) B M w l j m = 1) ∧
      HasDecode β (fun l i => (integralProbe t T (y l) i).map (red p)) 0
        (collapse (ZMod p) B Γ) (codeSection (ZMod p) B M w) := by
  obtain ⟨N,h⟩ := decode_readable t T y hy
  refine ⟨N,?_⟩
  intro p inst hp B M Γ _ _ n β w hw
  exact ⟨collapse_code w,h p hp (readable_of_separated (code_separated hw))⟩

theorem error_budget : 0 < count ∧ 1 / Transport.bStar len 2.754 < 1/2 := by
  have hn : 0 < count := lt_of_lt_of_le (by have := digits_large.1; omega) digit_scale.2
  have hs : (1:ℝ) ≤ len := by exact_mod_cast (show 1 ≤ len by have := len_ge; omega)
  have hb : 2 < Transport.bStar len 2.754 := by
    unfold Transport.bStar
    nlinarith only [hs,Real.log_nonneg hs,
      mul_nonneg (show (0:ℝ) ≤ len by positivity) (Real.log_nonneg hs)]
  exact ⟨hn,one_div_lt_one_div_of_lt (by norm_num) hb⟩

/-- On *all* the chosen H16 labels, including the original and every
replacement. Both projection and sections are independent of target,
pattern, alternative, packet and bad-channel values. -/
theorem h16_decode (z : Labels t) (hz : ∀ l, Valid (read (z l))) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p →
    ∀ (B M : Type) [Fintype B],
      let π := collapse (ZMod p) B (Scenario t.H)
      let F := codeSection (ZMod p) B M (fun (l : Scenario t.H) (_ : Fin count) => l)
      (∀ l j m, π * F l j m = 1) ∧
      HasDecode (1 / Transport.bStar len 2.754)
        (fun l i => (tested t z l i).map (red p)) 0 π F := by
  obtain ⟨N,h⟩ := decode_readable t (order t.H) z hz
  refine ⟨N,?_⟩
  intro p inst hp B M _ π F
  exact ⟨collapse_code _,h p hp
    (readable_of_separated (repeat_separated error_budget.1 error_budget.2))⟩

#print axioms decode_readable
#print axioms decode_code
#print axioms error_budget
#print axioms h16_decode
end WittABC.H16.DecoderJet
