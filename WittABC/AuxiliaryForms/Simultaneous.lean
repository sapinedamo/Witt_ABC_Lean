import OAI.NumberTheory.ABC.Witt.Defs
import OAI.NumberTheory.ABC.Witt.WeightsBasic
import Mathlib.SetTheory.Cardinal.Finite

/-!
Transport, Appendix A, thm:span-affine, Step 6.
The field-size inequality is non-strict. An affine line through a witness for
the new evaluation avoids all previous kernels except at most one parameter
per old index. This works in every dimension.
-/
namespace WittABC.Generic
open OAI.NumberTheory.ABC.Witt MvPolynomial Finset
noncomputable section

variable {K M ι σ : Type*}

/-- The condition is vacuous for infinite fields. -/
theorem omitScalar (T : Finset K) (h : Finite K → T.card < Nat.card K) :
    ∃ c, c ∉ T := by
  classical
  cases finite_or_infinite K with
  | inl hfin =>
    let _ := Fintype.ofFinite K
    have hlt : T.card < (univ : Finset K).card := by
      simpa [Nat.card_eq_fintype_card] using h hfin
    obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card hlt
    exact ⟨c, hc⟩
  | inr hinf => exact Infinite.exists_notMem_finset T

variable [Field K] [AddCommGroup M] [Module K M]

/-- A common point of nonvanishing in a subspace. The algebraic input is
exactly a separate witness for each prescribed linear functional. -/
theorem simultaneous (V : Submodule K M) (S : Finset ι) (l : ι → M →ₗ[K] K)
    (size : Finite K → S.card ≤ Nat.card K)
    (point : ∀ i ∈ S, ∃ x ∈ V, l i x ≠ 0) :
    ∃ x ∈ V, ∀ i ∈ S, l i x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, V.zero_mem, by simp⟩
  | @insert i S hi ih =>
    have lt : Finite K → S.card < Nat.card K := fun h => by
      simpa only [card_insert_of_notMem hi, Nat.succ_le_iff] using size h
    obtain ⟨x, hx, h⟩ := ih (fun h => (lt h).le)
      (fun j hj => point j (mem_insert_of_mem hj))
    by_cases hx₀ : l i x = 0
    · obtain ⟨y, hy, hy₀⟩ := point i (mem_insert_self ..)
      let bad (j : ι) := -(l j y) / (l j x)
      obtain ⟨c, hc⟩ := omitScalar (S.image bad)
        (fun fin => lt_of_le_of_lt card_image_le (lt fin))
      refine ⟨y + c • x, V.add_mem hy (V.smul_mem c hx), ?_⟩
      intro j hj
      rw [map_add, map_smul, smul_eq_mul]
      rcases mem_insert.mp hj with rfl | hj
      · simpa [hx₀] using hy₀
      · intro he
        exact hc (mem_image.mpr ⟨j, hj,
          (div_eq_iff (h j hj)).mpr (neg_eq_of_add_eq_zero_right he)⟩)
    · exact ⟨x, hx, fun j hj => (mem_insert.mp hj).elim (fun e => e.symm ▸ hx₀) (h j)⟩

variable {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]

/-- Common support and divisibility conditions. Test codomains, substitutions
and divisors may vary with the index. No completeness or grading of the
substitutions is required. -/
def constrained (support : (σ →₀ ℕ) → Prop)
    (ψ : ∀ i, MvPolynomial σ K →ₐ[K] A i) (divisor : ∀ i, A i) :
    Submodule K (MvPolynomial σ K) where
  carrier := {f | OnSupp support f ∧ ∀ i, divisor i ∣ ψ i f}
  zero_mem' := ⟨OnSupp.zero, fun i => by rw [map_zero]; exact dvd_zero _⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨hf.add hg, fun i => by rw [map_add]; exact dvd_add (hf' i) (hg' i)⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨hf.smul c, fun i => ?_⟩
    rw [map_smul, Algebra.smul_def]
    exact dvd_mul_of_dvd_right (hf' i) _

theorem constrained_mem (support : (σ →₀ ℕ) → Prop)
    (ψ : ∀ i, MvPolynomial σ K →ₐ[K] A i) (divisor : ∀ i, A i)
    (f : MvPolynomial σ K) :
    f ∈ constrained support ψ divisor ↔ OnSupp support f ∧ ∀ i, divisor i ∣ ψ i f :=
  Iff.rfl

/-- The actual two-vector output of Step 6. At a test i the prescribed
order is encoded by divisibility by the nᵢ-th power of its test divisor.
The zero polynomial meets every divisibility bound. -/
theorem simultaneousWitt {s p : ℕ} (S : Finset (Fin 2 → W p s K))
    (size : Finite K → S.card ≤ Nat.card K)
    (D E : ℝ) (ψ : ∀ i, WP (Fin 2) s K →ₐ[K] A i) (τ : ∀ i, A i) (n : ι → ℕ)
    (point : ∀ z ∈ S, ∃ f : WP (Fin 2) s K,
      Deg (wt p) D f ∧ Deg (energy p) E f ∧
      (∀ i, τ i ^ n i ∣ ψ i f) ∧ waeval z f ≠ 0) :
    ∃ f : WP (Fin 2) s K, Deg (wt p) D f ∧ Deg (energy p) E f ∧
      (∀ i, τ i ^ n i ∣ ψ i f) ∧ ∀ z ∈ S, waeval z f ≠ 0 := by
  let supp (m : Fin 2 × Fin s →₀ ℕ) :=
    Finsupp.weight (wt p) m ≤ D ∧ Finsupp.weight (energy p) m ≤ E
  let V := constrained supp ψ (fun i => τ i ^ n i)
  let l (z : Fin 2 → W p s K) : WP (Fin 2) s K →ₗ[K] K := (waeval z).toLinearMap
  have h : ∀ z ∈ S, ∃ f ∈ V, l z f ≠ 0 := by
    intro z hz
    obtain ⟨f, hd, he, ht, hn⟩ := point z hz
    exact ⟨f, ⟨fun m hm => ⟨hd m hm, he m hm⟩, ht⟩, hn⟩
  obtain ⟨f, hf, hn⟩ := simultaneous V S l size h
  exact ⟨f, fun m hm => (hf.1 m hm).1, fun m hm => (hf.1 m hm).2, hf.2, hn⟩

#print axioms omitScalar
#print axioms simultaneous
#print axioms constrained_mem
#print axioms simultaneousWitt
end
end WittABC.Generic
