import WittABC.H16.Correction
import WittABC.H16.Words
import WittABC.H16.Synchronization

/-! Construction before a focus is chosen. This states exactly what is
available from an exceptional triple, with the costs of the §9 words
left as inequalities for those individual words. -/
noncomputable section
namespace WittABC.H16
open Real NumberField StackPrice Encoding
open OAI.NumberTheory.ABC.Rational.Probes
open OAI.NumberTheory.ABC.Transport
open OAI.NumberTheory.Transcendence.Arith
open WittABC.Transport (primePool)
open scoped Classical
local notation "up" => algebraMap (𝓞 ℚ) ℚ
set_option maxHeartbeats 2000000

theorem arithmetic_inputs (u : WittABC.Triple)
    (h : u.rad ^ 42 ≤ u.c ^ 41) (hh : limit ≤ u.H) :
    let t := Upstream.ordered u
    let T := order t.H
    0 < (T:ℝ) ∧ (T:ℝ) ≤ t.H^5 ∧
    log (Nat.card (Rows t T)) ≤ heightRoot t ^ 5 ∧
    log (Nat.card (Cols t T)) ≤ heightRoot t ^ 5 ∧
    0 ≤ oldCost t ∧ clock * oldCost t ≤ charge t ∧
    ∃ y f, ProbeWitness t y f ∧
      (∀ l i, MvPolynomial.eval (y l) (multiplier (digitForm t).a (signedBlock t) i - 1) = 0) ∧
      (∀ (p : primePool t.H) i r c,
        (p.val:ℤ)^len ∣ probe t T (y none) i r c - probe t T (y (some p)) i r c) ∧
      ∀ {D α δ : Type} [Fintype D] [DecidableEq D] {N : ℕ} (m : D → α) (o : D → δ)
        (R : Fin count → List (Move D))
        (Lw : Scenario t.H → Fin N → Fin count → List (Move D)),
        let U := prefixArray t m o (transports t Lw R) y
        (∀ (p : primePool t.H) i j, List.Forall₂
          (fun (l r : Move D) => red p.val l.mat = red p.val r.mat) (Lw none i j) (Lw (some p) i j)) →
        (∀ p i, wordCost t Lw R (some p) i ≤ T*heightRoot t^995) →
        (∀ i, wordCost t Lw R none i ≤ charge t) →
        ∀ a : List (primePool t.H),
          (∀ i j, (listA t (transports t Lw R) a i j).det ≠ 0) ∧
          (∀ (p : primePool t.H) x,
            (p.val:𝓞 ℚ) ∣ U a (a.length+1) x - U (a++[p]) (a++[p]).length x) ∧
          (∀ (v : Place ℚ) x, v.abv ((up ∘ U a a.length) x) ≤ exp (Gauge.arch v (oldCost t))) ∧
          (∀ (v : Place ℚ) x, v.abv ((up ∘ U a (a.length+1)) x) ≤
            exp (Gauge.arch v (4*(T*t.H)))) := by
  intro t T
  have hh' : limit ≤ t.H := by rwa [Upstream.ordered_H]
  have hd : t.R ≤ (1-1/42)*t.H := by
    rw [Upstream.ordered_R,Upstream.ordered_H]
    exact u.integer42.mpr h
  obtain ⟨y,f,w⟩ := probes_from_triple u h hh
  obtain ⟨hr,hc⟩ := index_sizes t hh' hd
  obtain ⟨hp,hs⟩ := old_separation t hh'
  refine ⟨Nat.cast_pos.mpr (order_pos (height_for_digits hh').2.2),
    Transport.block_at_height (s:=len) (β:=2.754) (by have := len_ge; omega) (by norm_num) hh',
    hr,hc,hp,hs,y,f,w,fun l => unit_on_label t (w.valid l),
    fun p => full_congruence t T (w.liftCongr p),?_⟩
  intro D α δ _ _ N m o R Lw U hcon hout hin a
  exact ⟨list_det t Lw R a,word_extension t Lw R m o w hcon a,
    word_entries t Lw R m o w hh' hout hin a⟩

#print axioms arithmetic_inputs
end WittABC.H16
