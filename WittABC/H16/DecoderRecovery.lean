import WittABC.H16.VariableArrays

/-! Transport §§9–10. One reduction works at all positions of a fixed
integral list. Its two size tests also cover the midpoint rectangle. -/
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

variable {L R C D α δ B V : Type} {n N : ℕ}
variable [Fintype R] [Fintype C] [Fintype D] [Fintype α] [Fintype δ]
variable [Fintype B] [Fintype V]

/-- The midpoint operation uses the four legs before adjoining the probe. -/
def rectangle (n N : ℕ) (B D V : Type) [Fintype B] [Fintype D] [Fintype V] :=
  Nat.card ((Fin n → B) × (Fin n → D) × (Fin N × (Fin n → D)) × (Fin n → V))

theorem lower {k : Type} [Field k] [Nonempty B]
    {pr : Matrix B V k} {F : Matrix V B k} (h : pr * F = 1) : size B ≤ size V := by
  have hc : Fintype.card B ≤ Fintype.card V := calc
    _ = (pr * F).rank := by rw [h, Matrix.rank_one]
    _ ≤ pr.rank := Matrix.rank_mul_le_left _ _
    _ ≤ _ := Matrix.rank_le_card_width _
  unfold size
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hc)

/-- The field may be required to avoid an arbitrary finite initial segment,
e.g. including the exceptional primes for every local jet inverse. -/
theorem recover_all {P : ColdPrice ℚ} (hr : Recovery P) (r : Design) (s Λ : ℝ)
    (m : D → α) (o : D → δ) (A : Fin N → Fin n → Matrix D D ℤ)
    (S : L → Fin 3 → Matrix R C (𝓞 ℚ)) (σ : Fin N → L)
    (B V : Type) [Fintype B] [Fintype V]
    (red : ∀ p : ℕ, 𝓞 ℚ →+* ZMod p) (cutoff : ℕ) :
    let z := marking r.mu (n*(r.cB*Λ*s^6*log s))
    let u := sites (Support.layout (1/r.uL) (r.gap*Λ) (0.318/s^2))
    let J := arrayLayout (1/r.uL) (r.gap*Λ) (0.318/s^2) n N α D δ R C
    let width := max 2 (Flat.width (fullSites u))
    ∃ p : ℕ, cutoff < p ∧ ∃ _hp : Fact p.Prime,
      Function.Surjective (red p) ∧
      Nat.card (FocusIdx z (Format n N α D δ R C)) * Nat.card (Fin n → B) ^ 2 ≤ p ∧
      rectangle n N B D V ≤ p ∧
      ∀ i : Fin N, ∃ W : UpperPrice (ZMod p),
        W.Recovers width p P (red p) (focal J (u 2) (u 0) (u 3) z)
          (focus z (integral m o A (differences S σ i.val)) (integral m o A (spike S σ i 0))) := by
  intro z u J width
  let L' := focal J (u 2) (u 0) (u 3) z
  let T := fun i : Fin N =>
    focus z (integral m o A (differences S σ i.val)) (integral m o A (spike S σ i 0))
  have hall : ∀ᶠ p : ℕ in atTop, ∀ i : Fin N, ∀ [_hp : Fact p.Prime],
      ∃ W : UpperPrice (ZMod p), W.Recovers width p P (red p) L' (T i) := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [hr L' (T i) width 1] with p h
    intro hp
    simpa only [pow_one] using h (red p)
  obtain ⟨k,hk⟩ := eventually_atTop.1 hall
  let a := Nat.card (FocusIdx z (Format n N α D δ R C)) * Nat.card (Fin n → B) ^ 2
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes
    (max (max k (cutoff + 1)) (max a (rectangle n N B D V)))
  obtain ⟨⟨h₀,h₁⟩,h₂,h₃⟩ := (and_congr max_le_iff max_le_iff).mp (max_le_iff.mp hp)
  let : Fact p.Prime := ⟨hprime⟩
  exact ⟨p,h₁,this,ZMod.ringHom_surjective _,h₂,h₃,fun i => hk p h₀ i⟩

#print axioms lower
#print axioms recover_all
end WittABC.H16.Direct
