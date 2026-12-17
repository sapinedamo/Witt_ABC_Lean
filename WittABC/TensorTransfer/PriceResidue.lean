import WittABC.TensorTransfer.PricePrefix
import WittABC.TensorTransfer.T2Masks
import WittABC.TensorTransfer.T2Recovery

/-! Transport §§10–13. Match the integral arrays to the two tensors in the
common residue test, and select a joint recovery prime after fixing the
focus. The cofinality of the arithmetic data is explicit. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open WittABC.TensorTransfer
open NumberField Filter
open scoped Classical

set_option maxHeartbeats 1800000

variable {O K k L R C B V α D δ J : Type} [CommRing O] [Field K] [NumberField K] [Field k]
variable {n N : ℕ}

theorem maskReduction [Fintype J] (q : O →+* k) (m : D → α) (o : D → δ)
    (A : Fin N → Fin n → Matrix D D ℤ) (Q : Probes N R C O)
    (L : Fin N → Fin n → Matrix D J k) (U : Fin n → Matrix J D k)
    (h : ∀ i j, (A i j).map (Int.castRingHom k) = L i j * U j) :
    q ∘ integral m o A Q = Masks.masked m o L U (fun i l => (Q i l).map q) := by
  rw [integralMap]
  funext ⟨⟨a,x,⟨i,l,y,c⟩,d⟩,r⟩
  simp only [array,Masks.masked,h]

theorem decoderPull [Fintype R] [Fintype V] {β : ℝ}
    {S : L → Fin 3 → Matrix R C k} {π : Matrix B V k}
    {F : L → Fin n → δ → Matrix V B k} (h : HasDecode β S 0 π F)
    (σ : Fin N → L) :
    HasDecode β (S ∘ σ) 0 π (F ∘ σ) := by
  intro i d
  obtain ⟨dec,hd⟩ := h (σ i) d
  refine ⟨dec,?_⟩
  intro j P E hE hP
  have h₀ := hd (σ j) P E hE hP
  exact ⟨h₀.1,fun e => h₀.2 (congrArg σ e)⟩

theorem testBlocks (q : O →+* k) (S : L → Fin 3 → Matrix R C O)
    (σ : Fin N → L) (i : Fin N) :
    let P := fun j l => (differences S σ i.val j l).map q
    let Q := fun j l => (spike S σ i 0 j l).map q
    let S' := fun j l => (S (σ j) l).map q
    (∀ j l, ∃ k, P j l = S' j 0 - S' j k) ∧
      (∀ j l, Q j l = 0 ∨ (j = i ∧ Q j l = S' j 0)) := by
  intro P Q S'
  constructor
  · intro j l
    by_cases h : j < i
    · exact ⟨l,by ext; simp [P,S',differences,h]⟩
    · exact ⟨0,by ext; simp [P,S',differences,h]⟩
  · intro j l
    by_cases h : j = i ∧ l = 0
    · rcases h with ⟨rfl,rfl⟩
      exact Or.inr ⟨rfl,by simp [Q,S',spike]⟩
    · exact Or.inl (by ext; simp [Q,spike,h])

/-- One prime and one recovery predicate for a fixed focus and every
active rectangle. The input predicate may specify arbitrary local data,
including the complete decoder and the arithmetic congruences. -/
theorem selectPrime {P : ColdPrice K} (recov : Recovery P)
    {X : Type} [Finite X] (lay : Layout Plane X) (focus : X → 𝓞 K) (w : ℝ)
    (N D n s m : ℕ) (good : ∀ p, (𝓞 K →+* ZMod p) → ℕ → ℕ → Prop)
    (h : ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (q : 𝓞 K →+* ZMod p) (b v : ℕ),
      good p q b v ∧ b ≤ v ∧ v ≤ p^(s*m)) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (q : 𝓞 K →+* ZMod p) (b v : ℕ) (W : UpperPrice (ZMod p)),
      good p q b v ∧ W.Recovers w (p^(1+2*n*s*m)) P q lay focus ∧
      (∀ h : ℕ, h ≤ n → N*D^(2*n)*(b*v)^h ≤ p^(1+2*n*s*m)) ∧
      Nat.card X*(b^n)^2 ≤ p^(1+2*n*s*m) := by
  obtain ⟨p,⟨hp,q,b,v,hgood,hb,hv⟩,hr,hf,ht⟩ :=
    (h.and_eventually ((recov lay focus w (1+2*n*s*m)).and
      ((eventually_ge_atTop (Nat.card X)).and (eventually_ge_atTop (N*D^(2*n)))))).exists
  obtain ⟨W,hW⟩ := hr q
  exact ⟨p,hp,q,b,v,W,hgood,hW,recovery_size hp.out.pos hb hv ht hf⟩

#print axioms maskReduction
#print axioms decoderPull
#print axioms testBlocks
#print axioms selectPrime

end WittABC.StackPrice
