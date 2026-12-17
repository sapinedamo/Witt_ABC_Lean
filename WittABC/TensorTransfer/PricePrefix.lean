import WittABC.TensorTransfer.PriceProbe

/-! §§10 and 13. Work over an integral coefficient ring with a residue
field and an embedding in the characteristic zero field of the price.
A single list of labels may contain arbitrary repetitions. -/

noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

set_option maxHeartbeats 2400000

variable {O k K L R C B V α δ D : Type} [CommRing O] [Field k] [Field K] {n N : ℕ}

def integral (m : D → α) (o : D → δ)
    (A : Fin N → Fin n → Matrix D D ℤ) (Q : Probes N R C O) :
    Format n N α D δ R C → O :=
  array m o (fun i j => (A i j).map (Int.castRingHom O)) Q

theorem integralMap (m : D → α) (o : D → δ)
    (A : Fin N → Fin n → Matrix D D ℤ) (Q : Probes N R C O) (e : O →+* K) :
    e ∘ integral m o A Q =
    array m o (fun i j => (A i j).map (Int.castRingHom K)) (fun i l => (Q i l).map e) := by
  rw [integral, arrayMap]
  have h (i : Fin N) (j : Fin n) :
      ((A i j).map (Int.castRingHom O)).map e = (A i j).map (Int.castRingHom K) := by
    ext
    simp
  simp only [h]

def interval (pc err : ℝ) (p : WithBot ℝ) : Prop :=
  ∃ u : ℝ, p = ↑u ∧ pc-err ≤ u ∧ u ≤ pc

variable [Fintype R] [Nonempty R] [Fintype C] [Nonempty C]
variable [Fintype D] [Nonempty D] [Finite α] [Nonempty α] [Finite δ] [Nonempty δ]
variable [CharZero K] (P : PlanePrice (trivAV K))
variable {m : D → α} {o : D → δ} {A : Fin N → Fin n → Matrix D D ℤ}
variable {e : O →+* K} {a g b lambdaR t : ℝ}

theorem integralPrice (hm : Balanced m) (ho : Balanced o)
    {i : Fin N} {l : Fin 3} {Q : Probes N R C O}
    (hA : ∀ j, (A i j).det ≠ 0) (hQ : HasLeftInv ((Q i l).map e))
    (ha : 0 < a) (hg : 0 < g) (hb : 0 ≤ b) (hpos : 0 ≤ lambdaR)
    (him : size α ≤ b) (hom : size δ ≤ lambdaR*g*b)
    (hq : Real.log ((Nat.card R : ℝ)/Nat.card C) ≤ n)
    (ht : t^2 ≤ 1) (hsmall : g+1 ≤ 0.001*(t^2*b)) :
    interval (budget n a g t α D δ R) (((1/a + lambdaR)/4 + 0.001)*(n*t^2*b))
      (P.val (arrayLayout a g t n N α D δ R C) (e ∘ integral m o A Q)) := by
  rw [integralMap]
  have h := arrayPrice (Q := fun i l => (Q i l).map e) (i := i) (l := l)
    P hm ho hA hQ ha hg hb hpos him hom hq ht hsmall
  exact ⟨_, P.val_eq_real _ h.1, h.2⟩

variable [Nonempty B] [Fintype V]
variable {S : L → Fin 3 → Matrix R C O}
variable {β : ℝ} {π : Matrix B V k} {F : L → Fin n → δ → Matrix V B k}
variable {q : O →+* k}

/-- Both simultaneous lower estimates and upper estimates, for every
nonempty prefix and first spike of a list. In particular the old prefix
and its extension have the same bounds. -/
theorem prefixPrices (hm : Balanced m) (ho : Balanced o)
    (hA : ∀ i j, (A i j).det ≠ 0) (hs : separate S)
    (hq : Function.Surjective q) (he : Function.Injective e)
    (hβ : 0 ≤ β) (hπ : ∀ s j d, π * F s j d = 1)
    (hd : HasDecode β (fun s l => (S s l).map q) 0 π F)
    (ha : 0 < a) (hg : 0 < g) (hb : 0 ≤ b) (hpos : 0 ≤ lambdaR)
    (him : size α ≤ b) (hom : size δ ≤ lambdaR*g*b)
    (hr : Real.log ((Nat.card R : ℝ)/Nat.card C) ≤ n)
    (ht : t^2 ≤ 1) (hsmall : g+1 ≤ 0.001*(t^2*b))
    (σ : Fin N → L) :
    let valid := fun Q : Probes N R C O =>
      interval (budget n a g t α D δ R) (((1/a + lambdaR)/4 + 0.001)*(n*t^2*b))
        (P.val (arrayLayout a g t n N α D δ R C) (e ∘ integral m o A Q))
    (∀ j : ℕ, 0 < j → j ≤ N → valid (differences S σ j)) ∧
      (∀ i, valid (spike S σ i 0)) := by
  constructor
  · intro j hj hj'
    let i : Fin N := ⟨0,by omega⟩
    have h := (prefixRank hq he hβ hπ hd hs σ i (j := j) hj).1
    exact integralPrice P hm ho (hA i) h ha hg hb hpos him hom hr ht hsmall
  · intro i
    have h := (prefixRank hq he hβ hπ hd hs σ i (j := N) i.isLt).2
    exact integralPrice P hm ho (hA i) h ha hg hb hpos him hom hr ht hsmall

#print axioms integralMap
#print axioms integralPrice
#print axioms prefixPrices

end WittABC.StackPrice
