import WittABC.H16.Scenario

/-! The common right word is selected before a slot or a replacement.
The individual words may depend on both. -/
noncomputable section
namespace WittABC.H16
open OAI.NumberTheory.ABC.Transport
open WittABC.Transport (primePool)
open NumberField StackPrice Encoding
open OAI.NumberTheory.Transcendence.Arith
open Real
open scoped Classical
set_option maxHeartbeats 1500000

variable (t : Upstream.Ordered) {D α δ : Type} {N : ℕ} [Fintype D] [DecidableEq D]
variable (Lw : Scenario t.H → Fin N → Fin count → List (Move D))
    (Rw : Fin count → List (Move D))

def transports (l : Scenario t.H) := Encoding.array (Lw l) Rw

theorem list_det (a : List (primePool t.H)) (i : Fin N) (j : Fin count) :
    (listA t (transports t Lw Rw) a i j).det ≠ 0 :=
  array_det _ _ _ _

theorem list_product (a : List (primePool t.H)) (k : Type) [Field k]
    (i : Fin N) (j : Fin count) :
    (listA t (transports t Lw Rw) a i j).map (Int.castRingHom k) =
      (word (Lw (fillLabels N none some a i) i j)).mat.map (Int.castRingHom k) *
      (word (Rw j)).mat.map (Int.castRingHom k) := array_product _ _ _ _ _

variable (m : D → α) (o : D → δ) {z : Labels t} {f : Place ℚ → ℝ}

theorem word_extension (w : ProbeWitness t z f)
    (hc : ∀ (p : primePool t.H) i j, List.Forall₂
      (fun (l r : Move D) => red p.val l.mat = red p.val r.mat) (Lw none i j) (Lw (some p) i j))
    (a : List (primePool t.H)) (p : primePool t.H) :
    let U := prefixArray t m o (transports t Lw Rw) z
    ∀ x, (p.val:𝓞 ℚ) ∣ U a (a.length+1) x - U (a++[p]) (a++[p]).length x := by
  refine scenario_extension t (order t.H) m o (transports t Lw Rw) ?_ z w.liftCongr a p
  intro q i j y x
  have h : red q.val (transports t Lw Rw none i j) =
      red q.val (transports t Lw Rw (some q) i j) := by
    rw [transports,transports,Encoding.array,Encoding.array,red_join,red_join,
      word_congr _ _ _ (hc q i j)]
  rw [← CharP.intCast_eq_zero_iff (ZMod q.val) q.val,Int.cast_sub,sub_eq_zero]
  exact congrArg (fun A => A y x) h

local notation "up" => algebraMap (𝓞 ℚ) ℚ

def wordCost (l : Scenario t.H) (i : Fin N) :=
  (∑ j, ((Lw l i j).map Move.cost).sum) + (∑ j, ((Rw j).map Move.cost).sum)

theorem word_entries (w : ProbeWitness t z f) (hh : limit ≤ t.H)
    (hout : ∀ p i, wordCost t Lw Rw (some p) i ≤ order t.H*heightRoot t^995)
    (hin : ∀ i, wordCost t Lw Rw none i ≤ charge t)
    (a : List (primePool t.H)) :
    let U := prefixArray t m o (transports t Lw Rw) z
    (∀ (v : Place ℚ) x, v.abv ((up ∘ U a a.length) x) ≤ exp (Gauge.arch v (oldCost t))) ∧
    (∀ (v : Place ℚ) x, v.abv ((up ∘ U a (a.length+1)) x) ≤
      exp (Gauge.arch v (4*(order t.H*t.H)))) := by
  have ho (p : primePool t.H) (i : Fin N) (v : Place ℚ) (y x : Fin count → D) :
      v.abv (∏ j, (transports t Lw Rw (some p) i j (y j) (x j):ℚ)) ≤
        exp (Gauge.arch v (order t.H * heightRoot t^995)) := by
    refine product_le (fun j => Encoding.join (word (Lw (some p) i j)) (word (Rw j))) ?_ v y x
    simpa only [Encoding.join,word_cost,Finset.sum_add_distrib,wordCost] using hout p i
  have hi := array_transport (Lw none) Rw (s:=(len:ℝ)) (T:=(order t.H:ℝ)) (h:=t.H) hin
  have h := fun j => prefix_entries t m o (transports t Lw Rw) w hh a j ho hi
  constructor
  · simpa only [ite_eq_left (le_refl a.length)] using h a.length
  · simpa only [ite_eq_right (Nat.not_succ_le_self a.length)] using h (a.length+1)

end WittABC.H16
