import WittABC.H16.PrimitiveValues
import WittABC.H16.PrimitiveDigits
import WittABC.H16.PrimitiveHeight
import WittABC.H16.Point

/-! Transport Lemma 6.1 on the actual variables and prime pool.
The estimates are uniform in the original label. -/

noncomputable section
namespace WittABC.H16
open Real Transport
set_option exponentiation.threshold 512
set_option maxHeartbeats 2200000

theorem primitiveReplacement {s k p : ℕ} {H : ℝ} {d : Slot (s^2) → ℕ}
    (hs : 0 < s) (hd : ∀ i, 0 < d i ∧ d i ≤ k+1)
    (hk : (1000000:ℝ) ≤ k) (hsk : (s:ℝ)^4 ≤ k)
    (hH : 0 < H) (hx : (k:ℝ)^5 ≤ H^(1/1000:ℝ))
    (hp : p.Prime) (hp' : (p:ℝ) ≤ H^100) (z : Coord d → ℤ) (hz : Valid (read z)) :
    ∃ y : Coord d → ℤ, Valid (read y) ∧ (∀ j, (p:ℤ)^s ∣ z j - y j) ∧
      ∀ j, |(y j : ℝ)| ≤ exp ((H^(1/1000:ℝ))^5) := by
  let inst : NeZero (s^2) := ⟨by positivity⟩
  let M := (p:ℤ)^s
  let R := (3*M)^(((s^2)^2+1)^3)
  have hp₀ : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨v,hv,hc,hb⟩ := valueRepair hp hs hz
  refine ⟨shift (reduce z M) v,?_,shiftCongr z v hc,?_⟩
  · rw [readShift (fun i => (hd i).1)]
    exact hv
  · intro j
    have hu := shiftBound z hm (fun i => (hd i).2) v (L := R^16)
      (by positivity) hb j
    refine le_trans ?_ (digitHeight hk hsk hx hH rfl hp hp')
    unfold R M at hu
    exact_mod_cast hu

/-- Transport Lemma 6.1 in its stated digit and height regime.
Any input label works, including the point obtained from the original triple. -/
theorem primitiveReplacements61 {s k : ℕ} {H : ℝ} {d : Slot (s^2) → ℕ}
    (hs : 10^5 ≤ s) (hk : s^300 ≤ k) (hd : ∀ i, 0 < d i ∧ d i ≤ k+1)
    (hH : 0 < H) (hx : (k:ℝ)^10000 ≤ H^(1/1000:ℝ))
    (p : primePool H) (z : Coord d → ℤ) (hz : Valid (read z)) :
    ∃ y : Coord d → ℤ, Valid (read y) ∧ (∀ j, (p.val:ℤ)^s ∣ z j - y j) ∧
      ∀ j, |(y j : ℝ)| ≤ exp ((H^(1/1000:ℝ))^5) := by
  have hs₁ : 1 ≤ s := by omega
  have h₄ := (Nat.pow_le_pow_right hs₁ (by decide : 4 ≤ (300:ℕ))).trans hk
  have h₀ : 1000000 ≤ k := by
    have h₂ := (Nat.pow_le_pow_right hs₁ (by decide : 2 ≤ (4:ℕ))).trans h₄
    exact le_trans (by norm_num : 1000000 ≤ (10^5:ℕ)^2) ((Nat.pow_le_pow_left hs 2).trans h₂)
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h₅ := (pow_le_pow_right₀ h₁ (by decide : 5 ≤ (10000:ℕ))).trans hx
  obtain ⟨_,hp,hp'⟩ := (primePool_iff _ _).mp p.property
  exact primitiveReplacement hs₁ hd (by exact_mod_cast h₀) (by exact_mod_cast h₄) hH h₅ hp' hp z hz

/-- All replacement labels are chosen once, independently of the prefix. -/
theorem replacements (t : Upstream.Ordered) (hh : limit ≤ t.H)
    (z : Coord (widths t) → ℤ) (hz : Valid (read z)) :
    ∃ ρ : primePool t.H → Coord (widths t) → ℤ, (∀ p, Valid (read (ρ p))) ∧
      (∀ p j, (p.val : ℤ)^len ∣ z j - ρ p j) ∧
      ∀ p j, |(ρ p j : ℝ)| ≤ exp ((t.H^(1/1000:ℝ))^5) := by
  have hs : 10^5 ≤ len := by have := len_ge; omega
  choose ρ hρ using fun p : primePool t.H =>
    primitiveReplacements61 hs digit_scale.1 (widths_ok t) t.H_pos (height_for_digits hh).1 p z hz
  exact ⟨ρ,fun p => (hρ p).1,fun p => (hρ p).2.1,fun p => (hρ p).2.2⟩

/-- Start at a genuine deficient triple. The distinguished point, cost and
all primitive replacements refer to exactly the same digit widths. -/
theorem primitiveFamily (t : Upstream.Ordered) (hh : limit ≤ t.H) (ht : t.R ≤ (1-1/42)*t.H) :
    totalCost t ≤ (41/42+0.000000001)*t.H ∧
    ∃ (z : Coord (widths t) → ℤ) (ρ : primePool t.H → Coord (widths t) → ℤ),
    Valid (read z) ∧ (∀ i, entry (read z) i = (t.val i : ℤ)) ∧
    (∀ j, |(z j : ℝ)| ≤ exp (unitCost t)+1) ∧
    (∀ p, Valid (read (ρ p))) ∧
    (∀ p j, (p.val:ℤ)^len ∣ z j - ρ p j) ∧
    ∀ p j, |(ρ p j:ℝ)| ≤ exp ((t.H^(1/1000:ℝ))^5) := by
  obtain ⟨z,hz,_,ha,hb⟩ := distinguished t
  obtain ⟨ρ,hv,hc,hu⟩ := replacements t hh z hz
  exact ⟨deficitCost t ht, z,ρ,hz,ha,hb,hv,hc,hu⟩

/-- The same family for a primitive triple in either order. The label is
indexed by the ordered entries so the smaller summand has index zero. -/
theorem primitiveTriple (t : WittABC.Triple) (hh : limit ≤ t.H) (ht : t.deficit (1/42)) :
    let u := Upstream.ordered t
    totalCost u ≤ (41/42+0.000000001)*t.H ∧
    ∃ (z : Coord (widths u) → ℤ) (ρ : primePool t.H → Coord (widths u) → ℤ),
    Valid (read z) ∧ (∀ i, entry (read z) i = (u.val i : ℤ)) ∧
    (∀ j, |(z j : ℝ)| ≤ exp (unitCost u)+1) ∧
    (∀ p, Valid (read (ρ p))) ∧
    (∀ p j, (p.val:ℤ)^len ∣ z j - ρ p j) ∧
    ∀ p j, |(ρ p j:ℝ)| ≤ exp ((t.H^(1/1000:ℝ))^5) := by
  have ht' : (Upstream.ordered t).R ≤ (1-1/42)*(Upstream.ordered t).H := by
    rw [Upstream.ordered_R, Upstream.ordered_H]
    exact ht
  have h := primitiveFamily (Upstream.ordered t) (by rw [Upstream.ordered_H]; exact hh) ht'
  rw [Upstream.ordered_H] at h
  exact h

#print axioms primitiveTriple
#print axioms primitiveReplacements61
#print axioms primitiveReplacement
#print axioms replacements
#print axioms primitiveFamily
end WittABC.H16