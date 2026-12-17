import WittABC.H16.Saving
import WittABC.ABC.ArrayPrefixes

/-! Transport §§6, 9 and 13. Compare replacements in the ring of
integers of ℚ. The transport itself may depend on the scenario. -/
noncomputable section
namespace WittABC.H16
open Real OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.ABC.Rational.Probes
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Classical OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxHeartbeats 2000000

open NumberField StackPrice OAI.NumberTheory.Transcendence.Arith

variable {ι : Type} {p : ℕ}

theorem evaluation_congr (P : MvPolynomial ι ℤ) {z y : ι → ℤ}
    (hc : ∀ j, (p:ℤ) ∣ z j-y j) :
    (p:ℤ) ∣ eval z P - eval y P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add a b ha hb =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add ha hb
  | mul_X a i ha =>
    rw [map_mul,map_mul,eval_X,eval_X]
    rw [show eval z a*z i-eval y a*y i =
      (eval z a-eval y a)*z i + eval y a*(z i-y i) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right (hc i) _)

variable (t : Upstream.Ordered) (T : ℕ)

def integralProbe (z : Coord (widths t) → ℤ) (i : Fin 3) :
    Matrix (Rows t T) (Cols t T) (𝓞 ℚ) := (probe t T z i).map Int.cast

theorem separated {X : Type} (y : X → Coord (widths t) → ℤ) :
    separate (fun l => integralProbe t T (y l)) := by
  intro l j hj r
  by_cases h : r.1 = 0
  · right
    have h' : r.1 ≠ j := by rw [h]; exact Ne.symm hj
    intro c
    simp [integralProbe,probe,h']
  · left
    intro c
    simp [integralProbe,probe,h]

theorem probe_congruence {z y : Coord (widths t) → ℤ}
    (hc : ∀ j, (p:ℤ)^len ∣ z j-y j) (i : Fin 3) (r : Rows t T) (c : Cols t T) :
    (p:𝓞 ℚ) ∣ integralProbe t T z i r c - integralProbe t T y i r c := by
  have he : ∀ j, (p:ℤ) ∣ z j-y j := fun j =>
    dvd_trans (dvd_pow_self _ (by have := len_ge; omega : len ≠ 0)) (hc j)
  have hd : (p:ℤ) ∣ probe t T z i r c - probe t T y i r c := by
    simp only [probe,Matrix.of_apply]
    split
    · rw [coeff_translate,coeff_translate]
      exact evaluation_congr _ he
    · simp
  simpa only [integralProbe,Matrix.map_apply,map_sub,map_natCast,Int.coe_castRingHom] using
    map_dvd (Int.castRingHom (𝓞 ℚ)) hd

theorem fixed_extension {n N : ℕ} {α D δ : Type}
    (m : D → α) (o : D → δ) (A : Fin N → Fin n → Matrix D D ℤ)
    (z : Coord (widths t) → ℤ) (ρ : Transport.primePool t.H → Coord (widths t) → ℤ)
    (hc : ∀ l j, (l.val:ℤ)^len ∣ z j-ρ l j)
    (a : List (Transport.primePool t.H)) (l : Transport.primePool t.H) :
    ∀ x, (l.val:𝓞 ℚ) ∣
      integral m o A (differences (integralProbe t T) (fillLabels N z ρ a) (a.length+1)) x -
      integral m o A (differences (integralProbe t T) (fillLabels N z ρ (a++[l])) (a++[l]).length) x :=
  extension_congr m o A (integralProbe t T) z ρ a l _ (probe_congruence t T (hc l))

section Scenarios
abbrev Scenario (H : ℝ) := Option (Transport.primePool H)

variable {n N : ℕ} {α D δ : Type}

def listA (A : Scenario t.H → Fin N → Fin n → Matrix D D ℤ)
    (a : List (Transport.primePool t.H)) (i : Fin N) :=
  A (fillLabels N none some a i) i

theorem matrix_extension
    (A : Scenario t.H → Fin N → Fin n → Matrix D D ℤ)
    (hA : ∀ (l : Transport.primePool t.H) i j y x, (l.val:ℤ) ∣ A none i j y x - A (some l) i j y x)
    (a : List (Transport.primePool t.H)) (l : Transport.primePool t.H)
    (i : Fin N) (j : Fin n) (y x : D) :
    (l.val:ℤ) ∣ listA t A a i j y x - listA t A (a++[l]) i j y x := by
  by_cases h : i.val < a.length
  · have h' : i.val < (a++[l]).length := by simp; omega
    simp only [listA,fillLabels,dite_eq_left h,dite_eq_left h',List.getElem_append_left h,
      sub_self,dvd_zero]
  by_cases he : i.val = a.length
  · have hx : fillLabels N (none : Scenario t.H) some (a++[l]) i = some l := by
      simp [fillLabels,he]
    have hz : fillLabels N (none : Scenario t.H) some a i = none := by simp [fillLabels,h]
    rw [listA,listA,hx,hz]
    exact hA l i j y x
  · have h' : ¬ i.val < (a++[l]).length := by simp; omega
    simp only [listA,fillLabels,dite_eq_right h,dite_eq_right h',sub_self,dvd_zero]

theorem scenario_extension (m : D → α) (o : D → δ)
    (A : Scenario t.H → Fin N → Fin n → Matrix D D ℤ)
    (hA : ∀ (l : Transport.primePool t.H) i j y x, (l.val:ℤ) ∣ A none i j y x - A (some l) i j y x)
    (y : Scenario t.H → Coord (widths t) → ℤ)
    (hc : ∀ (l : Transport.primePool t.H) j, (l.val:ℤ)^len ∣ y none j-y (some l) j)
    (a : List (Transport.primePool t.H)) (l : Transport.primePool t.H) :
    let S := fun j => integralProbe t T (y j)
    let Q := differences S (fillLabels N none some a) (a.length+1)
    let Q' := differences S (fillLabels N none some (a++[l])) (a++[l]).length
    ∀ x, (l.val:𝓞 ℚ) ∣ integral m o (listA t A a) Q x -
      integral m o (listA t A (a++[l])) Q' x := by
  intro S Q Q' x
  have hf := extension_congr m o (listA t A a) S none some a l (l.val:𝓞 ℚ)
    (probe_congruence t T (hc l)) x
  rw [← sub_add_sub_cancel _ (integral m o (listA t A a) Q' x)]
  refine dvd_add hf ?_
  rcases x with ⟨⟨b,v,⟨i,j,u,c⟩,e⟩,r⟩
  simp only [integral,array]
  split
  · rw [← sub_mul]
    apply dvd_mul_of_dvd_left
    let d := (l.val:𝓞 ℚ)
    change d ∣ _
    rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem,
      map_sub,sub_eq_zero,map_prod,map_prod]
    apply Finset.prod_congr rfl
    intro b _
    rw [← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    simpa only [map_natCast,map_sub,Matrix.map_apply,Int.coe_castRingHom,d] using
      map_dvd (Int.castRingHom (𝓞 ℚ)) (matrix_extension t A hA a l i b (u b) (v b))
  · simp

end Scenarios

end WittABC.H16
