import WittABC.Campana.RowsExtra
import WittABC.Campana.SlotWeights334

/-! Campana §§3.2–3.3. Round all three orders, correcting the parity on
the second summand. Its exact degree is used to bound the support. -/
noncomputable section
namespace WittABC.Campana.Extra
open OneRow (Wt base slotOne wt_group)
open Finset

variable {r : Row} {m : Fin 3 → ℕ} {p : ℕ}

def Orders (r : Row) (m : Fin 3 → ℕ) (p d₀ d₁ d₂ D : ℕ) : Prop :=
  d₀ ≤ p ∧ d₁ ≤ p ∧ d₂ ≤ p ∧ 2*p < D ∧
  2*D+1 = 2*p + d₀ + d₁ + d₂ ∧
  G r m 0 * p ≤ r.t*d₀ ∧ G r m 1 * p ≤ r.t*d₁ ∧ G r m 2 * p ≤ r.t*d₂ ∧
  (r.t : ℝ) * (D+1 : ℕ) ≤ r.W*p

set_option maxHeartbeats 2500000 in
theorem orders (hm : Signature r m) (hp : r.k < p) :
    ∃ d₀ d₁ d₂ D, Orders r m p d₀ d₁ d₂ D := by
  let d (i : Fin 3) := ((m i - 1)*p + (m i - 1)) / m i
  let s := d 0 + d 1 + d 2
  let D := p + s/2
  have hw : (r.t:ℝ) * (D+1 : ℕ) ≤ r.W*p := by
    cases r
    case s245 | refined245 =>
      have h : 40000 * (D+1) ≤ 81041*p := by
        rcases hm with rfl|rfl|rfl <;> norm_num [D,s,d,Row.k] at hp ⊢ <;> omega
      have h' : (40000:ℝ) * (D+1 : ℕ) ≤ 81041*p := by exact_mod_cast h
      norm_num [Row.t,Row.W] at h' ⊢
      linarith
    case s237 | refined237 =>
      have h : 84000 * (D+1) ≤ 169023*p := by
        rcases hm with rfl|rfl|rfl <;> norm_num [D,s,d,Row.k] at hp ⊢ <;> omega
      have h' : (84000:ℝ) * (D+1 : ℕ) ≤ 169023*p := by exact_mod_cast h
      norm_num [Row.t,Row.W] at h' ⊢
      linarith
    case refined334 =>
      have h : 24000 * (D+1) ≤ 49060*p := by
        rcases hm with rfl|rfl|rfl <;> norm_num [D,s,d,Row.k] at hp ⊢ <;> omega
      have h' : (24000:ℝ) * (D+1 : ℕ) ≤ 49060*p := by exact_mod_cast h
      norm_num [Row.t,Row.W] at h' ⊢
      linarith
  refine ⟨d 0,d 1 + (s+1)%2,d 2,D,?_⟩
  unfold Orders
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,hw⟩
  all_goals cases r <;> rcases hm with rfl|rfl|rfl <;>
    norm_num [G,Row.t,Row.k,D,s,d] at hp ⊢ <;> omega

def second (m : Fin 3 → ℕ) : ℕ := ∑ j ∈ range (m 1), (m 1+j)

def Row.allowance (r : Row) : ℝ := (r.k:ℝ) / r.t

theorem Row.total (r : Row) : (r.t:ℝ)*r.allowance = r.k :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr r.t_pos.ne')

theorem second_le (hm : Signature r m) : second m ≤ r.deg := by
  cases r <;> rcases hm with rfl|rfl|rfl <;> decide

theorem discount (hm : Signature r m) :
    r.W*r.deg - (G r m 1:ℝ) * ((r.deg:ℝ) - second m) ≤ r.k := by
  cases r <;> rcases hm with rfl|rfl|rfl <;>
    norm_num [G,Row.W,Row.deg,Row.t,Row.k,second,sum_range_succ]

theorem unit_group (hm : Signature r m) (p : ℕ) [Fact p.Prime] (i : Fin 3) :
    Wt p 1 ((r.deg:ℝ)/p) (base m p i) ∧ Wt p 1 r.deg (slotOne m p i) := by
  apply wt_group
  simp only [Pi.one_apply, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((m i + j : ℕ):ℝ))]
  have h : (∑ j ∈ range (m i), (m i+j)) ≤ r.deg := by
    cases r <;> rcases hm with rfl|rfl|rfl <;> fin_cases i <;> decide
  exact_mod_cast h

theorem second_group (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime] :
    Wt p 1 ((second m:ℝ)/p) (base m p 1) ∧ Wt p 1 (second m) (slotOne m p 1) := by
  apply wt_group
  simp only [Pi.one_apply, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun j => ((m 1 + j : ℕ):ℝ))]
  unfold second
  push_cast
  exact le_rfl

#print axioms orders
#print axioms Row.total
#print axioms second_le
#print axioms discount
#print axioms unit_group
#print axioms second_group
end WittABC.Campana.Extra
