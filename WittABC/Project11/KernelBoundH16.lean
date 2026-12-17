import WittABC.Project11.KernelPolyH16

/-! A rigorous lower bound on the convolution in Height before exclusion.
Rates are listed in units of 1/3. The tail factors retain all slots. -/
noncomputable section
namespace WittABC.Project11.Moment
open Finset Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open MeasureTheory
open scoped ENNReal

def factor (L : List ℕ) (i : ℕ) :=
  (L.map fun r : ℕ => (r:ℝ)/(r-i:ℝ)).prod
def term (L : List ℕ) (i : ℕ) (x : ℝ) := factor L i * atom i x
def signed (L : List ℕ) (x : ℝ) := 128/21*term L 3 x - 15*term L 4 x +
  20*term L 6 x - 18*term L 8 x + 60/7*term L 10 x - 5/3*term L 12 x

def integrate (L : List ℕ) : ℝ → ℝ≥0∞ :=
  L.foldr conv (conv 12 (conv 10 (conv 8 kernel)))

theorem term_step (L : List ℕ) {r i : ℕ} (hi : i < r) (x : ℝ) :
    Average r x (Set.Ioi 0) (term L i) (term (r::L) i x) := by
  have he := (Average.full hi x).scale (factor L i)
  unfold term
  convert he using 1
  simp only [factor, List.map_cons, List.prod_cons]
  ring

theorem signed_step (L : List ℕ) {r : ℕ} (hr : 12 < r) (x : ℝ) :
    Average r x (Set.Ioi 0) (signed L) (signed (r::L) x) := by
  have hm (i : ℕ) (h : i ≤ 12) := term_step L (h.trans_lt hr) x
  exact ((((((hm 3 (by decide)).scale (128/21)).sub ((hm 4 (by decide)).scale 15)).add
    ((hm 6 (by decide)).scale 20)).sub ((hm 8 (by decide)).scale 18)).add
    ((hm 10 (by decide)).scale (60/7))).sub ((hm 12 (by decide)).scale (5/3))

theorem integrate_lower (L : List ℕ) (hr : ∀ r ∈ L, 12 < r) (x : ℝ) :
    ENNReal.ofReal (signed L x) ≤ integrate L x := by
  induction L generalizing x with
  | nil =>
    have eq : signed [] x = P x := by simp [signed,P,term,factor]
    rw [eq]
    exact third x
  | cons r l ih =>
    have he : integrate (r::l) x = conv r (integrate l) x := rfl
    rw [he]
    exact (signed_step l (hr _ List.mem_cons_self) x).lower measurableSet_Ioi
      (fun _ h => h) (fun t _ => ih (fun i hi => hr i (List.mem_cons_of_mem _ hi)) (x-t))

def rates (s : ℕ) := frontRates ++ (List.range' 47 (s-47)).map (3*·)

theorem rates_succ {s : ℕ} (hs : 47 ≤ s) : rates (s+1) = rates s ++ [3*s] := by
  unfold rates
  rw [show s+1-47 = s-47+1 by omega, List.range'_concat, one_mul,
      Nat.add_sub_of_le hs, List.map_append, List.append_assoc]
  rfl

theorem admissible {s : ℕ} (hs : 47 ≤ s) : ∀ r ∈ rates s, 12 < r := by
  induction s, hs using Nat.le_induction with
  | base =>
    simp [rates,frontRates]

  | succ s h ih =>
    rw [rates_succ h]
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact ih _ h1
    · rw [List.mem_singleton.mp h2]
      omega

theorem factor_rates {s : ℕ} (hs : 47 ≤ s) (i : ℕ) :
    factor (rates s) i = front i * tail i s := by
  induction s, hs using Nat.le_induction with
  | base => simp [factor,rates,front,tail,frontRates]
  | succ s h ih =>
    rw [rates_succ h, tail_step h, ← mul_assoc, ← ih]
    simp only [factor,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,Nat.cast_mul,Nat.cast_ofNat]
    congr 1
    rw [show 3*(s:ℝ)-i = 3*((s:ℝ)-i/3) by ring]
    exact mul_div_mul_left _ _ (by norm_num)

theorem evaluate {s : ℕ} (hs : 47 ≤ s) :
    signed (rates s) (shift + log s) = estimate s := by
  simp only [signed, term, factor_rates hs, atom, estimate, value, normalized]

/-- The truncated kernel and finite tail in the reflected event.
No gamma-density comparison or numerical quadrature is needed. -/
theorem kernel_lower {s : ℕ} (hs : 10^10 ≤ s) :
    ENNReal.ofReal 0.051673 ≤ integrate (rates s) (shift + log s) := by
  have hs' : 47 ≤ s := by omega
  apply le_trans _ (integrate_lower _ (admissible hs') _)
  rw [evaluate hs']
  exact ENNReal.ofReal_le_ofReal (estimate_lower hs)

#print axioms kernel_lower
end WittABC.Project11.Moment
