import WittABC.H16.Bridge
import WittABC.H16.Dimensions
import WittABC.H16.Primitive

/-! Arithmetic input to §§9 and 13. No forms, probes, places or
replacement labels are supplied by the caller. -/
noncomputable section
namespace WittABC.H16
open Real OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.ABC.Rational.Probes
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open scoped Classical OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxHeartbeats 2000000

open StackPrice NumberField OAI.NumberTheory.Transcendence.Arith
open WittABC.Transport (primePool)
local notation "up" => algebraMap (𝓞 ℚ) ℚ

variable (t : Upstream.Ordered)
def heightRoot := t.H^(1/1000:ℝ)

theorem root_size (hh : limit ≤ t.H) : (digits:ℝ) ≤ heightRoot t ∧ 2 ≤ heightRoot t := by
  have hd := (costs_small t).1
  have he : (digits:ℝ) ≤ heightRoot t :=
    (le_self_pow₀ (by linarith : 1 ≤ (digits:ℝ)) (by decide : (10000:ℕ) ≠ 0)).trans
      (height_for_digits hh).1
  exact ⟨he,by linarith⟩

theorem replacement_upper (hh : limit ≤ t.H) {T : ℕ} (hT : digits^2 ≤ T)
    {z : Coord (widths t) → ℤ} (hz : ∀ j, |(z j:ℝ)| ≤ exp (heightRoot t ^ 5))
    (i : Fin 3) (r : Rows t T) (c : Cols t T) :
    |(probe t T z i r c:ℝ)| ≤ exp (3*T*heightRoot t^995) := by
  obtain ⟨hk,h2⟩ := root_size t hh
  have hx : 1 ≤ heightRoot t := by linarith
  have h5 : 3 ≤ heightRoot t ^ 5 :=
    (by norm_num : (3:ℝ) ≤ 2^5).trans (pow_le_pow_left₀ (by norm_num) h2 _)
  have h6 : 4*heightRoot t ^ 6 ≤ heightRoot t ^ 995 := by
    calc
      _ ≤ heightRoot t ^ 2 * heightRoot t ^ 6 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = heightRoot t ^ 8 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx (by decide)
  apply (entryBound t T (order_pos hT) (v := heightRoot t ^ 5) (by linarith)
    (fun j => by linarith [hz j]) i r c).trans
  apply exp_le_exp.mpr
  have h : (heightRoot t ^ 5+3)*(allowance t i+2) ≤ 3*heightRoot t^995 := by
    have ha := allowance_max t i
    calc
      _ ≤ (2*heightRoot t ^ 5)*(2*heightRoot t) :=
        (mul_le_mul_of_nonneg_left (show allowance t i + 2 ≤ 2*heightRoot t by linarith)
          (show 0 ≤ heightRoot t ^ 5 + 3 by linarith)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      _ = 4*heightRoot t ^ 6 := by ring
      _ ≤ _ := by linarith only [h6,show 0 ≤ heightRoot t^995 by positivity]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg T : (0:ℝ) ≤ T)]

abbrev Labels := Scenario t.H → Coord (widths t) → ℤ
abbrev tested (y : Labels t) := fun l => integralProbe t (order t.H) (y l)

/-- A data record for the arithmetic probes alone, without any transport,
focus, price or assertion about a height cutoff. -/
structure ProbeWitness (y : Labels t) (f : Place ℚ → ℝ) : Prop where
  valid : ∀ l, Valid (read (y l))
  entries : ∀ i, entry (read (y none)) i = (t.val i : ℤ)
  small : ∀ j, |(y none j:ℝ)| ≤ exp (unitCost t)+1
  lifted : ∀ p j, |(y (some p) j:ℝ)| ≤ exp (heightRoot t ^ 5)
  liftCongr : ∀ (p : primePool t.H) j, (p.val:ℤ)^len ∣ y none j - y (some p) j
  rowSupport : separate (tested t y)
  aspect : log ((Nat.card (Rows t (order t.H)):ℝ) / Nat.card (Cols t (order t.H))) ≤ count
  axes : Fintype.card (Coord (widths t)) ≤ 4*digits
  congr : ∀ (p : primePool t.H) i r c,
    (p.val:𝓞 ℚ) ∣ tested t y none i r c - tested t y (some p) i r c
  light : Gauge.Light f
  mean : Gauge.mean f = -(1/(len:ℝ))*(order t.H*t.H)
  saving : ∀ v : Place ℚ, ∃ i, ∀ r c, v.abv (up (tested t y none i r c)) ≤ exp (f v)
  target : ∀ (v : Place ℚ) i r c,
    v.abv (up (tested t y none i r c)) ≤ exp (Gauge.arch v (3*(order t.H*t.H)))
  other : ∀ p (v : Place ℚ) i r c,
    v.abv (up (tested t y (some p) i r c)) ≤
      exp (Gauge.arch v (3*order t.H*heightRoot t^995))

theorem ordered_probes (hh : limit ≤ t.H) (ht : t.R ≤ (1-1/42)*t.H) :
    ∃ y f, ProbeWitness t y f := by
  obtain ⟨z,hz,he,ha,hb⟩ := distinguished t
  obtain ⟨ρ,hρ,hc,hu⟩ := replacements t hh z hz
  let y : Labels t := fun l => Option.elim l z ρ
  have hT := (height_for_digits hh).2.2
  obtain ⟨f,hf,hv⟩ := (probe_saves t hh ht hT he hb).place (K:=ℚ)
  refine ⟨y,f,⟨?_,ha,hb,hu,hc,separated t _ y,aspect t _ ht hT,coordinate_count t ht,
    fun p => probe_congruence t _ (hc p),hf.light,?_,?_,?_,?_⟩⟩
  · rintro (_|p)
    · exact hz
    · exact hρ p
  · rw [hf.eq,neg_mul]
  · intro v
    obtain ⟨i,hi⟩ := hv v
    exact ⟨i,fun r c => by simpa only [tested,y,Option.elim,integralProbe,
      Matrix.map_apply,map_intCast] using hi r c⟩
  · intro v i r c
    simp only [tested,y,Option.elim,integralProbe,Matrix.map_apply,map_intCast]
    exact place_upper (probe_upper t hh hT hb i r c) v
  · intro p v i r c
    simp only [tested,y,Option.elim,integralProbe,Matrix.map_apply,map_intCast]
    exact place_upper (replacement_upper t hh hT (hu p) i r c) v

/-- This is a construction from the integer deficit, prior to any
selection of a cold price, residue prime or decoder. -/
theorem probes_from_triple (u : WittABC.Triple)
    (h : u.rad ^ 42 ≤ u.c ^ 41) (hh : limit ≤ u.H) :
    ∃ y f, ProbeWitness (Upstream.ordered u) y f := by
  apply ordered_probes
  · rwa [Upstream.ordered_H]
  · rw [Upstream.ordered_R,Upstream.ordered_H]
    exact u.integer42.mpr h

#print axioms probes_from_triple

end WittABC.H16
