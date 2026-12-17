import WittABC.H16.FormsFiniteDistribution
import WittABC.H16.FormsQuintic
import WittABC.Project11.CreditH16

/-! Height §§5–6. Signed comparison on the finite mesh with the
square correction, the short positive interval and the exclusion. -/
noncomputable section
namespace WittABC.Project11.Signed
open WittABC.H16 Finset Real Module
open OAI.NumberTheory.ABC.Count
set_option maxHeartbeats 800000

def A (v : ℝ) := exp (-exp (-2.754-v))
def C (v : ℝ) := A (-v)
def correction (y : ℝ) := 1.002 * max (y-0.499*y^2) 0
def upper (s : ℕ) (v : ℝ) := A v * (1 + correction (exp (-2.754-v))/s)

def loss (j : Fin 3) (v : ℝ) : ℝ :=
  let χ := exp (-2.754 + rowT 0 j)
  let q := exp (-rowD 0 j - v)
  let b := χ*q^2
  (∑ n ∈ Icc 1 5, (-1:ℝ)^(n+1)*χ^n*q^(2*n) /
    ((Nat.factorial n:ℝ)*(1-q^n))) + quintic (exp (-rowEta 0 j)*b) - quintic b

def H (v : ℝ) := C v - 2*loss 1 (-v)
def gain (R v : ℝ) : ℝ :=
  if v ≤ 4.754 then
    squareCredit R (exp (-2*(1.1751+v)) * (1-(11495/221)*exp (-4*(1.1751+v))))
  else 0

def floorAt (R : ℝ) (s : ℕ) (v : ℝ) : ℝ :=
  if v < -1.0358 then 0
  else if v ≤ 0.968 then (A v - loss 0 v) * H v
  else if v ≤ 1.09179 then
    (A v - gain R v) * H v - 0.027/s - (if v < 0.969 then 0.004*0.003 else 0)
  else -(upper s v * upper s (-v)) + gain R v * C v

structure Shape (R : ℝ) (s : ℕ) (v : ℝ) : Prop where
  positive : -1.0358 ≤ v → v ≤ 0.968 → 0 ≤ H v
  middle : 0.968 < v → v ≤ 1.09179 →
    -1 ≤ H v ∧ upper s v ≤ A v + 0.027/s ∧
      (0 < H v → v < 0.969 ∧ H v ≤ 0.003 ∧ loss 0 v ≤ 0.004)
  retained : 0.968 < v → 0 ≤ gain R v

theorem middle_bound {R v U : ℝ} {s : ℕ} (sh : Shape R s v)
    (hl : 0.968 < v) (hr : v ≤ 1.09179)
    (hlo : A v - loss 0 v ≤ U) (hhi : U ≤ upper s v - gain R v) :
    (A v - gain R v)*H v - 0.027/s - (if v < 0.969 then 0.004*0.003 else 0) ≤ U*H v := by
  obtain ⟨hH, hu, hp⟩ := sh.middle hl hr
  have hn : (0:ℝ) ≤ 0.027/s := by positivity
  by_cases h : 0 < H v
  · obtain ⟨hshort,hsmall,hloss⟩ := hp h
    rw [ite_eq_left hshort]
    linarith only [hn, mul_le_mul_of_nonneg_right
      (show A v - gain R v - U ≤ 0.004 by linarith only [hlo,hloss,sh.retained hl]) h.le,
      hsmall]
  · have hm := mul_le_mul_of_nonpos_right (hhi.trans (sub_le_sub hu le_rfl)) (le_of_not_gt h)
    have hh := mul_le_mul_of_nonneg_left hH hn
    split <;> linarith only [hm,hh]

variable {p s N k : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]

def block (p s N : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K]
    (t : Option (Fin 3)) (k : ℕ) : ℝ :=
  rawBlock p s N K t k / partition p s (bed s N)

theorem block_nonneg (p s N : ℕ) [Fact p.Prime] [NeZero s] (K : Type) [Field K]
    (t : Option (Fin 3)) (k : ℕ) (hb : 0 < bed s N) : 0 ≤ block p s N K t k := by
  apply div_nonneg _ (partition_pos hb).le
  unfold rawBlock bracket
  apply sum_nonneg
  intro l _
  apply mul_nonneg (pow_nonneg (exp_pos _).le _)
  apply sub_nonneg.mpr
  unfold levelBlock cumulative
  exact Nat.cast_le.mpr (Submodule.finrank_mono
    (inf_le_inf_left _ (filtration_mono p s k K (Nat.le_succ l))))

theorem below {j : Fin 3} (hk : (k:ℝ) < dir s N 0 j) :
    block p s N K (some j) k = 0 := by
  have he : powerBlock p s N k K j = ⊥ := by
    unfold powerBlock
    exact ite_eq_left hk
  change bracket _ _ (cumulative (filtration p s k K) (powerBlock p s N k K j)) /
    partition p s (bed s N) = 0
  have hzero : cumulative (filtration p s k K) (powerBlock p s N k K j) = fun _ => 0 := by
    funext l
    unfold cumulative
    rw [he, bot_inf_eq]
    simp
  rw [hzero]
  simp [bracket]

def cost (p s N k : ℕ) [NeZero s] (j : Fin 3) : ℝ :=
  ∑ n : ↥(Ico 2 (s^2)), (1 - distribution p s k (bed s N)
    (((n.val*k:ℕ):ℝ) - test s N 0 j n.val))

theorem cost_le [CharP K p] {j : Fin 3} (hs : 10^5 ≤ s)
    (hk : dir s N 0 j ≤ k) (hk' : k ≤ N) (hb : 0 < bed s N) :
    block p s N K none k - block p s N K (some j) k ≤ cost p s N k j := by
  unfold block
  rw [← sub_div]
  exact normalized_cost hs hk hk' hb p K

/-- Bounds on one variable at a time. A lower bound for f is used only
in the active interval. The square rank is needed only on the right. -/
structure Marginal (p s N : ℕ) [NeZero s] [Fact p.Prime] (K : Type) [Field K]
    (R : ℝ) : Prop where
  shape : ∀ k ≤ N, Shape R s (centre s N k)
  cap : ∀ k ≤ N, block p s N K none k ≤ upper s (centre s N k)
  base : ∀ k ≤ N, dir s N 0 1 ≤ k → A (centre s N k) ≤ block p s N K none k
  rows : ∀ k ≤ N, ∀ j, dir s N 0 j ≤ k → cost p s N k j ≤ loss j (centre s N k)
  square : ∀ k ≤ N, 0.968 < centre s N k →
    gain R (centre s N k) ≤ block p s N K none k - block p s N K (some 0) k

theorem pointwise [CharP K p] {R : ℝ} (hs : 10^5 ≤ s) (hb : 0 < bed s N)
    (m : Marginal p s N K R) (hk : k ≤ N) :
    floorAt R s (centre s N k) ≤ block p s N K (some 0) k *
      (2*block p s N K (some 1) (N-k) - block p s N K none (N-k)) := by
  let v := centre s N k
  have hc : centre s N (N-k) = -v := by
    unfold v centre
    rw [Nat.cast_sub hk]
    ring
  have h0 : v < -1.0358 ↔ (k:ℝ) < dir s N 0 0 := by
    unfold v centre
    rw [div_lt_iff₀ hb]
    norm_num [dir]
    constructor <;> intro h <;> linarith
  have h1 : v ≤ 1.09179 ↔ dir s N 0 1 ≤ (↑(N-k:ℕ):ℝ) := by
    unfold v centre
    rw [div_le_iff₀ hb, Nat.cast_sub hk]
    norm_num [dir]
    constructor <;> intro h <;> linarith
  have hU := block_nonneg p s N K (some 0) k hb
  have hV := block_nonneg p s N K (some 1) (N-k) hb
  have hsh : Shape R s v := m.shape k hk
  unfold floorAt
  by_cases hl : v < -1.0358
  · rw [ite_eq_left hl, below (h0.mp hl), zero_mul]
  rw [ite_eq_right hl]
  have hd := le_of_not_gt (mt h0.mpr hl)
  have hd' : dir s N 0 1 ≤ k := by
    apply le_trans _ hd
    norm_num [dir]
    linarith
  have hlo : A v - loss 0 v ≤ block p s N K (some 0) k := by
    have h := (cost_le (p := p) (K := K) hs hd hk hb).trans (m.rows k hk 0 hd)
    unfold v
    linarith only [h, m.base k hk hd']
  have hhi (h : 0.968 < v) : block p s N K (some 0) k ≤ upper s v - gain R v := by
    unfold v
    linarith only [m.square k hk h, m.cap k hk]
  have hkle := Nat.sub_le N k
  by_cases hr : v ≤ 1.09179
  · have ht := h1.mp hr
    have ho := (cost_le (p := p) (K := K) hs ht hkle hb).trans (m.rows _ hkle 1 ht)
    have ha := m.base _ hkle ht
    rw [hc] at ho ha
    have hH : H v ≤ 2*block p s N K (some 1) (N-k) - block p s N K none (N-k) := by
      unfold H C
      linarith only [ho,ha]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hH hU)
    by_cases h : v ≤ 0.968
    · rw [ite_eq_left h]
      exact mul_le_mul_of_nonneg_right hlo (hsh.positive (le_of_not_gt hl) h)
    · rw [ite_eq_right h, ite_eq_left hr]
      exact middle_bound hsh (lt_of_not_ge h) hr hlo (hhi (lt_of_not_ge h))
  · have h : 0.968 < v := by linarith
    rw [ite_eq_right (not_le.mpr h), ite_eq_right hr]
    have hu := m.cap _ hkle
    rw [hc] at hu
    have hm := mul_le_mul (hhi h) hu (block_nonneg p s N K none _ hb) (hU.trans (hhi h))
    have hC : C v ≤ upper s (-v) := by
      unfold C upper
      exact le_mul_of_one_le_right (exp_pos _).le (le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (by positivity)))
    change -(upper s v * upper s (-v)) + gain R v * C v ≤ _
    linarith only [hm, mul_le_mul_of_nonneg_left hC (hsh.retained h), mul_nonneg hU hV]

theorem sum_bound [CharP K p] {R : ℝ} (hs : 10^5 ≤ s) (hb : 0 < bed s N)
    (m : Marginal p s N K R) :
    (∑ k ∈ range (N+1), floorAt R s (centre s N k)) / bed s N ≤
      H16.lattice p s N K / normalizer p s N := by
  have h := sum_le_sum (s := range (N+1))
    (fun k hk => pointwise hs hb m (Nat.le_of_lt_succ (mem_range.mp hk)))
  apply le_trans (div_le_div_of_nonneg_right h hb.le)
  unfold H16.lattice normalizer block
  rw [mul_comm (bed s N), ← div_div]
  apply le_of_eq
  congr 1
  conv_rhs => rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro k _
  ring

#print axioms pointwise
#print axioms sum_bound
end WittABC.Project11.Signed
