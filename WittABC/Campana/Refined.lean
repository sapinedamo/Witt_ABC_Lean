import WittABC.Campana.BoundsExtra
import WittABC.Campana.RefinedCost
import WittABC.Project11.Counted

/-!
Refinement of Theorem 3.1 of S. Pineda Montoya's one-row Campana manuscript.
The admissible budgets are 920, 2447 and 9102. In the first row W is reduced
to 49.060 to preserve the margin. The three-column system in each placement
uses exactly 13 new variables in the pairwise coprimality reduction.
The combined proof instantiates Counted from Project 11.
-/

noncomputable section
namespace WittABC.Campana.Refined
open Project11 Extra Real
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000000

private theorem logBound (source : Counted) {r : Row} {J : ℕ}
    (cost : Fits (countedBudget (r.dim + 13) 1 2 r.k + 2) J)
    {m x : Fin 3 → ℕ} (hm : Signature r m) (hf : ∀ i, Full (m i) (x i))
    (hs : x 0 + x 1 = x 2) (hab : Nat.Coprime (x 0) (x 1)) :
    log (x 2) < 2^J := by
  by_contra! bad
  have hscale : (1:ℝ) ≤ r.scale := by exact_mod_cast r.scale_pos
  have hcost : countedBudget (r.dim + 13) 1 2 r.k ≤ 2^J :=
    Nat.le_trans (Nat.le_add_right _ 2) cost
  have hJ : (countedBudget (r.dim + 1 + 4*1*Fintype.card (Fin 3)) 1 2 r.k : ℝ) ≤
      r.scale * log (x 2) := by
    rw [Fintype.card_fin, Nat.add_assoc]
    have h : (countedBudget (r.dim + 13) 1 2 r.k : ℝ) ≤ 2^J := by exact_mod_cast hcost
    exact (h.trans bad).trans (le_mul_of_one_le_left (log_natCast_nonneg _) hscale)
  exact no_vanishing_prime hm hf hs ((input r m x).primeCounted source hm.card
    (by cases r <;> simp [Row.dim]) (by cases r <;> simp [Row.dim])
    (by cases r <;> decide) (by cases r <;> decide) (by decide)
    (by cases r <;> decide) (by cases r <;> decide) hJ (oneRow hm hf hs hab))

private theorem bound (source : Counted) {r : Row} {J u v w t d k : ℕ}
    (cost : Fits (countedBudget d 1 2 k + 2) J) (hd : r.dim + 13 = d) (hk : r.k = k)
    (hw : Signature r ![v,u,w]) (hv : Signature r ![w,u,v]) (hu : Signature r ![w,v,u])
    (cert : (J+1)^1000 < 2^t) {a b c : ℕ}
    (hs : PrimitiveSum a b c) (ha : Full u a) (hb : Full v b) (hc : Full w c) :
    ((max (max a b) c : ℕ) : ℝ) < tower 3 ((t:ℝ)/1000) := by
  have pos : 0 < max (max a b) c := lt_of_lt_of_le hc.1 (le_max_right _ _)
  subst d k
  exact fromIntegerCheck (by exact_mod_cast pos)
    (placements_of_log_bound (logBound source cost) hw hv hu a b c hs ha hb hc) cert

theorem campana334Refined (source : Counted) {a b c : ℕ}
    (hs : PrimitiveSum a b c) (ha : Full 3 a) (hb : Full 3 b) (hc : Full 4 c) :
    ((max (max a b) c : ℕ) : ℝ) < tower 3 52.060 := by
  have h := bound source (r := .refined334) (u := 3) (v := 3) (w := 4)
    (t := 52060) cost334 rfl rfl (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl))
    (by decide +kernel) hs ha hb hc
  norm_num at h ⊢
  exact h

theorem campana245Refined (source : Counted) {a b c : ℕ}
    (hs : PrimitiveSum a b c) (ha : Full 2 a) (hb : Full 4 b) (hc : Full 5 c) :
    ((max (max a b) c : ℕ) : ℝ) < tower 3 52.280 := by
  have h := bound source (r := .refined245) (u := 2) (v := 4) (w := 5)
    (t := 52280) cost245 rfl rfl (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl))
    (by decide +kernel) hs ha hb hc
  norm_num at h ⊢
  exact h

theorem campana237Refined (source : Counted) {a b c : ℕ}
    (hs : PrimitiveSum a b c) (ha : Full 2 a) (hb : Full 3 b) (hc : Full 7 c) :
    ((max (max a b) c : ℕ) : ℝ) < tower 3 52.528 := by
  have h := bound source (r := .refined237) (u := 2) (v := 3) (w := 7)
    (t := 52528) cost237 rfl rfl (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl))
    (by decide +kernel) hs ha hb hc
  norm_num at h ⊢
  exact h

theorem hyperbolicRefined (source : Counted)
    {x y z u v w : ℕ} (h : Hyperbolic u v w) (hs : PrimitiveSum x y z)
    (hx : Full u x) (hy : Full v y) (hz : Full w z) :
    ((max (max x y) z : ℕ) : ℝ) < tower 3 52.528 := by
  rcases classify h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact lt_trans (campana334Refined source hs (hx.lower a) (hy.lower b) (hz.lower c))
      (tower_strictMono 3 (by norm_num))
  · exact lt_trans (campana245Refined source hs (hx.lower a) (hy.lower b) (hz.lower c))
      (tower_strictMono 3 (by norm_num))
  · exact campana237Refined source hs (hx.lower a) (hy.lower b) (hz.lower c)

#print axioms campana334Refined
#print axioms campana245Refined
#print axioms campana237Refined
#print axioms hyperbolicRefined
end WittABC.Campana.Refined
