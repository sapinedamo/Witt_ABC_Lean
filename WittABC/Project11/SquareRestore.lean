import WittABC.Project11.SquareFactors
import WittABC.Project11.SquareComparison

/-! Height, prop:fourpairs. Restore the missing powers of the base slot
in each two-point polynomial before computing the true square. -/
noncomputable section
namespace WittABC.Project11.SquareH16
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial Finset
open ReflectionH16 WittABC.H16 Signed UniH16
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {p s k : ℕ} [NeZero s] {K : Type} [Field K]

def other (hs : 46 < s) (j : Fin s) (h : j.val ∈ indices) : Fin s :=
  ⟨2*j.val,lt_of_le_of_lt (pairs.2.2.2 _ h).2 hs⟩

def restoredFactor (p : ℕ) (hs : 46 < s) (j : Fin s) (a : ℕ) (t : K) : WP (Fin 2) s K :=
  if h : j.val ∈ indices then
    (C t * X (0,j))^(a % q p j.val) *
    (C t * (X (0,other hs j h)*X (0,0)^(p^(2*j.val)) -
      (C t * X (0,j))^(q p j.val)))^(a / q p j.val)
  else if j.val ∈ doubles then X (0,j)^a else (C t * X (0,j))^a

def restored (p : ℕ) (hs : 46 < s) (u : Profile s k) (t : K) : WP (Fin 2) s K :=
  X (0,0)^(k-mass p u) * ∏ j, restoredFactor p hs j (u j).val t

private theorem restore_homogeneous (p : ℕ) (hs : 46 < s) (u : Profile s k) (t : K)
    (w : Fin 2 × Fin s → ℝ)
    (hw : ∀ j : Fin s, ∀ h : j.val ∈ indices,
      w (0,other hs j h) + (p:ℝ)^(2*j.val) * w (0,0) = (q p j.val:ℝ)*w (0,j)) :
    Homog w (((k-mass p u:ℕ):ℝ)*w (0,0) + ∑ j : Fin s, ((u j).val:ℝ)*w (0,j))
      (restored p hs u t) := by
  unfold restored
  refine Homog.mul ((Homog.X rfl).pow _) (Homog.prod ?_)
  intro j _
  have hx := (Homog.X (w := w) (i := (0,j)) rfl).C_mul t
  unfold restoredFactor
  split
  · next h =>
    have h1 := (Homog.X (R := K) (w := w) (i := (0,other hs j h)) rfl).mul
      ((Homog.X (w := w) (i := (0,0)) rfl).pow (p^(2*j.val)))
    rw [Nat.cast_pow, hw j h] at h1
    have h2 := (h1.sub (hx.pow (q p j.val))).C_mul t
    have ht := (hx.pow ((u j).val % q p j.val)).mul (h2.pow ((u j).val / q p j.val))
    convert ht using 1
    have he := congrArg (fun a : ℕ => (a:ℝ)) (Nat.mod_add_div (u j).val (q p j.val))
    simp only [Nat.cast_add, Nat.cast_mul] at he
    linarith only [congrArg (fun x => x*w (0,j)) he]
  · split
    · exact (Homog.X rfl).pow _
    · exact hx.pow _

private theorem restore_wt (p : ℕ) (hs : 46 < s) (u : Profile s k) (t : K)
    (hu : heightWeight p u ≤ k) {w : Fin 2 × Fin s → ℝ}
    (hw : ∀ j, w (0,j) = (p:ℝ)^j.val) :
    Homog w k (restored p hs u t) := by
  have hm : mass p u ≤ k := by exact_mod_cast (show (mass p u:ℝ) ≤ k by rw [mass_cast]; exact hu)
  have he := restore_homogeneous p hs u t w (by
    intro j h
    rw [hw,hw,hw]
    simp only [other, Fin.val_zero, pow_zero, q, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    rw [two_mul j.val, pow_add]
    ring)
  simp only [hw, Fin.val_zero, pow_zero, mul_one, Nat.cast_sub hm] at he
  change Homog w (((k:ℝ)-mass p u)+heightWeight p u) _ at he
  rwa [mass_cast, sub_add_cancel] at he

def restoreForm (p : ℕ) (hs : 46 < s) (u : Profile s k) (t : K)
    (hu : heightWeight p u ≤ k) : forms p s k K :=
  ⟨restored p hs u t, by
    intro m hm
    have h := restore_wt p hs u t hu (w := wt p) (fun _ => rfl) m (mem_support_iff.mpr hm)
    change Finsupp.weight (wt p) m = (k:ℝ) at h
    rw [← slotWeight_cast] at h
    exact Nat.cast_injective (R := ℝ) h⟩

theorem restore_level (p : ℕ) (hs : 46 < s) (u : Profile s k) (t : K)
    (hu : heightWeight p u ≤ k) {l : ℕ} (hl : profileEnergy p u < l) :
    restoreForm p hs u t hu ∈ univariate p s k K ⊓ filtration p s k K l := by
  refine ⟨(univariate_iff _).mpr (restore_wt p hs u t hu (w := xWt p) (fun _ => rfl)).low,?_⟩
  cases l with
  | zero => omega
  | succ l =>
    have he := restore_homogeneous p hs u t (energy p) (by
      intro j h
      simp only [energy, wt, other, Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      simpa only [E,nsmul_eq_mul] using (qE p j.val).symm)
    have hE : Homog (energy p) (profileEnergy p u) (restored p hs u t) := by
      simpa only [profileEnergy,energy,wt,Fin.val_zero,Nat.cast_zero,zero_mul,mul_zero,zero_add,
        Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using he
    exact hE.deg.mono (Nat.cast_le.mpr (Nat.le_of_lt_succ hl))

variable [Fact p.Prime]

private theorem norm_factor (hs : 46 < s) (u : Profile s k) (t : K) (j : Fin s) :
    normalize p s K (restoredFactor p hs j (u j).val t) = factor p j.val (u j).val t := by
  by_cases hj : j = 0
  · subst j
    simp [restoredFactor, factor, base_zero]
  have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
  have hc : normalize p s K (C t) = C t := by rw [normalize, waeval_C, algebraMap_eq]
  by_cases h : j.val ∈ indices
  · have h2 : 2*j.val ≠ 0 := by omega
    simp only [restoredFactor, factor, dite_eq_left h, ite_eq_left h, map_mul, map_pow, map_sub,
      normalize_X, other, z, ite_eq_right hj', ite_eq_right h2, Fin.val_zero, ite_true, one_pow,
      mul_one, hc]
  · by_cases hd : j.val ∈ doubles <;> simp [restoredFactor, factor, h, hd, normalize_X, z, hj', hc]

theorem normalize_restored (hs : 46 < s) (u : Profile s k) (t : K) :
    normalize p s K (restored p hs u t) = ∏ j, factor p j.val (u j).val t := by
  rw [restored,map_mul,map_pow,normalize_X,map_prod]
  simp only [Fin.val_zero, z, ite_true, one_pow, one_mul]
  exact prod_congr rfl fun j _ => norm_factor (p := p) hs u t j

#print axioms restore_level
#print axioms normalize_restored
end WittABC.Project11.SquareH16
