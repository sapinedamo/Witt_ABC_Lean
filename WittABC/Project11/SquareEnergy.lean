import WittABC.Project11.ReflectionH16
import OAI.NumberTheory.ABC.Witt.Energy

/-!
# Highest energy of the actual Witt square

Height, proof of prop:fourpairs and prop:alt-square. In the normalized
variables the zeroth slot is one. Truncate each summand just before slot
j to bound every addition carry by energy (j−1)pʲ. All slots at and
above j can then be added by ordinary addition in slot j.
-/
noncomputable section
namespace WittABC.Project11.SquareH16
open OAI.NumberTheory.ABC.Witt MvPolynomial Finset ReflectionH16

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {p s : ℕ} {R : Type} [CommRing R]

def E (p j : ℕ) := (j:ℝ)*(p:ℝ)^j

def z (j : ℕ) : MvPolynomial ℕ R := if j = 0 then 1 else X j

def normal (p s : ℕ) (R : Type) [CommRing R] : W p s (MvPolynomial ℕ R) :=
  .mk fun j => z j.val

theorem z_homog (p j : ℕ) : Homog (E p) (E p j) (z j : MvPolynomial ℕ R) := by
  unfold z
  split
  · next hj => exact Homog.one (by simp [E, hj])
  · exact Homog.X rfl

theorem normal_energy : WEnergy (E p) (normal p s R) := fun j => (z_homog p j.val).deg

def part (j : Fin s) (x : W p s (MvPolynomial ℕ R)) :=
  weightedHomogeneousComponent (E p) (E p j.val) (x.slot j)

variable [Fact p.Prime]

private def lo (j : Fin s) (x : W p s (MvPolynomial ℕ R)) : W p s (MvPolynomial ℕ R) :=
  .mk fun k => if k.val < j.val then x.slot k else 0

private def hi (j : Fin s) (x : W p s (MvPolynomial ℕ R)) : W p s (MvPolynomial ℕ R) :=
  .mk fun k => if k.val < j.val then 0 else x.slot k

private theorem decomp (j : Fin s) (x : W p s (MvPolynomial ℕ R)) :
    lo j x + hi j x = x := by
  apply W.ext
  intro k
  rw [W.slot_add_of_disjoint]
  · by_cases hk : k.val < j.val <;> simp only [lo, hi, hk, ite_true, ite_false, add_zero, zero_add]
  intro i
  by_cases hk : i.val < j.val <;> simp only [lo, hi, hk, ite_true, ite_false, or_true, true_or]

omit [Fact p.Prime] in
private theorem starts (j : Fin s) (x : W p s (MvPolynomial ℕ R)) :
    W.Starts j.val (hi j x) := by intro i hj; simp only [hi, ite_eq_left hj]

omit [Fact p.Prime] in
private theorem lo_bound (j : Fin s) {x : W p s (MvPolynomial ℕ R)}
    (hx : WEnergy (E p) x) : WDeg (E p) ((j.val:ℝ)-1) (lo j x) := by
  intro i
  by_cases h : i.val < j.val
  · simp only [lo, ite_eq_left h]
    apply (hx i).mono
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [le_sub_iff_add_le]
    exact_mod_cast h
  · simp only [lo, ite_eq_right h]
    exact Deg.zero

/-- Carry terms have strictly smaller energy. -/
theorem part_add (j : Fin s) {x y : W p s (MvPolynomial ℕ R)}
    (hx : WEnergy (E p) x) (hy : WEnergy (E p) y) :
    part j (x+y) = part j x + part j y := by
  have hd := (lo_bound j hx).add (lo_bound j hy) j
  have hz : weightedHomogeneousComponent (E p) (E p j.val)
      ((lo j x + lo j y).slot j) = 0 := by
    have hp := (Fact.out (p := p.Prime)).pos
    apply weightedHomogeneousComponent_eq_zero'
    intro d h
    exact ((hd d h).trans_lt (mul_lt_mul_of_pos_right (sub_lt_self _ zero_lt_one)
      (by positivity))).ne
  unfold part
  have hxy : x+y = lo j x + lo j y + (hi j x + hi j y) := by
    rw [add_add_add_comm, decomp, decomp]
  rw [hxy, W.slot_add_of_starts _ j ((starts j x).add (starts j y)),
    W.slot_add_of_starts _ j (starts j y), map_add, hz, zero_add, map_add]
  simp [hi]

private theorem part_sum {ι : Type} (j : Fin s) {t : Finset ι}
    {f : ι → W p s (MvPolynomial ℕ R)} (h : ∀ i ∈ t, WEnergy (E p) (f i)) :
    part j (∑ i ∈ t, f i) = ∑ i ∈ t, part j (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [part]
  | @insert i t hi ih =>
    have ht : ∀ a ∈ t, WEnergy (E p) (f a) := fun a ha => h a (mem_insert_of_mem ha)
    rw [sum_insert hi, sum_insert hi, part_add j (h i (mem_insert_self ..)) (WEnergy.sum ht), ih ht]

private def cross (p h l : ℕ) : MvPolynomial ℕ R := z h ^ (p^l) * z l ^ (p^h)

omit [Fact p.Prime] in
private theorem cross_homog (h l : ℕ) :
    Homog (E p) (E p (h+l)) (cross p h l : MvPolynomial ℕ R) := by
  unfold cross
  convert ((z_homog (R := R) p h).pow (p^l)).mul ((z_homog p l).pow (p^h)) using 1
  unfold E
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, pow_add]
  ring

variable [CharP R p]

private def pure (p s : ℕ) (h : Fin s) : W p s (MvPolynomial ℕ R) :=
  W.single h.val (z h.val)

private theorem pair_energy (h l : Fin s) :
    WEnergy (E p) (pure p s h * pure p s l : W p s (MvPolynomial ℕ R)) :=
  (WEnergy.single (z_homog p h.val).deg).mul (WEnergy.single (z_homog p l.val).deg)

private theorem pair_part (j h l : Fin s) :
    part j (pure p s h * pure p s l : W p s (MvPolynomial ℕ R)) =
      if j.val = h.val+l.val then cross p h.val l.val else 0 := by
  rw [part, pure, pure, W.single_mul_single, W.slot_single]
  split
  · next he =>
    rw [he]
    apply weightedHomogeneousComponent_eq_self
    intro d hd
    exact cross_homog h.val l.val d (mem_support_iff.mpr hd)
  · exact map_zero _

private theorem double_sum (j : Fin s) :
    part j (normal p s R ^ 2) =
    ∑ h : Fin s, ∑ l : Fin s, if j.val = h.val+l.val then cross p h.val l.val else 0 := by
  have hz : normal p s R = ∑ h : Fin s, pure p s h := (W.sum_single _).symm
  rw [sq, hz, sum_mul]
  simp only [mul_sum]
  rw [part_sum j (fun h _ => WEnergy.sum (fun l _ => pair_energy h l))]
  apply sum_congr rfl
  intro h _
  rw [part_sum j (fun l _ => pair_energy h l)]
  exact sum_congr rfl fun l _ => pair_part j h l

private theorem single_sum (j : Fin s) :
    part j (normal p s R ^ 2) =
    ∑ h ∈ range (j.val+1), cross p h (j.val-h) := by
  rw [double_sum]
  let f (h : ℕ) : MvPolynomial ℕ R := if h ≤ j.val then cross p h (j.val-h) else 0
  have he : (range s).filter (fun h => h ≤ j.val) = range (j.val+1) := by
    ext n
    simp only [mem_filter, mem_range]
    omega
  rw [← he, sum_filter, ← Fin.sum_univ_eq_sum_range f s]
  apply sum_congr rfl
  intro h _
  by_cases hh : h.val ≤ j.val
  · let k : Fin s := ⟨j.val-h.val, by omega⟩
    rw [sum_eq_single_of_mem k (mem_univ _), ite_eq_left (show j.val = h.val+k.val by
      dsimp [k]; omega)]
    · exact (ite_eq_left hh).symm
    intro l _ hne
    rw [ite_eq_right]
    intro heq
    apply hne
    apply Fin.ext
    dsimp [k]
    omega
  · unfold f
    rw [ite_eq_right hh]
    exact sum_eq_zero fun l _ => ite_eq_right (by omega)

/-- The precise component at energy jpʲ for the true normalized Witt square. -/
theorem energy_component (j : Fin s) (hj : 0 < j.val) :
    part j (normal p s R ^ 2) = topSquare p j.val := by
  rw [single_sum, sum_range_succ]
  have he := sum_Ico_eq_sub (fun h : ℕ => (cross p h (j.val-h) : MvPolynomial ℕ R))
    (show 1 ≤ j.val from hj)
  rw [sum_range_one] at he
  have hmid : (∑ h ∈ Ico 1 j.val, cross p h (j.val-h) : MvPolynomial ℕ R) =
      ∑ h ∈ Ico 1 j.val, X h^(p^(j.val-h))*X (j.val-h)^(p^h) := by
    apply sum_congr rfl
    intro h hh
    obtain ⟨hh, ht⟩ := mem_Ico.mp hh
    simp [cross, z, show h ≠ 0 by omega, show j.val-h ≠ 0 by omega]
  rw [← sub_add_cancel (∑ h ∈ range j.val, cross p h (j.val-h) : MvPolynomial ℕ R)
    (cross p 0 (j.val-0)), ← he, hmid, topSquare]
  simp [cross, z, hj.ne']
  ring

/-- The second filtration now gives the simultaneous sixteen-pair
substitution, with no term above the stated score. -/
theorem square_shear (j : Fin s) (hj : 0 < j.val) :
    weightedHomogeneousComponent (slotScore p) (slotScore p j.val)
      (part j (normal p s R ^ 2)) = shear p X j.val ∧
    ∀ w > slotScore p j.val, weightedHomogeneousComponent (slotScore p) w
      (part j (normal p s R ^ 2)) = 0 := by
  rw [energy_component j hj]
  have hp := (Fact.out (p := p.Prime)).pos
  exact ⟨secondary_component hp hj, fun _ hw => higher_component hp hw⟩

#print axioms energy_component
#print axioms square_shear

#print axioms z_homog
#print axioms normal_energy
#print axioms part_add
/-- The normalized positive slots, with a spare variable at zero fixed.
Truncation identifies this sequence with every finite square. -/
def psi (p : ℕ) [Fact p.Prime] (j : ℕ) : MvPolynomial ℕ R :=
  if j = 0 then X 0 else (normal p (j+1) R ^ 2).slot (Fin.last j)

def firstPart (p : ℕ) (j : ℕ) : MvPolynomial ℕ R :=
  if j = 0 then X 0 else topSquare p j

omit [CharP R p] in
theorem psi_slot (j : Fin s) (hj : 0 < j.val) :
    psi p j.val = (normal p s R ^ 2).slot j := by
  have he : W.trunc (t := j.val+1) j.isLt (normal p s R) = normal p (j.val+1) R := by
    apply W.ext
    intro i
    rw [W.slot_trunc]
    rfl
  rw [psi, ite_eq_right hj.ne', ← he, ← map_pow, W.slot_trunc]
  rfl

theorem psi_energy (j : ℕ) : Deg (E p) (E p j) (psi p j : MvPolynomial ℕ R) := by
  unfold psi
  split
  · next hj => exact Deg.X (by rw [hj])
  · exact ((normal_energy (p := p) (s := j+1) (R := R)).pow 2) (Fin.last j)

theorem psi_part (j : ℕ) :
    weightedHomogeneousComponent (E p) (E p j) (psi p j : MvPolynomial ℕ R) =
      firstPart p j := by
  by_cases h : j = 0
  · subst j
    rw [psi, firstPart, ite_eq_left rfl, ite_eq_left rfl,
      weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_X ..)]
  rw [psi, firstPart, ite_eq_right h, ite_eq_right h]
  exact energy_component (Fin.last j) (Nat.pos_of_ne_zero h)

#print axioms psi_slot
#print axioms psi_energy
#print axioms psi_part

end WittABC.Project11.SquareH16
