import WittABC.Project11.JointListH16
import Mathlib.Data.List.Intervals

/-! Height §6. The iterated integral includes each positive slot exactly
once. The change in the second inequality is the signed reflection sum. -/
noncomputable section
namespace WittABC.Project11.Joint
open Finset Real
open WittABC.Project11.Moment WittABC.Project11.ReflectionH16
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private def finish : List Slot :=
  ([12,10,8] : List ℕ).map innerSlot ++ [⟨1,6,3,1⟩,⟨2,6,0,-1⟩]

private def small : List Slot := fixed ++ frontRates.map innerSlot ++ finish

private def plain (j : ℕ) : Slot := ⟨j,3*j,1,0⟩

private theorem outside {i : ℕ} (hi : 47 ≤ i) : i ∉ indices ∧ i ∉ doubles := by
  constructor
  · intro h
    have := (pairs.2.2.2 i h).2
    omega
  · intro h
    obtain ⟨j,hj,rfl⟩ := double_iff.mp h
    exact (by omega : ¬ 2*j ≤ 46) (pairs.2.2.2 j hj).2

private theorem order_perm (s : ℕ) :
    (order s).Perm (small ++ (List.Ico 47 s).map plain) := by
  have he : (((List.range' 47 (s-47)).map (3*·)).map innerSlot) =
      (List.Ico 47 s).map plain := by
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    have h := (List.Ico.mem.mp hi).1
    simp [innerSlot,show ¬ 3*i ≤ 48 by omega,plain]
  unfold order innerRates rates small finish
  rw [List.map_append,List.map_append,he]
  simp only [List.append_assoc]
  apply List.Perm.append_left
  apply List.Perm.append_left
  exact List.perm_append_comm

private theorem small_slots :
    (small.map Slot.j).Nodup ∧ (small.map Slot.j).toFinset = Ico 1 47 := by
  decide +kernel

private theorem index_perm (s : ℕ) :
    ((order s).map Slot.j).Perm (small.map Slot.j ++ List.Ico 47 s) := by
  have h := (order_perm s).map Slot.j
  simpa [List.map_map,Function.comp_def,plain] using h

theorem unique {s : ℕ} (hs : 47 ≤ s) : ((order s).map Slot.j).Nodup := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  apply (index_perm (47 + t)).nodup_iff.mpr
  rw [List.nodup_append]
  refine ⟨small_slots.1,List.Ico.nodup _ _,?_⟩
  intro i hi j hi' he
  subst j
  have ht := List.mem_toFinset.mpr hi
  rw [small_slots.2,mem_Ico] at ht
  have hh := List.Ico.mem.mp hi'
  omega

theorem all_slots {s : ℕ} (hs : 47 ≤ s) :
    ((order s).map Slot.j).toFinset = Finset.Ico 1 s := by
  ext i
  rw [List.mem_toFinset,(index_perm s).mem_iff,List.mem_append,← List.mem_toFinset,
    small_slots.2,mem_Ico,List.Ico.mem,mem_Ico]
  omega

private theorem valid_double (i : ℕ) (hi : i ∈ indices) :
    Slot.Valid ⟨2*i,6*i,0,-1⟩ := by
  have hz := (pairs.2.2.2 _ hi).1
  have hd : 2*i ∈ doubles := double_iff.mpr ⟨i,hi,rfl⟩
  norm_num [Slot.Valid,Slot.scale,slope,hd,hz]
  ring

private theorem valid_plain (j : ℕ) (hj : 0 < j) (hi : j ∉ indices) (hd : j ∉ doubles) :
    Slot.Valid (plain j) := by
  norm_num [Slot.Valid,Slot.scale,slope,plain,hj,hi,hd]

private theorem valid_inner (r : ℕ) (hr : r ∈ frontRates ++ [12,10,8]) :
    Slot.Valid (innerSlot r) := by
  have hf : ∀ r ∈ frontRates ++ [12,10,8],
      if r ≤ 48 then r/2-1 ∈ indices ∧ 2 < r ∧ 2*(r/2-1) = r-2
      else 0 < r/3 ∧ r/3 ∉ indices ∧ r/3 ∉ doubles ∧ 3*(r/3) = r := by
    decide +kernel
  have h := hf r hr
  by_cases hle : r ≤ 48
  · rw [ite_eq_left hle] at h
    obtain ⟨hi,hp,he⟩ := h
    have hd := Finset.disjoint_left.mp pairs.2.2.1 hi
    rw [innerSlot,ite_eq_left hle]
    unfold Slot.Valid Slot.scale
    dsimp only
    rw [slope,ite_eq_right hd,ite_eq_left hi,← he,Nat.cast_mul,Nat.cast_ofNat]
    refine ⟨by norm_num,by omega,by ring,by ring⟩
  · rw [ite_eq_right hle] at h
    obtain ⟨hj,hi,hd,he⟩ := h
    rw [innerSlot,ite_eq_right hle]
    have ht := valid_plain _ hj hi hd
    unfold plain at ht
    rwa [he] at ht

theorem valid (s : ℕ) : ∀ v ∈ order s, Slot.Valid v := by
  intro v hv
  have h := (order_perm s).mem_iff.mp hv
  simp only [small,fixed,finish,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,
    or_false] at h
  rcases h with (((⟨i,hi,rfl⟩|rfl)|⟨r,hr,rfl⟩)|(⟨r,hr,rfl⟩|rfl|rfl))|⟨i,hi,rfl⟩
  · exact valid_double _ ((by decide +kernel : ∀ i ∈ later, i ∈ indices) i hi)
  · exact valid_double 3 (by decide)
  · exact valid_inner _ (List.mem_append_left _ hr)
  · exact valid_inner _ (List.mem_append_right _ (by simpa using hr))
  · have hi : 1 ∈ indices := by decide
    have hd := Finset.disjoint_left.mp pairs.2.2.1 hi
    norm_num [Slot.Valid,Slot.scale,slope,hi,hd]
  · exact valid_double 1 (by decide)
  · have h47 := (List.Ico.mem.mp hi).1
    exact valid_plain _ (by omega) (outside h47).1 (outside h47).2

theorem run_eq (s : ℕ) (d : ℝ) :
    run (order s) (Moment.shift + Real.log s) d = value s d := by
  have hf (L : List ℕ) :
      run (L.map innerSlot ++ [⟨1,6,3,1⟩,⟨2,6,0,-1⟩]) = inner L := by
    induction L with
    | nil => rfl
    | cons r L ih =>
      rw [List.map_cons,List.cons_append,run,List.foldr_cons,← run,ih]
      change _ = next r (inner L)
      rw [next,innerSlot]
      split <;> rfl
  have hw (L : List ℕ) (T : List Slot) :
      run (L.map (fun i => ⟨2*i,6*i,0,-1⟩) ++ T) = L.foldr W (run T) := by
    induction L with
    | nil => rfl
    | cons r L ih =>
      rw [List.map_cons,List.cons_append,run,List.foldr_cons,← run,ih]
      rfl
  rw [order,fixed,List.append_assoc,List.append_assoc,hw,value]
  rw [← hf]
  rfl

theorem sum_slope {s : ℕ} (hs : 47 ≤ s) (z : ℕ → ℝ) :
    ∑ i ∈ Finset.Ico 1 s, slope i * z i =
      (∑ i ∈ Finset.Ico 1 s, z i) + ∑ i ∈ indices, (z (2*i)-z i/2) := by
  have hi : (Ico 1 s).filter (· ∈ indices) = indices := by
    ext i
    rw [mem_filter,mem_Ico]
    exact ⟨fun h => h.2,fun h => ⟨by
      have := pairs.2.2.2 i h
      omega,h⟩⟩
  have hd : (Ico 1 s).filter (· ∈ doubles) = doubles := by
    ext i
    rw [mem_filter,mem_Ico]
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    obtain ⟨i,hi,rfl⟩ := double_iff.mp h
    have := pairs.2.2.2 i hi
    omega
  have hz : ∑ i ∈ doubles, z i = ∑ i ∈ indices, z (2*i) := by
    rw [doubles,sum_image]
    intro i _ j _ he
    change 2*i = 2*j at he
    omega
  have eq (i : ℕ) : slope i * z i =
      z i + ((if i ∈ doubles then z i else 0) - (if i ∈ indices then z i / 2 else 0)) := by
    by_cases h : i ∈ indices
    · have h' := Finset.disjoint_left.mp pairs.2.2.1 h
      rw [slope,ite_eq_right h',ite_eq_left h,ite_eq_right h',ite_eq_left h]
      ring
    · by_cases h' : i ∈ doubles <;> simp [slope,h,h']
      ring
  simp_rw [eq]
  rw [sum_add_distrib,sum_sub_distrib,← sum_filter,← sum_filter,hi,hd,hz,sum_sub_distrib]

#print axioms valid
#print axioms unique
#print axioms all_slots
#print axioms run_eq
#print axioms sum_slope
end WittABC.Project11.Joint
