import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Two corrections for three kernels
S. Pineda Montoya, Orders, main:three and sec:three.
The first correction is a signed difference of ranks and the second
is the actual quotient dimension. No characteristic restriction.
-/
noncomputable section
namespace WittABC.RankBounds

open Module Submodule
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (A B C : Submodule K E)

def numerator := (A ⊔ B) ⊓ (A ⊔ C)
def denominator := A ⊔ (B ⊓ C)

theorem contained : denominator A B C ≤ numerator A B C :=
  le_inf (sup_le_sup_left inf_le_left _) (sup_le_sup_left inf_le_right _)

def relation := (denominator A B C).submoduleOf (numerator A B C)

/-- The pairwise estimate may be negative. -/
def beta : ℤ := (finrank K (A ⊓ B : Submodule K E) : ℤ) +
  finrank K (A ⊓ C : Submodule K E) - finrank K A

def gamma : ℤ := (finrank K (A ⊔ (B ⊔ C) : Submodule K E) : ℤ) -
  finrank K (B ⊔ C : Submodule K E)

def eta : ℤ := finrank K (numerator A B C ⧸ relation A B C)

theorem threeKernels [FiniteDimensional K E] :
    (finrank K (A ⊓ B ⊓ C : Submodule K E) : ℤ) =
      beta A B C + gamma A B C + eta A B C ∧ 0 ≤ gamma A B C ∧ 0 ≤ eta A B C := by
  have hq := (relation A B C).finrank_quotient_add_finrank
  have hr : finrank K (relation A B C) = finrank K (denominator A B C) :=
    (Submodule.submoduleOfEquivOfLe (contained A B C)).finrank_eq
  rw [hr] at hq
  unfold numerator denominator at hq
  have h₁ := A.finrank_sup_add_finrank_inf_eq B
  have h₂ := A.finrank_sup_add_finrank_inf_eq C
  have h₃ := B.finrank_sup_add_finrank_inf_eq C
  have h₄ := A.finrank_sup_add_finrank_inf_eq (B ⊓ C)
  have h₅ := (A ⊔ B).finrank_sup_add_finrank_inf_eq (A ⊔ C)
  have heq : A ⊔ B ⊔ (A ⊔ C) = A ⊔ (B ⊔ C) := by
    rw [← sup_assoc, sup_assoc A B A, sup_comm B A, ← sup_assoc, sup_idem, sup_assoc]
  rw [heq] at h₅
  have h₆ := Submodule.finrank_mono (show B ⊔ C ≤ A ⊔ (B ⊔ C) from le_sup_right)
  unfold beta gamma eta numerator
  rw [inf_assoc]
  omega

/-- Each of the three pairs has its own representative. -/
def compatible : Submodule K ((E ⧸ A) × (E ⧸ B) × (E ⧸ C)) where
  carrier := {q | ∃ u v w : E, A.mkQ u = q.1 ∧ B.mkQ u = q.2.1 ∧
    A.mkQ v = q.1 ∧ C.mkQ v = q.2.2 ∧ B.mkQ w = q.2.1 ∧ C.mkQ w = q.2.2}
  zero_mem' := ⟨0,0,0,by simp⟩
  add_mem' := by
    rintro p q ⟨u,v,w,h₁,h₂,h₃,h₄,h₅,h₆⟩ ⟨u',v',w',g₁,g₂,g₃,g₄,g₅,g₆⟩
    exact ⟨u+u',v+v',w+w', by simp [-Submodule.mkQ_apply, h₁,h₂,h₃,h₄,h₅,h₆,g₁,g₂,g₃,g₄,g₅,g₆]⟩
  smul_mem' := by
    rintro r p ⟨u,v,w,h₁,h₂,h₃,h₄,h₅,h₆⟩
    exact ⟨r • u,r • v,r • w, by simp [-Submodule.mkQ_apply, h₁,h₂,h₃,h₄,h₅,h₆]⟩

/-- The range of this map consists exactly of simultaneous lifts. -/
def diagonal : E →ₗ[K] compatible A B C where
  toFun x := ⟨(A.mkQ x, B.mkQ x, C.mkQ x), ⟨x,x,x,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  map_add' x y := by apply Subtype.ext; simp
  map_smul' r x := by apply Subtype.ext; simp

theorem memReduced (x : numerator A B C) :
    (A.mkQ x.val, (0 : E ⧸ B), (0 : E ⧸ C)) ∈ compatible A B C := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp x.property.1
  obtain ⟨a', ha', c, hc, hac⟩ := Submodule.mem_sup.mp x.property.2
  refine ⟨b,c,0,?_,?_,?_,?_,map_zero _,map_zero _⟩
  · rw [← hab, map_add, show A.mkQ a = 0 from Submodule.Quotient.mk_eq_zero _ |>.mpr ha, zero_add]
  · exact (Submodule.Quotient.mk_eq_zero _).mpr hb
  · rw [← hac, map_add, show A.mkQ a' = 0 from Submodule.Quotient.mk_eq_zero _ |>.mpr ha', zero_add]
  · exact (Submodule.Quotient.mk_eq_zero _).mpr hc

def reduced : numerator A B C →ₗ[K] compatible A B C where
  toFun x := ⟨(A.mkQ x.val,0,0), memReduced A B C x⟩
  map_add' x y := by apply Subtype.ext; simp
  map_smul' r x := by apply Subtype.ext; simp


def obstruction : numerator A B C →ₗ[K]
    (compatible A B C ⧸ LinearMap.range (diagonal A B C)) :=
  (LinearMap.range (diagonal A B C)).mkQ.comp (reduced A B C)

theorem obstruction_onto : Function.Surjective (obstruction A B C) := by
  intro t
  obtain ⟨q,rfl⟩ := (LinearMap.range (diagonal A B C)).mkQ_surjective t
  obtain ⟨u,v,w,h₁,h₂,h₃,h₄,h₅,h₆⟩ := q.property
  have hB : u-w ∈ B := (Submodule.Quotient.eq B).mp (h₂.trans h₅.symm)
  have hC : v-w ∈ C := (Submodule.Quotient.eq C).mp (h₄.trans h₆.symm)
  have hA : u-v ∈ A := (Submodule.Quotient.eq A).mp (h₁.trans h₃.symm)
  have hn : u-w ∈ numerator A B C :=
    ⟨Submodule.mem_sup_right hB, Submodule.mem_sup.mpr ⟨_,hA,_,hC,sub_add_sub_cancel ..⟩⟩
  let x : numerator A B C := ⟨u-w,hn⟩
  have he : reduced A B C x = q - diagonal A B C w := by
    apply Subtype.ext
    change (A.mkQ (u-w), (0 : E ⧸ B), (0 : E ⧸ C)) =
        (q.val.1 - A.mkQ w, q.val.2.1 - B.mkQ w, q.val.2.2 - C.mkQ w)
    rw [map_sub, h₁, h₅, h₆, sub_self, sub_self]
  refine ⟨x, ?_⟩
  change (LinearMap.range (diagonal A B C)).mkQ (reduced A B C x) = _
  rw [he, map_sub, show (LinearMap.range (diagonal A B C)).mkQ (diagonal A B C w) = 0
    from (Submodule.Quotient.mk_eq_zero _).mpr ⟨w,rfl⟩, sub_zero]

theorem obstruction_ker : LinearMap.ker (obstruction A B C) = relation A B C := by
  ext x
  change (Submodule.Quotient.mk (reduced A B C x) :
    compatible A B C ⧸ LinearMap.range (diagonal A B C)) = 0 ↔ x.val ∈ A ⊔ (B ⊓ C)
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨w, hw⟩
    have ht : (A.mkQ w, B.mkQ w, C.mkQ w) =
        (A.mkQ x.val, (0 : E ⧸ B), (0 : E ⧸ C)) := congrArg Subtype.val hw
    obtain ⟨ha,hb,hc⟩ := show A.mkQ w = A.mkQ x.val ∧ B.mkQ w = 0 ∧ C.mkQ w = 0
      from by simpa only [Prod.mk.injEq] using ht
    exact Submodule.mem_sup.mpr ⟨x.val-w, (Submodule.Quotient.eq A).mp ha.symm, w,
      ⟨(Submodule.Quotient.mk_eq_zero _).mp hb, (Submodule.Quotient.mk_eq_zero _).mp hc⟩,
      sub_add_cancel ..⟩
  · intro hx
    obtain ⟨a,ha,w,hw,haw⟩ := Submodule.mem_sup.mp hx
    refine ⟨w, ?_⟩
    apply Subtype.ext
    change (A.mkQ w, B.mkQ w, C.mkQ w) =
        (A.mkQ x.val, (0 : E ⧸ B), (0 : E ⧸ C))
    rw [← haw, map_add, show A.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ha,
      zero_add, show B.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hw.1,
      show C.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hw.2]

/-- Pairwise compatible residues modulo the diagonal are the obstruction
space, without any assumption that the residues be constant. -/
def residueEquiv : (numerator A B C ⧸ relation A B C) ≃ₗ[K]
    (compatible A B C ⧸ LinearMap.range (diagonal A B C)) := by
  rw [← obstruction_ker]
  exact (obstruction A B C).quotKerEquivOfSurjective (obstruction_onto A B C)

theorem eta_residues : eta A B C =
    (finrank K (compatible A B C ⧸ LinearMap.range (diagonal A B C)) : ℤ) :=
  congrArg Nat.cast (residueEquiv A B C).finrank_eq


/-- The alternative presentation in the proof of main:three. The minus
sign ensures that the comparison takes a+b = a'+c to the class of c-b. -/
def altNum := A ⊓ (B ⊔ C)
def altRel := ((A ⊓ B) ⊔ (A ⊓ C)).submoduleOf (altNum A B C)

set_option maxHeartbeats 500000 in
def altReduced : altNum A B C →ₗ[K] compatible A B C where
  toFun x := ⟨(0, B.mkQ (-x.val), 0), by
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp x.property.2
    refine ⟨-x.val,0,-c,(Submodule.Quotient.mk_eq_zero A).mpr (A.neg_mem x.property.1),
      rfl, map_zero _,map_zero _,?_, (Submodule.Quotient.mk_eq_zero C).mpr (C.neg_mem hc)⟩
    rw [← hbc, map_neg, map_neg, map_add,
      show B.mkQ b = 0 from (Submodule.Quotient.mk_eq_zero B).mpr hb, zero_add]⟩
  map_add' x y := by apply Subtype.ext; simp; exact add_comm _ _
  map_smul' r x := by apply Subtype.ext; simp

def altMap : altNum A B C →ₗ[K]
    (compatible A B C ⧸ LinearMap.range (diagonal A B C)) :=
  (LinearMap.range (diagonal A B C)).mkQ.comp (altReduced A B C)

theorem alt_onto : Function.Surjective (altMap A B C) := by
  intro t
  obtain ⟨q,rfl⟩ := (LinearMap.range (diagonal A B C)).mkQ_surjective t
  obtain ⟨u,v,w,h₁,h₂,h₃,h₄,h₅,h₆⟩ := q.property
  have hA : v-u ∈ A := (Submodule.Quotient.eq A).mp (h₃.trans h₁.symm)
  have hB : w-u ∈ B := (Submodule.Quotient.eq B).mp (h₅.trans h₂.symm)
  have hC : v-w ∈ C := (Submodule.Quotient.eq C).mp (h₄.trans h₆.symm)
  have hn : v-u ∈ altNum A B C :=
    ⟨hA, Submodule.mem_sup.mpr ⟨_,hB,_,hC,by rw [add_comm, sub_add_sub_cancel]⟩⟩
  let x : altNum A B C := ⟨v-u,hn⟩
  have he : altReduced A B C x = q - diagonal A B C v := by
    apply Subtype.ext
    change ((0 : E ⧸ A), B.mkQ (-(v-u)), (0 : E ⧸ C)) =
        (q.val.1 - A.mkQ v, q.val.2.1 - B.mkQ v, q.val.2.2 - C.mkQ v)
    rw [neg_sub, map_sub, h₂, h₃, h₄, sub_self, sub_self]
  refine ⟨x, ?_⟩
  change (LinearMap.range (diagonal A B C)).mkQ (altReduced A B C x) = _
  rw [he, map_sub, show (LinearMap.range (diagonal A B C)).mkQ (diagonal A B C v) = 0
    from (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,rfl⟩, sub_zero]

theorem alt_ker : LinearMap.ker (altMap A B C) = altRel A B C := by
  ext x
  change (Submodule.Quotient.mk (altReduced A B C x) :
    compatible A B C ⧸ LinearMap.range (diagonal A B C)) = 0 ↔ x.val ∈ (A ⊓ B) ⊔ (A ⊓ C)
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨w, hw⟩
    have ht : (A.mkQ w, B.mkQ w, C.mkQ w) =
        ((0 : E ⧸ A), B.mkQ (-x.val), (0 : E ⧸ C)) := congrArg Subtype.val hw
    obtain ⟨ha,hb,hc⟩ := show A.mkQ w = 0 ∧ B.mkQ w = B.mkQ (-x.val) ∧ C.mkQ w = 0
      from by simpa only [Prod.mk.injEq] using ht
    have hwA := (Submodule.Quotient.mk_eq_zero A).mp ha
    have hwB := (Submodule.Quotient.eq B).mp hb
    rw [sub_neg_eq_add] at hwB
    exact Submodule.mem_sup.mpr ⟨w+x.val, ⟨A.add_mem hwA x.property.1, hwB⟩, -w,
      ⟨A.neg_mem hwA, C.neg_mem ((Submodule.Quotient.mk_eq_zero C).mp hc)⟩,
      by rw [add_comm w, add_assoc, add_neg_cancel, add_zero]⟩
  · intro hx
    obtain ⟨b,hb,c,hc,hbc⟩ := Submodule.mem_sup.mp hx
    refine ⟨-c, ?_⟩
    apply Subtype.ext
    change (A.mkQ (-c), B.mkQ (-c), C.mkQ (-c)) =
        ((0 : E ⧸ A), B.mkQ (-x.val), (0 : E ⧸ C))
    rw [← hbc, show A.mkQ (-c) = 0 from (Submodule.Quotient.mk_eq_zero A).mpr (A.neg_mem hc.1),
      show C.mkQ (-c) = 0 from (Submodule.Quotient.mk_eq_zero C).mpr (C.neg_mem hc.2),
      map_neg, map_neg, map_add, show B.mkQ b = 0 from (Submodule.Quotient.mk_eq_zero B).mpr hb.2,
      zero_add]

def intersectionEquiv : (numerator A B C ⧸ relation A B C) ≃ₗ[K]
    (altNum A B C ⧸ altRel A B C) := by
  rw [← alt_ker]
  exact (residueEquiv A B C).trans
    ((altMap A B C).quotKerEquivOfSurjective (alt_onto A B C)).symm

#print axioms alt_onto
#print axioms alt_ker
#print axioms intersectionEquiv

#print axioms obstruction_onto
#print axioms obstruction_ker
#print axioms residueEquiv
#print axioms eta_residues

#print axioms contained
#print axioms threeKernels
#print axioms memReduced
end WittABC.RankBounds
