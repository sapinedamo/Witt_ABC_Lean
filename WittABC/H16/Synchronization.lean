import WittABC.H16.Selected

/-! Transport §9. Synchronization of the three expansions. Each list
of factors includes the two endpoints, even for an empty path. The
independent pad is kept separate during a matching of the tuples. -/
noncomputable section
namespace WittABC.H16.Sync
open OAI.NumberTheory.ABC.Transport
open OAI.NumberTheory.ABC.Cost.StackBound
open StackPrice Real Finset
open scoped Classical
set_option maxHeartbeats 1300000

structure Schedule where
  steps : Fin 3 → ℕ
  width : ∀ i, Fin (steps i + 2) → ℕ
  positive : ∀ i j, 0 < width i j
  hub : ℕ
  hub_pos : 0 < hub

variable (S : Schedule)
def repeats := (∏ i, ∏ j, S.width i j) * S.hub

theorem repeats_pos : 0 < repeats S :=
  Nat.mul_pos (prod_pos fun i _ => prod_pos fun j _ => S.positive i j) S.hub_pos

abbrev Copies := Fin (repeats S)
abbrev Positions (Pad : Type) := Copies S × Pad

theorem uniform :
    ∃ (u : ∀ i j, Copies S → Fin (S.width i j)) (v : Copies S → Fin S.hub),
      (∀ i j, EvenFibers (u i j)) ∧ EvenFibers v := by
  have h (i) (j : Fin (S.steps i + 2)) : S.width i j ∣ repeats S :=
    dvd_mul_of_dvd_left ((dvd_prod_of_mem (S.width i) (mem_univ j)).trans
      (dvd_prod_of_mem (fun i => ∏ j, S.width i j) (mem_univ i))) _
  have hu (i) (j : Fin (S.steps i + 2)) :
      ∃ u : Copies S → Fin (S.width i j), EvenFibers u :=
    EvenFibers.exists_of_dvd (by simpa [Copies] using h i j)
  choose u hu using hu
  obtain ⟨v,hv⟩ : ∃ v : Copies S → Fin S.hub, EvenFibers v :=
    EvenFibers.exists_of_dvd (by
      rw [Fintype.card_fin,show Fintype.card (Copies S) = repeats S from Fintype.card_fin _]
      exact dvd_mul_left _ _)
  exact ⟨u,v,hu,hv⟩

variable (Pad : Type) [Fintype Pad] [Nonempty Pad]

/-- Both masks ignore the independent pad. No prime is an input. -/
theorem masks :
    ∃ (u : Copies S → Fin (S.width 0 0)) (v : Copies S → Fin S.hub),
      Balanced (fun x : Positions S Pad => u x.1) ∧
      Balanced (fun x : Positions S Pad => v x.1) := by
  let _ : Nonempty (Copies S) := ⟨⟨0,repeats_pos S⟩⟩
  obtain ⟨u,v,hu,hv⟩ := uniform S
  exact ⟨u 0 0,v,balancedEven ((hu 0 0).comp EvenFibers.fst),
    balancedEven (hv.comp EvenFibers.fst)⟩

omit [Fintype Pad] [Nonempty Pad] in
theorem same_joint {ι : Type} [Fintype ι] (a b : Copies S → ι)
    (ha : EvenFibers a) (hb : EvenFibers b) :
    ∃ e : Equiv.Perm (Positions S Pad), ∀ x, a x.1 = b (e x).1 ∧ x.2 = (e x).2 := by
  obtain ⟨e,h⟩ := ha.exists_perm hb
  exact ⟨e.prodCongr (Equiv.refl Pad),fun x => ⟨h x.1,rfl⟩⟩

theorem size_positions :
    log (Nat.card (Positions S Pad)) =
      (∑ i, ∑ j, log (S.width i j)) + log S.hub + log (Nat.card Pad) := by
  have hr : 0 < repeats S := repeats_pos S
  have hh := S.hub_pos
  have hu (i : Fin 3) : 0 < ∏ j, S.width i j := prod_pos fun j _ => S.positive i j
  have hv : 0 < ∏ i, ∏ j, S.width i j := prod_pos fun i _ => hu i
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Copies S),Fintype.card_fin,Nat.cast_mul,
    log_mul (by positivity) (by exact_mod_cast Nat.card_pos.ne'),repeats,Nat.cast_mul,
    log_mul (by positivity) (by positivity),Nat.cast_prod,log_prod]
  · simp only [Nat.cast_prod,log_prod (fun j _ => Nat.cast_ne_zero.mpr (S.positive _ j).ne')]
  · exact fun i _ => Nat.cast_ne_zero.mpr (hu i).ne'

end WittABC.H16.Sync
