import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Ordered two-variable truncation
S. Pineda Montoya, Transport, Theorem B (thm:b, sec:cut).
Words retain the order of the tensor factors throughout. Only the additive
identity F = G + C + I in the selected slot is used.
-/
namespace WittABC.TensorTransfer

inductive Letter where
  | G | F | C | I

open Letter
variable {M : Type*} [AddCommGroup M]

/-- Prepend a choice for the current tensor slot. -/
def slot (P : List Letter → M) (x : Letter) (xs : List Letter) := P (x :: xs)

/-- The slotwise expansion required on words of length n only. -/
def Expands (n : ℕ) (P : List Letter → M) : Prop :=
  ∀ a b : List Letter, a.length + b.length + 1 = n →
    P (a ++ F :: b) = P (a ++ G :: b) + P (a ++ C :: b) + P (a ++ I :: b)

theorem Expands.slot {n : ℕ} {P : List Letter → M} (h : Expands (n+1) P) (x : Letter) :
    Expands n (slot P x) := by
  intro a b hab
  exact h (x::a) b (by simp only [List.length_cons]; omega)

def shift (u : ℕ → ℤ) (i : ℕ) := u (i+1)

/-- An exclusive bound, so the paper's inclusive cutoff d uses cut (d+1). -/
def cut (d i : ℕ) : ℤ := if i < d then 1 else 0

/-- beta (d+1) h is b_d(h). The auxiliary beta 0 is identically zero. -/
def beta : ℕ → ℕ → ℤ
  | 0, _ => 0
  | _+1, 0 => 1
  | d+1, h+1 => (-1:ℤ)^(d+h+1) * Nat.choose h d

theorem beta_vanish {d h : ℕ} (hh : h < d) : beta (d+1) (h+1) = 0 := by
  simp [beta, Nat.choose_eq_zero_of_lt hh]

theorem shift_cut (d : ℕ) : shift (cut d) = cut (d-1) := by
  funext i
  simp only [shift, cut, show i+1 < d ↔ i < d-1 by omega]

theorem shift_beta (d : ℕ) : shift (beta d) = beta (d-1) - beta d := by
  funext j
  simp only [shift, Pi.sub_apply]
  cases d with
  | zero => simp [beta]
  | succ d =>
    rw [Nat.add_sub_cancel]
    cases d with
    | zero =>
      cases j with
      | zero => simp [beta]
      | succ j => simp [beta, pow_succ]
    | succ d =>
      cases j with
      | zero => simp [beta]
      | succ j =>
        simp only [beta, Nat.choose_succ_succ', Nat.cast_add]
        rw [show d+1+(j+1)+1 = d+j+1+1+1 by omega,
            show d+1+j+1 = d+j+1+1 by omega, pow_succ _ (d+j+1+1), pow_succ _ (d+j+1)]
        ring

/-- A word on {o,C,I} represents disjoint sets S,T of C and I positions.
Each C shifts u once and each I shifts v once, giving weight u |S| * v |T|. -/
def weighted : ℕ → Letter → (ℕ → ℤ) → (ℕ → ℤ) → (List Letter → M) → M
  | 0, _, u, v, P => (u 0 * v 0) • P []
  | n+1, o, u, v, P =>
    weighted n o u v (slot P o) +
    weighted n o (shift u) v (slot P C) +
    weighted n o u (shift v) (slot P I)

theorem weighted_add (n : ℕ) (o : Letter) (u v : ℕ → ℤ) (P A B D : List Letter → M)
    (h : ∀ a : List Letter, a.length = n → P a = A a + B a + D a) :
    weighted n o u v P =
      weighted n o u v A + weighted n o u v B + weighted n o u v D := by
  induction n generalizing P A B D u v with
  | zero => simp [weighted, h [] rfl, smul_add]
  | succ n ih =>
    have hs (x : Letter) (a : List Letter) (ha : a.length = n) :
        slot P x a = slot A x a + slot B x a + slot D x a :=
      h (x::a) (by simp [ha])
    simp only [weighted]
    rw [ih _ _ _ _ _ _ (hs o), ih _ _ _ _ _ _ (hs C), ih _ _ _ _ _ _ (hs I)]
    abel

theorem weighted_left (n : ℕ) (o : Letter) (u w v : ℕ → ℤ) (P : List Letter → M) :
    weighted n o (u-w) v P = weighted n o u v P - weighted n o w v P := by
  induction n generalizing P u w v with
  | zero => simp [weighted, sub_mul, sub_smul]
  | succ n ih =>
    simp only [weighted, show shift (u-w) = shift u - shift w by rfl, ih]
    abel

theorem weighted_right (n : ℕ) (o : Letter) (u v w : ℕ → ℤ) (P : List Letter → M) :
    weighted n o u (v-w) P = weighted n o u v P - weighted n o u w P := by
  induction n generalizing P u v w with
  | zero => simp [weighted, mul_sub, sub_smul]
  | succ n ih =>
    simp only [weighted, show shift (v-w) = shift v - shift w by rfl, ih]
    abel

theorem changeOrigin (n d e : ℕ) (P : List Letter → M) (h : Expands n P) :
    weighted n G (cut d) (cut e) P = weighted n F (beta d) (beta e) P := by
  induction n generalizing d e P with
  | zero => cases d <;> cases e <;> simp [weighted, cut, beta]
  | succ n ih =>
    have hf := weighted_add n F (beta d) (beta e)
      (slot P F) (slot P G) (slot P C) (slot P I)
      (fun a ha => h [] a (by simp [ha]))
    simp only [weighted, shift_cut, shift_beta]
    rw [ih _ _ _ (h.slot G), ih _ _ _ (h.slot C), ih _ _ _ (h.slot I),
      hf, weighted_left, weighted_right]
    abel


/-- Sum over nonempty error patterns. Until the first error is chosen we
recurse on the F branch. All later slots use the full weighted expansion. -/
def nonempty : ℕ → (ℕ → ℤ) → (ℕ → ℤ) → (List Letter → M) → M
  | 0, _, _, _ => 0
  | n+1, u, v, P =>
    nonempty n u v (slot P F) +
    weighted n F (shift u) v (slot P C) +
    weighted n F u (shift v) (slot P I)

theorem splitEmpty (n : ℕ) (u v : ℕ → ℤ) (P : List Letter → M) :
    weighted n F u v P =
    (u 0 * v 0) • P (List.replicate n F) + nonempty n u v P := by
  induction n generalizing P with
  | zero => simp [weighted, nonempty]
  | succ n ih =>
    rw [weighted, nonempty, ih, List.replicate_succ]
    simp only [slot]
    abel

/-- Theorem B including the cancellation of the empty pattern. -/
theorem twoTruncations (n d e : ℕ) (P : List Letter → M) (h : Expands n P) :
    P (List.replicate n F) - weighted n G (cut (d+1)) (cut (e+1)) P =
      -nonempty n (beta (d+1)) (beta (e+1)) P := by
  rw [changeOrigin n (d+1) (e+1) P h, splitEmpty]
  simp [beta]

section Multilinear

variable {R : Type*} [CommRing R] {n : ℕ} {V : Fin n → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [Module R M]

/-- Evaluate the letter in each slot of a multilinear map. On the words
used here the list has length n, hence the fallback letter is never read. -/
def entries (v : ∀ i, Letter → V i) (xs : List Letter) (i : Fin n) : V i :=
  v i (xs[i.val]?.getD F)

omit [∀ i, AddCommGroup (V i)] in
theorem entries_update (v : ∀ i, Letter → V i) (a b : List Letter) (ha : a.length < n)
    (x : Letter) :
    entries v (a ++ x::b) = Function.update (entries v (a ++ F::b))
      (⟨a.length, ha⟩ : Fin n) (v ⟨a.length, ha⟩ x) := by
  funext i
  by_cases he : i = (⟨a.length, ha⟩ : Fin n)
  · subst i
    simp [entries]
  · rw [Function.update_of_ne he]
    by_cases hi : i.val < a.length
    · simp [entries, List.getElem?_append_left hi]
    · have hi' : a.length < i.val := by
        have hn : i.val ≠ a.length := fun h => he (Fin.ext h)
        omega
      obtain ⟨k, hd⟩ : ∃ k, i.val - a.length = k+1 := ⟨_, (Nat.sub_add_cancel (by omega : 1 ≤ i.val - a.length)).symm⟩
      simp only [entries, List.getElem?_append_right hi'.le, hd, List.getElem?_cons_succ]

theorem expandsMultilinear (T : MultilinearMap R V M) (v : ∀ i, Letter → V i)
    (hv : ∀ i, v i F = v i G + v i C + v i I) :
    Expands n (fun xs => T (entries v xs)) := by
  intro a b hab
  have ha : a.length < n := by omega
  dsimp only
  rw [entries_update v a b ha F, entries_update v a b ha G,
      entries_update v a b ha C, entries_update v a b ha I, hv,
      T.map_update_add, T.map_update_add]

/-- The specialization to any ordered multilinear evaluation, in
particular to the canonical tensor-product map over a field. -/
theorem twoTruncationsMultilinear (T : MultilinearMap R V M) (v : ∀ i, Letter → V i)
    (hv : ∀ i, v i F = v i G + v i C + v i I) (d e : ℕ) :
    T (fun i => v i F) -
      weighted n G (cut (d+1)) (cut (e+1)) (fun xs => T (entries v xs)) =
      -nonempty n (beta (d+1)) (beta (e+1)) (fun xs => T (entries v xs)) := by
  have he : entries v (List.replicate n F) = (fun i => v i F) := by
    funext i
    simp [entries, i.isLt]
  rw [← he]
  exact twoTruncations n d e _ (expandsMultilinear T v hv)

end Multilinear

#print axioms Expands.slot
#print axioms beta_vanish
#print axioms shift_cut
#print axioms shift_beta
#print axioms weighted_add
#print axioms weighted_left
#print axioms weighted_right
#print axioms changeOrigin
#print axioms splitEmpty
#print axioms twoTruncations
#print axioms entries_update
#print axioms expandsMultilinear
#print axioms twoTruncationsMultilinear
end WittABC.TensorTransfer
