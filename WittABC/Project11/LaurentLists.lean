import WittABC.Project11.LaurentTerms
import WittABC.Project11.LaurentLoss

/-! Height §6. Explicit, integer-only lists for all the Laurent products.
Frequencies are natural numbers and the constant exponents are in units
of 1/10^7. The identity for each list is proved at every real argument. -/
noncomputable section
namespace WittABC.Project11.Laurent
open Finset Real WittABC.H16
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private def seq (l h : ℕ) := (List.range (h+1-l)).map (l + ·)
private def flipTerm (t : Term) : Term := {t with neg := !t.neg}
private def tayTerm (i : ℕ) : Term :=
  ⟨i % 2 != 0, 1, i.factorial, -((27540000*i:ℕ):ℤ), i⟩

def tau (n : ℕ) : List Term := (List.range (n+1)).map tayTerm
def minusTau (n : ℕ) : List Term := (tau n).map flipTerm

private def rateUnits (j n m : ℕ) : ℕ :=
  if j = 0 then n*(if m = 2 then 14667000 else 14787000) + n*m*12312000
  else n*(if m = 2 then 14954337 else 14894337) + n*m*12866163

private def negLossTerm (j scale n m : ℕ) : Term :=
  ⟨n % 2 != 0, scale, n.factorial, -((rateUnits j n m):ℤ), n*m⟩

private def negLoss (j scale : ℕ) : List Term :=
  (seq 1 5).flatMap fun n => (seq 2 (110/n)).map (negLossTerm j scale n)

def lhs : List Term := tau 6 ++ negLoss 0 1
def rhs : List Term := tau 6 ++ negLoss 1 2

/-- The reduced fractions are the exact tilt coefficient at the printed
lower endpoint R, then its product with the exclusion multiplier. -/
def posTail : List Term :=
  [⟨false, 40123460127608610571, 576716800000000000000, -23502000, 2⟩,
   ⟨true, 37944810708914930359, 10485760000000000000, -70506000, 6⟩]

def mid : List Term := tau 6 ++ posTail.map flipTerm

private theorem sum_range_list (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, sum_range_succ, ih]

private theorem sum_seq (l h : ℕ) (f : ℕ → ℝ) :
    ((seq l h).map f).sum = ∑ i ∈ Icc l h, f i := by
  have he : Icc l h = Ico l (h+1) := by
    ext i
    simp
  rw [he,sum_Ico_eq_sum_range,seq,List.map_map,sum_range_list]
  rfl

private theorem total_join (L R : List Term) (v : ℝ) :
    total (L ++ R) v = total L v + total R v := by
  simp [total]

private theorem total_blocks (I : List ℕ) (f : ℕ → List Term) (v : ℝ) :
    total (I.flatMap f) v = (I.map (fun i => total (f i) v)).sum := by
  induction I with
  | nil => simp [total]
  | cons n I ih => simp [total_join, ih]

private theorem total_flip (L : List Term) (v : ℝ) :
    total (L.map flipTerm) v = -total L v := by
  have hf (t : Term) : (flipTerm t).eval v = -t.eval v := by
    cases t with
    | mk neg num den z k => cases neg <;> simp [flipTerm,Term.eval,Term.mag]
  induction L with
  | nil => simp [total]
  | cons t L ih =>
    change total ([flipTerm t] ++ L.map flipTerm) v = -total ([t] ++ L) v
    rw [total_join,total_join,ih]
    simp [total,hf,add_comm]

private theorem signed_mag (n a d k : ℕ) (z : ℤ) (v : ℝ) :
    Term.eval ⟨n%2 != 0,a,d,z,k⟩ v =
      (((-1:ℝ)^n)*a/d)*exp (val z - k*v) := by
  simp only [neg_one_pow_eq_ite, Nat.even_iff]
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [Term.eval,Term.mag,h]
  ring

theorem total_tau (n : ℕ) (v : ℝ) : total (tau n) v = Tay n v := by
  rw [tau,total,List.map_map,sum_range_list,Tay]
  refine sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply,tayTerm,signed_mag]
  push_cast
  rw [mul_one]
  congr 2
  unfold val Q
  push_cast
  ring

theorem total_minusTau (n : ℕ) (v : ℝ) : total (minusTau n) v = -Tay n v := by
  rw [minusTau,total_flip,total_tau]

private theorem negLossTerm_eval (j : Fin 3) (a n m : ℕ) (v : ℝ) :
    (negLossTerm j.val a n m).eval v =
    -(a:ℝ)*(((-1:ℝ)^(n+1) / (n.factorial:ℝ)) *
      exp ((n:ℝ)*(-2.754+rowT 0 j-(if m = 2 then rowEta 0 j else 0))+
        ((n*m:ℕ):ℝ)*(-rowD 0 j-v))) := by
  rw [negLossTerm,signed_mag]
  have he : val (-((rateUnits j.val n m):ℤ)) - ((n*m:ℕ):ℝ)*v =
      (n:ℝ)*(-2.754+rowT 0 j-(if m = 2 then rowEta 0 j else 0))+
        ((n*m:ℕ):ℝ)*(-rowD 0 j-v) := by
    fin_cases j <;> by_cases h : m = 2 <;>
      norm_num [val,Q,rateUnits,rowT,rowD,rowEta,h] <;> ring
  rw [he,pow_succ]
  ring

private theorem total_negLoss (j : Fin 3) (a : ℕ) (v : ℝ) :
    total (negLoss j.val a) v = -(a:ℝ)*lossSum j v := by
  rw [negLoss,total_blocks,sum_seq,lossSum,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [total,List.map_map,sum_seq,mul_sum]
  exact sum_congr rfl fun m _ => negLossTerm_eval j a n m v

theorem total_lhs (v : ℝ) : total lhs v = Tay 6 v - lossSum 0 v := by
  change total (tau 6 ++ negLoss (0:Fin 3).val 1) v = _
  rw [total_join,total_tau,total_negLoss]
  push_cast
  ring

theorem total_rhs (v : ℝ) : total rhs v = Tay 6 v - 2*lossSum 1 v := by
  change total (tau 6 ++ negLoss (1:Fin 3).val 2) v = _
  rw [total_join,total_tau,total_negLoss]
  push_cast
  ring

theorem total_posTail (v : ℝ) : total posTail v =
    squareCredit 0.051671914
      (exp (-2*(1.1751+v)) * (1-(11495/221)*exp (-4*(1.1751+v)))) := by
  have h (a b t : ℝ) : exp a * (1-t*exp b) = exp a - t*exp (a+b) := by
    rw [exp_add]; ring
  rw [h]
  norm_num [total,posTail,Term.eval,Term.mag,val,Q,squareCredit]
  ring_nf

theorem total_mid (v : ℝ) : total mid v =
    Tay 6 v - squareCredit 0.051671914
      (exp (-2*(1.1751+v)) * (1-(11495/221)*exp (-4*(1.1751+v)))) := by
  rw [mid,total_join,total_tau,total_flip,total_posTail,← sub_eq_add_neg]

/-- Finite support sizes for the four analytic products. -/
theorem list_lengths : lhs.length = 252 ∧ rhs.length = 252 ∧ mid.length = 9 ∧
    posTail.length = 2 ∧ (tau 60).length = 61 ∧ (minusTau 6).length = 7 := by
  decide +kernel

#print axioms list_lengths
#print axioms total_tau
#print axioms total_minusTau
#print axioms total_lhs
#print axioms total_rhs
#print axioms total_posTail
#print axioms total_mid
end WittABC.Project11.Laurent
