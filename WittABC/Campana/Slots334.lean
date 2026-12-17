import WittABC.Campana.Jets334

/-! Campana (16 December 2026), Lemma 3.3. The two low Witt slots are
computed using ghost component 1 over a torsion-free polynomial ring.
Reduction to characteristic p commutes with the Witt operations. -/
noncomputable section
namespace WittABC.Campana.OneRow
open ArithmeticProofFramework.ResidueGeometry
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem ghost_one (x : WittVector p R) :
    WittVector.ghostComponent 1 x = (p : R) * x.coeff 1 + x.coeff 0 ^ p := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_one]
  simp

private def reduceVar (S : Type) [CommRing S] : MvPolynomial S ℤ →+* S :=
  MvPolynomial.eval₂Hom (Int.castRingHom S) id

private theorem reduceSurj (S : Type) [CommRing S] :
    Function.Surjective (reduceVar S) := by
  intro x
  exact ⟨MvPolynomial.X x, by simp [reduceVar]⟩

private theorem mul_one_int [IsDomain R] [CharZero R] (a b : WittVector p R) :
    (a*b).coeff 1 = a.coeff 0 ^ p * b.coeff 1 + b.coeff 0 ^ p * a.coeff 1 +
        p * a.coeff 1 * b.coeff 1 := by
  have h := map_mul (WittVector.ghostComponent 1) a b
  rw [ghost_one, ghost_one, ghost_one, WittVector.mul_coeff_zero, mul_pow] at h
  have hp : (p:R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  apply mul_left_cancel₀ hp
  linear_combination h

theorem mul_one_char [CharP R p] (a b : WittVector p R) :
    (a*b).coeff 1 = a.coeff 0 ^ p * b.coeff 1 + b.coeff 0 ^ p * a.coeff 1 := by
  obtain ⟨x,rfl⟩ := WittVector.map_surjective _ (reduceSurj R) a
  obtain ⟨y,rfl⟩ := WittVector.map_surjective _ (reduceSurj R) b
  rw [← map_mul, WittVector.map_coeff, mul_one_int]
  simp

private theorem first_pow_dvd [CharP R p] (x y : WittVector p R) (n : ℕ) :
    x.coeff 0 ^ (p * (n-1)) ∣ (x^n*y).coeff 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, mul_one_char, Nat.succ_sub_one]
    apply Dvd.dvd.add
    · refine (pow_dvd_pow _ (show p*n ≤ p+p*(n-1) from ?_)).trans ?_
      · calc
          p*n ≤ p*(1+(n-1)) := Nat.mul_le_mul_left _ (by omega)
          _ = p+p*(n-1) := by rw [Nat.mul_add, Nat.mul_one]
      · rw [pow_add]
        exact mul_dvd_mul dvd_rfl ih
    · rw [WittVector.mul_coeff_zero]
      have h : (x^n).coeff 0 = x.coeff 0 ^ n := map_pow WittVector.constantCoeff x n
      rw [h, mul_pow, ← pow_mul, Nat.mul_comm n]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

omit [Fact p.Prime] in
private theorem carry_hom {T : Polynomial ℤ}
    (hT : (Polynomial.X+1)^p - Polynomial.X^p - 1 = Polynomial.C (p:ℤ)*T) :
    (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)^p -
      MvPolynomial.X 0^p - MvPolynomial.X 1^p = MvPolynomial.C (p:ℤ)*(T.homogenize p) := by
  have ht := congrArg (fun P : Polynomial ℤ => P.homogenize p) hT
  have h : ((Polynomial.X+1 : Polynomial ℤ)^p).homogenize p =
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)^p := by
    apply Polynomial.homogenize_eq_of_isHomogeneous
    · simpa only [one_mul] using
        ((MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2)).add (MvPolynomial.isHomogeneous_X ℤ 1)).pow p
    · simp
  rw [Polynomial.homogenize_sub, Polynomial.homogenize_sub, h, Polynomial.homogenize_X_pow le_rfl,
    Polynomial.homogenize_one, Polynomial.homogenize_C_mul, Nat.sub_self, pow_zero, mul_one] at ht
  exact ht

private theorem add_one_int [IsDomain R] [CharZero R] (a b : WittVector p R)
    {T : Polynomial ℤ}
    (hT : (Polynomial.X+1)^p - Polynomial.X^p - 1 = Polynomial.C (p:ℤ)*T) :
    (a+b).coeff 1 = a.coeff 1 + b.coeff 1 -
        MvPolynomial.aeval ![a.coeff 0,b.coeff 0] (T.homogenize p) := by
  have h := map_add (WittVector.ghostComponent 1) a b
  rw [ghost_one, ghost_one, ghost_one, WittVector.add_coeff_zero] at h
  have ht := congrArg (MvPolynomial.aeval ![a.coeff 0,b.coeff 0]) (carry_hom hT)
  simp at ht
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := R) |>.mpr (Fact.out : Nat.Prime p).ne_zero)
  linear_combination h - ht

/-- Base change of the integral carry. The target may have characteristic p. -/
theorem add_one_carry (K : Type) [CommRing K] [Algebra K R] (a b : WittVector p R)
    {T : Polynomial ℤ}
    (hT : (Polynomial.X+1)^p - Polynomial.X^p - 1 = Polynomial.C (p:ℤ)*T) :
    (a+b).coeff 1 = a.coeff 1 + b.coeff 1 -
        MvPolynomial.aeval ![a.coeff 0,b.coeff 0]
          ((T.map (Int.castRingHom K)).homogenize p) := by
  obtain ⟨x,rfl⟩ := WittVector.map_surjective _ (reduceSurj R) a
  obtain ⟨y,rfl⟩ := WittVector.map_surjective _ (reduceSurj R) b
  rw [← map_add, WittVector.map_coeff, add_one_int x y hT, map_sub, map_add,
    MvPolynomial.map_aeval, Polynomial.homogenize_map, MvPolynomial.aeval_eq_eval₂Hom,
    MvPolynomial.eval₂Hom_map_hom]
  have e : (reduceVar R).comp (algebraMap ℤ (MvPolynomial R ℤ)) =
      (algebraMap K R).comp (Int.castRingHom K) := Subsingleton.elim _ _
  have v : (fun i : Fin 2 => reduceVar R (![x.coeff 0,y.coeff 0] i)) =
      ![reduceVar R (x.coeff 0),reduceVar R (y.coeff 0)] := by
    funext i
    fin_cases i <;> rfl
  exact congrArg (fun z => reduceVar R (x.coeff 1) + reduceVar R (y.coeff 1) - z)
    (congrArg₂ (fun coeffMap vars => MvPolynomial.eval₂Hom coeffMap vars (T.homogenize p)) e v)

variable (m : Fin 3 → ℕ) (p : ℕ) [Fact p.Prime]
open MvPolynomial

theorem mono_zero (i : Fin 3) :
    (aeval (aevalIdentity p (fun _ : Slot m => 2) (PrimeFieldClosure p))
      (mono m i)).coeff 0 = base m p i := by
  change WittVector.constantCoeff (p := p) (R := RingAt m p) _ = _
  simp only [mono, map_prod, map_pow, aeval_X, base]
  refine Finset.prod_congr rfl fun j _ => ?_
  rfl

theorem base_dvd (i : Fin 3) (j : Fin (m i)) :
    (X (⟨(⟨i,j⟩,0),Nat.zero_lt_succ 1⟩ : elimInr (fun _ : Slot m => 2)) : RingAt m p) ^
      (m i + j.val) ∣ base m p i := by
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

theorem slotOne_dvd (i : Fin 3) (j : Fin (m i)) :
    (X (⟨(⟨i,j⟩,0),Nat.zero_lt_succ 1⟩ : elimInr (fun _ : Slot m => 2)) : RingAt m p) ^
      (p*(m i + j.val-1)) ∣ slotOne m p i := by
  unfold slotOne mono
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [map_pow, aeval_X]
  exact first_pow_dvd (aevalIdentity p (fun _ : Slot m => 2) (PrimeFieldClosure p) ⟨i,j⟩) _ _

def relVec := aeval (aevalIdentity p (fun _ : Slot m => 2) (PrimeFieldClosure p)) (relation m)

theorem rel_zero :
    (relVec m p).coeff 0 = base m p 0 + base m p 1 - base m p 2 := by
  unfold relVec relation
  rw [map_sub, map_add]
  erw [← WittVector.constantCoeff_apply, map_sub, map_add]
  simp only [WittVector.constantCoeff_apply, mono_zero]

theorem rel_one {T : Polynomial ℤ}
    (hT : (Polynomial.X+1)^p - Polynomial.X^p - 1 = Polynomial.C (p:ℤ)*T) :
    let c := T.map (Int.castRingHom (PrimeFieldClosure p))
    let carry := fun u v : RingAt m p => MvPolynomial.aeval ![u,v] (c.homogenize p)
    slotOne m p 0 + slotOne m p 1 - carry (base m p 0) (base m p 1) =
      slotOne m p 2 + (relVec m p).coeff 1 - carry (base m p 2) ((relVec m p).coeff 0) := by
  let f := aeval (aevalIdentity p (fun _ : Slot m => 2) (PrimeFieldClosure p))
    (R := ℤ)
  have h : f (mono m 0) + f (mono m 1) = f (mono m 2) + relVec m p := by
    dsimp only [f, relVec, relation]
    rw [map_sub, map_add, add_sub_cancel]
  have he := congrArg (fun z => z.coeff 1) h
  dsimp only [f] at he
  rw [add_one_carry (PrimeFieldClosure p) _ _ hT,
      add_one_carry (PrimeFieldClosure p) _ _ hT,
      mono_zero, mono_zero, mono_zero] at he
  exact he

#print axioms add_one_carry
#print axioms rel_one
#print axioms mul_one_char
#print axioms mono_zero
#print axioms base_dvd
#print axioms slotOne_dvd
#print axioms rel_zero
end WittABC.Campana.OneRow
