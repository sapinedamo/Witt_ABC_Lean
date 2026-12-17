import WittABC.H16.PrimitivePowers

/-! Combine the three factorizations, the linear factors and the
two signed values. This step takes place entirely in the integers. -/
namespace WittABC.H16
open Finset
set_option maxHeartbeats 2500000
variable {E : ℕ} [NeZero E] {p s : ℕ} {v : Slot E → ℤ}

def assemble (w : Fin 3 → Fin E → ℤ) (u : Fin 3 → ℤ) (r t : ℤ) : Slot E → ℤ
  | .inl (i,j) => if j = 0 then u i else w i j
  | .inr i => ![r,t] i

theorem assembled (w : Fin 3 → Fin E → ℤ) (u : Fin 3 → ℤ) (r t : ℤ) (i : Fin 3) :
    entry (assemble w u r t) i = high (w i)*u i := by
  rw [entry_eq]
  have h : high (row (assemble w u r t) i) = high (w i) := by
    apply prod_congr rfl
    intro j hj
    simp [row,assemble,(mem_erase.mp hj).1]
  rw [h]
  simp [row,assemble]

theorem valueRepair (hp : p.Prime) (hs : 0 < s) (hv : Valid v) :
    let M := (p:ℤ)^s
    let R := (3*M)^((E^2+1)^3)
    ∃ v' : Slot E → ℤ, Valid v' ∧ (∀ i, v' i ≡ v i [ZMOD M]) ∧
      ∀ i, |v' i| ≤ R^16 := by
  intro M R
  obtain ⟨w,u,hw,hu,bw,bh,⟨h0,h1,h2⟩,⟨b0,b1,b2⟩,he,hcop⟩ := lowRepair hp hs hv
  let A (i : Fin 3) := high (w i) * u i
  have hA (i : Fin 3) : A i ≡ entry v i [ZMOD M] := by
    rw [entry_eq]
    exact (highCongr _ _ _ (hw i)).mul (hu i)
  have hbez : A 0 * v (.inr 0) + A 1 * v (.inr 1) ≡ 1 [ZMOD M] := by
    rw [← hv.2.2]
    exact ((hA 0).mul (Int.ModEq.refl _)).add ((hA 1).mul (Int.ModEq.refl _))
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hm : 0 < M := by unfold M; positivity
  have hr : 3*M ≤ R := by
    unfold R
    exact le_self_pow₀ (by omega) (by positivity)
  have hm' : M ≤ R := by omega
  have h3 : 3 ≤ R := by omega
  have hr₁ : 1 ≤ R := by omega
  have hn : A 1 < 0 := mul_neg_of_pos_of_neg (bh 1).1 h1
  have hp₀ : 0 < A 0 := mul_pos (bh 0).1 h0
  obtain ⟨r,t,hrr,htt,hb,br,bt⟩ := bezoutLift hm hn hcop hbez
  have ux : u 0 ≤ R^5 := by
    calc
      _ ≤ _ := b0
      _ ≤ R*(R*R*(R*R)) := by
        have hpos1 := (bh 1).1
        have hpos2 := (bh 2).1
        gcongr <;> first | exact (bh 1).2 | exact (bh 2).2
      _ = _ := by ring
  have ax : |A 0| ≤ R^6 := by
    rw [abs_of_pos hp₀,pow_succ',show A 0 = high (w 0)*u 0 from rfl]
    exact mul_le_mul (bh 0).2 ux h0.le (by omega)
  have uy : |u 1| ≤ R^6 := b1.trans ((le_abs_self _).trans ax)
  have ay : |A 1| ≤ R^7 := by
    unfold A
    rw [abs_mul,abs_of_pos (bh 1).1,pow_succ']
    exact mul_le_mul (bh 1).2 uy (abs_nonneg _) (by omega)
  have br' : |r| ≤ R^9 := by
    exact br.trans (by rw [show R^9 = R*(R*R^7) by ring]; gcongr)
  have bt' : |t| ≤ R^16 := by
    calc
      _ ≤ _ := bt
      _ ≤ 1+R^6*R^9 := by gcongr
      _ ≤ _ := by
        have h₁ := one_le_pow₀ (n:=15) hr₁
        linarith only [h₁,mul_le_mul_of_nonneg_right h3 (show 0 ≤ R^15 by positivity)]
  refine ⟨assemble w u r t,?_,?_,?_⟩
  · unfold Valid
    simp only [assembled]
    refine ⟨?_,he,hb⟩
    intro i
    fin_cases i
    · exact hp₀.ne'
    · exact hn.ne
    · exact (mul_pos (bh 2).1 h2).ne'
  · rintro (⟨i,j⟩|i)
    · by_cases hj : j=0
      · subst j
        simpa [assemble,row] using hu i
      · simpa [assemble,row,hj] using hw i j
    · fin_cases i
      · exact hrr
      · exact htt
  · have hR : R ≤ R^16 := le_self_pow₀ hr₁ (by decide)
    rintro (⟨i,j⟩|i)
    · by_cases hj : j=0
      · subst j
        simp only [assemble,ite_true]
        fin_cases i
        · exact (abs_of_pos h0).le.trans (ux.trans (pow_le_pow_right₀ hr₁ (by decide)))
        · exact uy.trans (pow_le_pow_right₀ hr₁ (by decide))
        · exact (abs_of_pos h2).le.trans (b2.trans hR)
      · simpa [assemble,hj] using (bw i j).trans hR
    · fin_cases i
      · exact br'.trans (pow_le_pow_right₀ hr₁ (by decide))
      · exact bt'

#print axioms assembled
#print axioms valueRepair
end WittABC.H16