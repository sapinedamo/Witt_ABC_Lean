import WittABC.H16.PrimitiveLinear
import WittABC.H16.PrimitiveHigh
import Mathlib.Tactic.FinCases

/-! Transport 6.1. Exact repair of all factor values before choosing
their zeroth digits. All sizes in this module are integer inequalities. -/
namespace WittABC.H16
set_option maxHeartbeats 3000000
variable {E : ℕ} [NeZero E] {p s : ℕ} {v : Slot E → ℤ}

theorem modEntry {M Y : ℤ} {i : Fin 3} {w : Fin E → ℤ}
    (h : Block v i M Y w) :
    high w * row v i 0 ≡ entry v i [ZMOD M] := by
  rw [entry_eq]
  exact (highCongr _ _ _ h.congr).mul (Int.ModEq.refl _)

theorem divEntry {Y : ℤ} {i : Fin 3} {w : Fin E → ℤ} (hs : 0 < s)
    (h : Block v i ((p:ℤ)^s) Y w) (h₀ : (p:ℤ) ∣ high w) :
    (p:ℤ) ∣ entry v i :=
  dvdCongr (dvd_mul_of_dvd_left h₀ _) (Int.ModEq.of_dvd (dvd_pow_self _ hs.ne') (modEntry h))

theorem grow {M Y : ℤ} {i : Fin 3} {w : Fin E → ℤ}
    (h : Block v i M Y w) (hm : 0 < M) (hy : 0 < Y) :
    3*(M*(Y*high w)) ≤ (3*(M*Y))^(E^2+1) := by
  rw [pow_succ]
  exact le_trans (le_of_eq (by ring : 3*(M*(Y*high w)) = high w*(3*(M*Y))))
    (mul_le_mul_of_nonneg_right h.upper (by positivity))

theorem auxPrime (hp : p.Prime) {a b : ℤ} (h : (p:ℤ) ∣ a*b) :
    (p:ℤ) ∣ a ∨ (p:ℤ) ∣ b :=
  (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h

theorem lowRepair (hp : p.Prime) (hs : 0 < s) (hv : Valid v) :
    let M := (p:ℤ)^s
    let R := (3*M)^((E^2+1)^3)
    ∃ (w : Fin 3 → Fin E → ℤ) (u : Fin 3 → ℤ),
      (∀ i j, w i j ≡ row v i j [ZMOD M]) ∧
      (∀ i, u i ≡ row v i 0 [ZMOD M]) ∧
      (∀ i j, |w i j| ≤ R) ∧
      (∀ i, 0 < high (w i) ∧ high (w i) ≤ R) ∧
      (0 < u 0 ∧ u 1 < 0 ∧ 0 < u 2) ∧
      (u 0 ≤ 3*(M*high (w 1)*(high (w 2)*u 2)) ∧
       |u 1| ≤ high (w 0)*u 0 ∧ u 2 ≤ R) ∧
      high (w 0)*u 0 + high (w 1)*u 1 = high (w 2)*u 2 ∧
      IsCoprime (high (w 0)*u 0) (high (w 1)*u 1) := by
  intro M R
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hm : 0 < M := by unfold M; positivity
  have h01 : IsCoprime (entry v 0) (entry v 1) :=
    ⟨v (.inr 0),v (.inr 1),by rw [mul_comm,mul_comm (v (.inr 1))]; exact hv.2.2⟩
  have h02 : IsCoprime (entry v 0) (entry v 2) := by
    rw [← hv.2.1]
    simpa [add_comm] using h01.add_mul_left_right 1
  have h12 : IsCoprime (entry v 1) (entry v 2) := by
    rw [← hv.2.1]
    simpa [add_comm] using h01.symm.add_mul_left_right 1
  obtain ⟨w₀,h₀⟩ := highLift v 0 hp hs (show (0:ℤ)<1 by decide)
    (fun hd => h01.of_isCoprime_of_dvd_right (dvd_trans hd (one_dvd _)))
  have e₀ := highPos h₀.pos
  obtain ⟨w₁,h₁⟩ := highLift v 1 hp hs e₀
    (fun hd => h01.symm.of_isCoprime_of_dvd_right (divEntry hs h₀ hd))
  have e₁ := highPos h₁.pos
  have h₂p (h : (p:ℤ) ∣ high w₀ * high w₁) : IsCoprime (entry v 2) (p:ℤ) := by
    rcases auxPrime hp h with hh|hh
    · exact h02.symm.of_isCoprime_of_dvd_right (divEntry hs h₀ hh)
    · exact h12.symm.of_isCoprime_of_dvd_right (divEntry hs h₁ hh)
  obtain ⟨w₂,h₂⟩ := highLift v 2 hp hs (mul_pos e₀ e₁) h₂p
  have e₂ := highPos h₂.pos
  have dp (i : Fin 3) : row v i 0 ∣ entry v i := by rw [entry_eq]; exact dvd_mul_left _ _
  obtain ⟨z,hz,hzc,hlz,huz⟩ := lifted hp hs (mul_pos e₀ e₁)
    (show (0:ℤ)<1 by decide) isCoprime_one_left
    (fun hd => (h₂p hd).of_isCoprime_of_dvd_left (dp 2))
  rw [mul_one] at hz huz
  have ez := (mul_pos e₀ e₁).trans hlz
  have hcc := ((Int.ModEq.refl (high w₂)).mul hz).trans (modEntry h₂)
  have hlin := (modEntry h₀).add (modEntry h₁)
  rw [hv.2.1] at hlin
  obtain ⟨x,y,hx,hy,he,hcop,ex,ey,hux,huy⟩ :=
    sumLift hp hs e₀ e₁ (mul_pos e₂ ez) h₁.cop.symm (h₂.cop.mul_left hzc).symm
      (fun hd => (h02.of_isCoprime_of_dvd_right (dvdCongr hd
        (Int.ModEq.of_dvd (dvd_pow_self _ hs.ne') hcc))).of_isCoprime_of_dvd_left (dp 0))
      (hlin.trans hcc.symm)
  have h₀' : 3*(M*high w₀) ≤ (3*M)^(E^2+1) := by
    simpa only [one_mul,mul_one] using grow h₀ hm (by decide)
  have h₁' := grow h₁ hm e₀
  have h₂' := grow h₂ hm (mul_pos e₀ e₁)
  let D := E^2+1
  have hR : 3*(M*(high w₀ * high w₁ * high w₂)) ≤ R := by
    change _ ≤ (3*M)^(D^3)
    rw [show D^3=D*D*D by ring, pow_mul,pow_mul]
    exact h₂'.trans (pow_le_pow_left₀ (by positivity)
      (h₁'.trans (pow_le_pow_left₀ (by positivity) h₀' _)) _)
  have hR₂ : 3*(M*(high w₀ * high w₁)) ≤ R := by
    apply le_trans _ hR
    gcongr 3 * (M * ?_)
    exact le_mul_of_one_le_right (by positivity) (by omega)
  have hR₁ : 3*(M*high w₀) ≤ R := by
    apply le_trans _ hR₂
    gcongr 3 * (M * ?_)
    exact le_mul_of_one_le_right e₀.le (by omega)
  have hR₀ : 3*(M*1) ≤ R := by
    apply le_trans _ hR₁
    gcongr 3 * (M * ?_)
    omega
  refine ⟨![w₀,w₁,w₂],![x,y,z],?_,?_,?_,?_,⟨ex,ey,ez⟩,
    ⟨hux,huy,huz.trans hR₂⟩,he,hcop⟩
  · intro i j
    fin_cases i
    · exact h₀.congr j
    · exact h₁.congr j
    · exact h₂.congr j
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  · intro i j
    fin_cases i
    · exact (abs_of_pos (h₀.pos j)).le.trans ((h₀.bound j).trans hR₀)
    · exact (abs_of_pos (h₁.pos j)).le.trans ((h₁.bound j).trans hR₁)
    · exact (abs_of_pos (h₂.pos j)).le.trans ((h₂.bound j).trans hR₂)
  · intro i
    fin_cases i
    · exact ⟨e₀,(Int.le_of_dvd (by positivity) (dvd_mul_of_dvd_right
        (dvd_mul_left (high w₀) M) 3)).trans hR₁⟩
    · exact ⟨e₁,(Int.le_of_dvd (by positivity) (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_right (dvd_mul_left (high w₁) (high w₀)) M) 3)).trans hR₂⟩
    · exact ⟨e₂,(Int.le_of_dvd (by positivity) (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_right (dvd_mul_left (high w₂) (high w₀*high w₁)) M) 3)).trans hR⟩

#print axioms modEntry
#print axioms divEntry
#print axioms grow
#print axioms auxPrime
#print axioms lowRepair
end WittABC.H16