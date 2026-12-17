import WittABC.H16.PrimitiveLift

/-! The two linear repairs at a replacement label. Shifting by a multiple
of M times the second coefficient preserves both residue classes. -/
namespace WittABC.H16
set_option maxHeartbeats 2000000
variable {a b c u v x y z M : ℤ} {p s : ℕ}

theorem adjust (hc : IsCoprime a b) (h : a*u + b*v ≡ c [ZMOD M]) :
    ∃ x : ℤ, ∀ z, z ≡ x [ZMOD M*b] →
      z ≡ u [ZMOD M] ∧ ∃ y, y ≡ v [ZMOD M] ∧ a*z + b*y = c := by
  obtain ⟨r,t,hr⟩ := hc
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  refine ⟨u + M*k*r, fun z hz => ?_⟩
  obtain ⟨l,hl⟩ := Int.modEq_iff_dvd.mp hz.symm
  refine ⟨Int.modEq_iff_dvd.mpr ⟨-(k*r+b*l),by linear_combination -hl⟩,
    v + M*k*t - M*a*l,Int.modEq_iff_dvd.mpr ⟨a*l-k*t,by ring⟩,?_⟩
  linear_combination a * hl + M*k * hr - hk

theorem bezoutLift (hM : 0 < M) (hb : b < 0)
    (hc : IsCoprime a b) (h : a*u + b*v ≡ 1 [ZMOD M]) :
    ∃ x y, x ≡ u [ZMOD M] ∧ y ≡ v [ZMOD M] ∧ a*x + b*y = 1 ∧
      |x| ≤ 3*(M*|b|) ∧ |y| ≤ 1 + |a| * |x| := by
  obtain ⟨x,hx⟩ := adjust hc h
  have hp : 0 < -b := by omega
  obtain ⟨z,hz,hl,hu⟩ := rep x (mul_pos hM hp)
  rw [mul_neg] at hz
  have hz' : z ≡ x [ZMOD M*b] := by simpa [Int.modEq_iff_dvd] using hz
  obtain ⟨hz₁,y,hy,he⟩ := hx z hz'
  refine ⟨z,y,hz₁,hy,he,?_,?_⟩
  · rw [abs_of_neg hb,abs_of_pos ((mul_pos hM hp).trans hl)]
    exact hu
  · have h₀ : 1 ≤ |b| := by rw [abs_of_neg hb]; omega
    calc
      _ ≤ |b| * |y| := le_mul_of_one_le_left (abs_nonneg _) h₀
      _ = |1-a*z| := by rw [← abs_mul,show b*y=1-a*z by linarith]
      _ ≤ _ := by simpa [abs_mul] using abs_sub 1 (a*z)

theorem sumLift (hp : p.Prime) (hs : 0 < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : IsCoprime a b) (hfc : IsCoprime (a*b) c)
    (hu : (p:ℤ) ∣ c → IsCoprime u (p:ℤ))
    (h : a*u + b*v ≡ c [ZMOD (p:ℤ)^s]) :
    ∃ x y, x ≡ u [ZMOD (p:ℤ)^s] ∧ y ≡ v [ZMOD (p:ℤ)^s] ∧
      a*x+b*y=c ∧ IsCoprime (a*x) (b*y) ∧ 0 < x ∧ y < 0 ∧
      x ≤ 3*((p:ℤ)^s*b*c) ∧ |y| ≤ a*x := by
  obtain ⟨x,hx⟩ := adjust hab h
  have hxp : (p:ℤ) ∣ c → IsCoprime x (p:ℤ) :=
    fun hpc => copCongr (hu hpc)
      (Int.ModEq.of_dvd (dvd_pow_self _ hs.ne') (hx x (Int.ModEq.refl _)).1)
  obtain ⟨z,hz,hzc,hlo,hhi⟩ := lifted hp hs hc hb hfc.of_mul_left_right hxp
  obtain ⟨hz₁,y,hy,he⟩ := hx z hz
  have hz' : 0 < z := hc.trans hlo
  have hcc := hfc.of_mul_left_left.mul_left hzc
  rw [← he,show a*z+b*y=b*y+(a*z)*1 by ring] at hcc
  have hz₂ := le_mul_of_one_le_left hz'.le (show 1 ≤ a by omega)
  have hy' : y < 0 := by by_contra! hn; linarith [mul_nonneg hb.le hn]
  refine ⟨z,y,hz₁,hy,he,hcc.of_add_mul_left_right,hz',hy',hhi,?_⟩
  rw [abs_of_neg hy']
  linarith [le_mul_of_one_le_left (neg_nonneg.mpr hy'.le) (show 1 ≤ b by omega)]

#print axioms adjust
#print axioms bezoutLift
#print axioms sumLift
end WittABC.H16