import WittABC.Transport.Rows

/-! Transport §14. Exact infimum in the continuous relaxation. -/
noncomputable section
namespace WittABC.Transport
open Real Set Filter Topology

def relaxed (γ v α a : ℝ) : Prop :=
  ∃ u l μ χ B τ θ : ℝ, 0 < u ∧ 0 < l ∧ 0 < μ ∧ 0 < χ ∧ 0 < B ∧
    0 < τ ∧ τ < 1/γ ∧ 0 < θ ∧ θ < 1 ∧
    μ < (1-θ)*(1-γ*τ)*χ ∧
    γ*χ*v/(l*τ^2*B) < u/(4*(u+1))*μ-(u+l)/4 ∧ α*χ*B < a

set_option maxHeartbeats 1200000

theorem relaxed_lower {γ v α a : ℝ} (hg : 0 < γ) (hv : 0 < v) (ha : 0 < α)
    (h : relaxed γ v α a) : 256 * α * γ^3 * v < a := by
  obtain ⟨u,l,μ,χ,B,τ,θ,hu,hl,hm,hc,hb,ht,hg',hd,_,h1,h2,h3⟩ := h
  have ht' : 0 < 1 - γ * τ := by linarith [(lt_div_iff₀ hg).mp hg']
  have hm' : μ < (1-γ*τ)*χ := h1.trans (by
    rw [mul_assoc]
    exact mul_lt_of_lt_one_left (by positivity) (by linarith))
  have hχ : 4 * γ * τ * μ < χ := calc
    _ < 4 * γ * τ * ((1-γ*τ)*χ) := by gcongr
    _ ≤ χ := by
      have hsq := mul_nonneg (sq_nonneg (1 - 2*γ*τ)) hc.le
      linarith
  have hr : u/(4*(u+1)) < 1/4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hh : γ*χ*v/(l*τ^2*B) < (μ-l)/4 := by
    linarith [mul_lt_mul_of_pos_right hr hm]
  have hB : 16*γ*χ*v < μ^2 * (τ^2*B) := by
    have hmul := (div_lt_iff₀ (by positivity)).mp hh
    linarith [mul_nonneg (sq_nonneg (μ-2*l)) (show 0 ≤ τ^2*B by positivity)]
  apply lt_trans _ h3
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ μ^2 * τ^2 by positivity)
  have k := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hχ (by positivity) (by decide : 2 ≠ 0))
    (show 0 < 16*α*γ*v by positivity)
  linarith [mul_lt_mul_of_pos_left hB (show 0 < α*χ by positivity)]

/-- The paper's positive slack q = 1/j may in fact be any real in (0,1). -/
def approach (γ v α q : ℝ) := 256*α*γ^3*v * (1+q)^7/(1-q)^2

theorem relaxed_witness {γ v α q : ℝ} (hg : 0 < γ) (hv : 0 < v) (ha : 0 < α)
    (hq : 0 < q) (hq' : q < 1) : relaxed γ v α (approach γ v α q) := by
  have hq1 : 0 < 1-q := by linarith
  refine ⟨1/q, 1/q^2, 2*(1+q)^2/q^2, 4*(1+q)^3/((1-q)*q^2),
    64*γ^3*v*(1+q)^3*q^2/(1-q), 1/(2*γ), q, by positivity, by positivity,
    by positivity, by positivity, by positivity, by positivity,
    by gcongr; linarith, hq, hq', ?_, ?_, ?_⟩
  · have H : 0 < 2 * (1+q)^2 * q := by positivity
    field_simp
    nlinarith [sq_nonneg q, pow_pos hq 3]
  · have h : 0 < 1/q+1 := by positivity
    field_simp
    nlinarith [pow_pos hq 3, pow_pos hq 4]
  · unfold approach
    field_simp
    nlinarith


theorem relaxed_infimum {γ v α : ℝ} (hg : 0 < γ) (hv : 0 < v) (ha : 0 < α) :
    IsGLB {a : ℝ | relaxed γ v α a} (256 * α * γ^3 * v) := by
  refine ⟨fun a h => (relaxed_lower hg hv ha h).le, ?_⟩
  intro b hb
  by_contra! h
  have hc : ContinuousAt (approach γ v α) 0 := by
    unfold approach
    fun_prop (disch := norm_num)
  have hz : approach γ v α 0 < b := by simpa [approach] using h
  have he : ∀ᶠ q in 𝓝[>] (0:ℝ), approach γ v α q < b :=
    (hc.eventually (gt_mem_nhds hz)).filter_mono nhdsWithin_le_nhds
  have hs : ∀ᶠ q in 𝓝[>] (0:ℝ), q < 1 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1) : ∀ᶠ q in 𝓝 (0:ℝ), q < 1).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ q in 𝓝[>] (0:ℝ), 0 < q := self_mem_nhdsWithin
  obtain ⟨q, hq, hq', hq''⟩ := (hp.and (hs.and he)).exists
  exact hq''.not_ge (hb (relaxed_witness hg hv ha hq hq'))

theorem regime_II_infimum :
    IsGLB {a : ℝ | relaxed 1.57 1.16 1.0275 a} 1180.8065194752 := by
  convert relaxed_infimum (by norm_num : (0:ℝ) < 1.57)
    (by norm_num : (0:ℝ) < 1.16) (by norm_num : (0:ℝ) < 1.0275) using 1
  norm_num

/-- The first grid point passing the 6% test in the CUDA exploration.
Both inequalities are checked by reduction in Lean. -/
theorem approach_crossing :
    53 * 154^5 * 153^2 < (50:ℕ) * 155^7 ∧ 50 * 156^7 < (53:ℕ) * 155^5 * 154^2 := by
  decide

end WittABC.Transport
