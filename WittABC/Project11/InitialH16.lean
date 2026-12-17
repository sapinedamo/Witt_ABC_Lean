import WittABC.Project11.IndependentFactor
import WittABC.Project11.CreditH16

/-!
# Height H16, from the cyclic product to the Project 11 local input

The changes of coordinates below use the actual three Project 11 matrices.
The slot correspondence between the two libraries is a renaming on
polynomials and `W.ofFull` on Witt vectors. It preserves the base slot and
the order inequalities, with the normalization by `p^m` made explicit.
-/

noncomputable section
open MvPolynomial
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.XNeZeroWeightTheory
open ArithmeticProofFramework.ResidueGeometry Arithmetic.WittCoordinateVanishing
namespace WittABC.Project11
namespace InitialH16
open IndependentFactor WittABC.Height

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def charts (p s : ℕ) [Fact p.Prime] (K : Type) [Field K] : Fin 3 → Generic.MatW p s K :=
  matrixInProof_227 (W p s K)

variable {p s m : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def key (m : ℕ) (k : Fin 2 × Fin (m+1)) : elimInr (depInProof 2 (m+1)) :=
  ⟨(k.1, k.2.val), k.2.isLt⟩

private theorem key_injective : Function.Injective (key m) := by
  intro a b h
  have hv := congrArg (fun i : elimInr (depInProof 2 (m+1)) => i.1) h
  have hf := congrArg Prod.fst hv
  have hs := congrArg Prod.snd hv
  exact Prod.ext hf (Fin.ext hs)

private theorem ev_rename {S : Type} [CommRing S] [Algebra K S]
    (z : Fin 2 → WittVector p S) (F : WP (Fin 2) (m+1) K) :
    ev K _ z (rename (key m) F) = waeval (fun i => W.ofFull (z i)) F := by
  suffices h : (ev K _ z).comp (rename (key m)) =
      waeval (s := m+1) (R := K) (fun i => W.ofFull (z i)) from DFunLike.congr_fun h F
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, rename_X, ev, aeval_X, waeval_X, W.slot_ofFull]
  rfl

private theorem chart_change {S : Type} [CommRing S] [Algebra K S]
    (v : Fin 3) (a b : WittVector p S) :
    ((charts p (m+1) K v).map (W.map (algebraMap K S))).mulVec
        ![W.ofFull a, W.ofFull b] =
      fun i => W.ofFull (s := m+1) (chart v a b i) := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [charts, matrixInProof_227, chart, Matrix.mulVec, dotProduct,
      Matrix.one_apply, sub_eq_add_neg]

private theorem pure_power_eval (v : Fin 3) (e : ℕ) (F : WP (Fin 2) (m+1) K) :
    ev K _ (ordinarySig p K m v e) (rename (key m) F) =
    waeval ![W.ofFull (col p K m 1), W.ofFull (col p K m 0)]
      (powX p e (pull (charts p (m+1) K v) F)) := by
  rw [ev_rename, waeval_powX, waeval_pull]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← map_pow]
  rw [chart_change]
  rfl

omit [Fact p.Prime] in
private theorem base_power [NeZero s] {g : ℕ} {d : ℝ} {F : WP (Fin 2) s K}
    (hg : (g : ℝ) ≤ d) (h : Low xBase d F) : X (0,0) ^ g ∣ F := by
  have h' : ∀ a ∈ F.support, ∀ _ : Unit, g ≤ a (0,0) := by
    intro a ha _
    have hl := hg.trans (h a ha)
    rw [Finsupp.weight_eq_sum] at hl
    simpa [xBase, nsmul_eq_mul] using hl
  have heq := prod_mul_divAxes (v := fun _ : Unit => ((0,0) : Fin 2 × Fin s))
    (b := fun _ => g) (fun _ _ _ => Subsingleton.elim _ _) h'
  refine ⟨divAxes F (fun _ : Unit => ((0,0) : Fin 2 × Fin s)) (fun _ => g), ?_⟩
  simpa using heq.symm

private theorem power_order (v : Fin 3) (e g : ℕ) (F : WP (Fin 2) (m+1) K) {d : ℝ}
    (hg : (g : ℝ) ≤ d) (h : Low xBase d (powX p e (pull (charts p (m+1) K v) F))) :
    X (succPos m) ^ g ∣ ev K _ (ordinarySig p K m v e) (rename (key m) F) := by
  rw [pure_power_eval]
  have hd := map_dvd (waeval ![W.ofFull (col p K m 1), W.ofFull (col p K m 0)])
    (base_power hg h)
  rw [map_pow, waeval_X] at hd
  have hz : (col p K m 1).coeff 0 = X (succPos m) :=
    col_coeff 1 0 (Nat.zero_lt_succ m)
  rw [← hz]
  exact hd

private theorem swap_eval (F : WP (Fin 2) s K) :
    waeval (p := p) ![wx 1, wx 0] (pull (charts p s K 1) F) = F := by
  rw [waeval_pull]
  have ht : ((charts p s K 1).map (W.map (algebraMap K (WP (Fin 2) s K)))).mulVec
      ![wx 1, wx 0] = wx := by
    funext i
    fin_cases i <;> simp [charts, matrixInProof_227, Matrix.mulVec, dotProduct]
  rw [ht, waeval_wx]

private theorem directional (F : WP (Fin 2) s K) {d : ℝ}
    (h : ∀ v, Low (xWt p) d (pull (charts p s K v) F)) (j : Fin 2) :
    Low (scaledWt p (valuationLtOne_2 {j})) d F := by
  fin_cases j
  · have h₀ := h 0
    rw [show charts p s K 0 = 1 by rfl, pull_one] at h₀
    have heq : scaledWt p (valuationLtOne_2 {(0 : Fin 2)}) (s := s) = xWt p := by
      funext k
      simp [scaledWt, valuationLtOne_2, xWt]
    exact heq.symm ▸ h₀
  · rw [← swap_eval (p := p) F]
    apply Low.aeval (h 1)
    rintro ⟨i,k⟩
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one,
      Fin.zero_eta, slot_wx] <;> apply Low.X <;>
        simp [xWt, scaledWt, valuationLtOne_2, wt]

private theorem normalized (ω : Fin 2 → ℝ) (a : Fin 2 × Fin (m+1) →₀ ℕ) :
    asIdealEqP p ω (Finsupp.mapDomain (key m) a) =
      Finsupp.weight (scaledWt p ω) a / (p:ℝ)^m := by
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero
  rw [asIdealEqP, weight_mapDomain, div_eq_mul_inv, mul_comm, ← weight_smul]
  congr 2
  funext k
  change ω k.1 * ((p:ℝ)^(k.2.val+1) / (p:ℝ)^(m+1)) =
    ((p:ℝ)^m)⁻¹ * (ω k.1 * (p:ℝ)^k.2.val)
  rw [pow_succ, pow_succ]
  field_simp

private theorem normalize_total (F : WP (Fin 2) (m+1) K) {N : ℕ}
    (h : Homog (wt p) ((N*p^m:ℕ):ℝ) F) :
    rename (key m) F ∈ submoduleDep_2 p _ K 1 N := by
  classical
  intro b hb
  change b ∈ (rename (key m) F).support at hb
  rw [support_rename_of_injective (key_injective (m := m))] at hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  change asIdealEqP p 1 (Finsupp.mapDomain (key m) a) = N
  have heq : scaledWt p (1 : Fin 2 → ℝ) (s := m+1) = wt p := by
    funext k
    simp [scaledWt]
  rw [normalized, heq, h a ha, Nat.cast_mul, Nat.cast_pow]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr
    (Fact.out (p := p.Prime)).ne_zero))

private theorem normalize_caps (F : WP (Fin 2) (m+1) K) {N d : ℕ} {δ : ℝ}
    (hw : Homog (wt p) ((N*p^m:ℕ):ℝ) F)
    (hd : (((d+1)*p^m:ℕ):ℝ) ≤ δ)
    (h : ∀ v, Low (xWt p) δ (pull (charts p (m+1) K v) F)) (j : Fin 2) :
    rename (key m) F ∈ submoduleDep p _ K (valuationLtOne_2 {j}) ((N : ℝ) - d - 1) := by
  classical
  intro b hb
  change b ∈ (rename (key m) F).support at hb
  rw [support_rename_of_injective (key_injective (m := m))] at hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  change asIdealEqP p (valuationLtOne_2 {j}) (Finsupp.mapDomain (key m) a) ≤ (N : ℝ) - d - 1
  have heq : (wt p : Fin 2 × Fin (m+1) → ℝ) =
      scaledWt p (valuationLtOne_2 {j}) + scaledWt p (valuationLtOne_2 {Fin.rev j}) := by
    funext k
    obtain ⟨i,k⟩ := k
    fin_cases j <;> fin_cases i <;> simp [scaledWt, valuationLtOne_2]
  have ht := hw a ha
  rw [heq, weight_add, Nat.cast_mul, Nat.cast_pow] at ht
  have hl := hd.trans (directional F h (Fin.rev j) a ha)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow] at hl
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Fact.out (p := p.Prime)).pos
  rw [normalized, div_le_iff₀ (pow_pos hp _)]
  linarith only [ht, hl]

private theorem dir_rewrite (D s : ℕ) :
    (D:ℝ)*(1/2-1.074/(2*(Real.log s+2.754))) =
    (D:ℝ)/2 - 1.074 * WittABC.H16.bed s D := by
  unfold WittABC.H16.bed WittABC.H16.scale
  ring

private theorem pow_rewrite (e D s : ℕ) :
    ((e:ℝ)-1)*D*(1/2-1.2681443/(2*(Real.log s+2.754))) =
    ((e:ℝ)-1)*D/2 - (e*1.2681443-1.2681443)*WittABC.H16.bed s D := by
  unfold WittABC.H16.bed WittABC.H16.scale
  ring

/-- The actual cyclic products, with their stated H16 thresholds, suffice.
No independent factor or derivative condition is assumed on these products. -/
theorem sharpForms_of_initial [NeZero rowH16.s]
    (h : ∀ (p : ℕ) [Fact p.Prime], rowH16.r < p →
      factorialInProof_5 2 (rowH16.s - 1) rowH16.N < p →
      ∃ F, WittABC.H16.initial (charts p rowH16.s (PrimeFieldClosure p))
        (rowH16.N * p^(rowH16.s-1)) F) :
    SharpForms rowH16.r (rowH16.s-1) rowH16.d rowH16.N := by
  apply sharpForms_of_ordinary
  intro p inst hr hk
  have hform : ∀ s : ℕ, ∀ [NeZero s], s = rowH16.s →
      ∃ F, WittABC.H16.initial (charts p s (PrimeFieldClosure p))
        (rowH16.N * p^(rowH16.s-1)) F := by
    intro s _ he
    subst s
    exact h p hr hk
  have hs : rowH16.s-1+1 = rowH16.s := by decide
  obtain ⟨F,hF,hw,_,hd,ht⟩ := hform _ hs
  obtain ⟨_,_,_,hδ,hg⟩ := mesh_orders hr
  rw [dir_rewrite, ← show WittABC.H16.bed (rowH16.s-1+1) (rowH16.N*p^(rowH16.s-1)) =
    WittABC.H16.bed rowH16.s (rowH16.N*p^(rowH16.s-1)) by rw [hs]] at hδ
  refine ⟨rename (key (rowH16.s-1)) F, ?_, normalize_total F hw,
    normalize_caps F hw hδ hd, fun v e he _ => ?_⟩
  · exact fun hz => hF ((rename_eq_zero_iff_of_injective _ key_injective).mp hz)
  · have he' := hg e he
    rw [pow_rewrite, ← show WittABC.H16.bed (rowH16.s-1+1) (rowH16.N*p^(rowH16.s-1)) =
      WittABC.H16.bed rowH16.s (rowH16.N*p^(rowH16.s-1)) by rw [hs]] at he'
    exact power_order v e _ F he' (ht v e he)

/-- The missing signed dimension estimate, restricted to the fixed matrices and
the required primes. Everything following this input uses existing formal proofs. -/
theorem sharpForms_of_estimated [NeZero rowH16.s]
    (h : ∀ (p : ℕ) [Fact p.Prime], rowH16.r < p →
      factorialInProof_5 2 (rowH16.s - 1) rowH16.N < p →
      WittABC.H16.estimated (charts p rowH16.s (PrimeFieldClosure p))
        (rowH16.N * p^(rowH16.s-1))) :
    SharpForms rowH16.r (rowH16.s-1) rowH16.d rowH16.N := by
  apply sharpForms_of_initial
  intro p inst hr hk
  exact WittABC.H16.homogeneousH16 _ (by decide) credit_degree (h p hr hk)

#print axioms sharpForms_of_initial
#print axioms sharpForms_of_estimated

end InitialH16
end WittABC.Project11
