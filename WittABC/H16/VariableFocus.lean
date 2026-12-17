import WittABC.ABC.ArrayPrefixes

/-! List-dependent integral transport. The only entry comparison across
different lists is the congruence from a focus to its child. -/
noncomputable section
namespace WittABC.StackPrice
open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.HeightPrice (Menu)
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open WittABC.TensorTransfer
open WittABC.Transport (primePool marking steps marking_pos steps_pos primePool_card
  read_price prefix_contradiction clocks_at_height)
open NumberField Real
open scoped Classical

set_option maxHeartbeats 6000000

variable {O X L R C α δ D : Type} [CommRing O] {n N : ℕ}

variable [Fintype R] [Nonempty R] [Fintype C] [Nonempty C]
variable [Fintype D] [Nonempty D] [Fintype α] [Nonempty α] [Fintype δ] [Nonempty δ]
variable {m : D → α} {o : D → δ}
variable {S : L → Fin 3 → Matrix R C (𝓞 ℚ)}
variable {s Λ H T old : ℝ}
local notation "up" => algebraMap (𝓞 ℚ) ℚ

/-- Restrict a decoder to the slots that actually occur. Repeated labels
are allowed. Equality of slot indices suffices for the retrieval clause. -/
def ResidueData.visible {P : ColdPrice ℚ} {r : Design}
    {A : Fin N → Fin n → Matrix D D ℤ} {σ : Fin N → L} {i : Fin N}
    (d : ResidueData P r s Λ m o A S σ i) :
    ResidueData P r s Λ m o A (S ∘ σ) id i := by
  let := d.field
  let := d.fB
  let := d.nB
  let := d.fV
  let := d.fI
  let := d.fE
  refine {
    k := d.k, field := d.field, B := d.B, V := d.V, I := d.I, E := d.E
    fB := d.fB, nB := d.nB, fV := d.fV, fI := d.fI, fE := d.fE
    rate := d.rate, positive := d.positive, cap := d.cap
    q := d.q, surj := d.surj, proj := d.proj, F := d.F ∘ σ
    sectionF := fun j => d.sectionF (σ j), decode := ?_
    lower := d.lower, volume := d.volume, card := d.card, cost := d.cost
    saving := d.saving, left := d.left, right := d.right, product := d.product
    input := d.input, hub := d.hub, sectionIn := d.sectionIn, sectionHub := d.sectionHub
    chain := d.chain, splitChain := d.splitChain
    W := d.W, widthBudget := d.widthBudget, sizeBudget := d.sizeBudget
    recovered := d.recovered, costs := d.costs }
  intro target mask
  obtain ⟨dec,hdec⟩ := d.decode (σ target) mask
  refine ⟨dec,?_⟩
  intro j Q J hJ hQ
  obtain ⟨ha,hb⟩ := hdec (σ j) Q J hJ hQ
  exact ⟨ha,fun h => hb (congrArg σ h)⟩

/-- It suffices to obstruct data on the N slots of a single list.
All scenarios absent from that list have been removed. -/
theorem visible_variable_focus (P : ColdPrice ℚ) (menu : Menu P) (r : Design)
    (hs : r.smin ≤ s) (hΛ : s^3 ≤ Λ) (hn : 1 ≤ n)
    (hm : Balanced m) (ho : Balanced o)
    (A : List (primePool H) → Fin N → Fin n → Matrix D D ℤ)
    (hA : ∀ x i j, (A x i j).det ≠ 0) (hS : separate S)
    (hr : log ((Nat.card R : ℝ)/Nat.card C) ≤ n)
    (z : L) (ρ : primePool H → L)
    (hT : 0 < T) (hT' : T ≤ H^5) (hold : 0 ≤ old)
    (f : Place ℚ → ℝ) (hf : Gauge.Light f) (hmean : Gauge.mean f ≤ -(1/s)*(T*H))
    (hp : ∀ (v : Place ℚ) r c, v.abv (up (S z 0 r c)) ≤ exp (Gauge.arch v (3*(T*H))))
    (hsmall : ∀ v : Place ℚ, ∃ l, ∀ r c, v.abv (up (S z l r c)) ≤ exp (f v))
    (htr : ∀ (u : List (primePool H)) (h : u.length < N) (v : Place ℚ) (y x : Fin n → D),
      v.abv (∏ j, (A u ⟨u.length,h⟩ j (y j) (x j) : ℚ)) ≤ exp (Gauge.arch v ((1/s)*(T*H)/4))) :
    let b := r.cB*Λ*s^6*log s
    let g := r.gap*Λ
    let a := 1/r.uL
    let t := 0.318/s^2
    let y := n*b
    let M := marking r.mu y
    let u := sites (Support.layout a g t)
    let σ := fillLabels N z ρ
    let U := fun x : List (primePool H) => integral m o (A x) (differences S (σ x) x.length)
    let V := fun x : List (primePool H) => integral m o (A x) (differences S (σ x) (x.length+1))
    10^5 ≤ y → exp (120000000*y) ≤ H → N = steps r.mu y →
    size α ≤ b → size δ ≤ r.lambdaR*g*b →
    Flat.width (fullSites u) ≤ H^14 →
    16 + 8 * log (Nat.card (Format n N α D δ R C)) ≤ T*H →
    M*old ≤ (1/s)*(T*H)/4 →
    threshold n N M s b g r.lambdaR * (1 + (size R + size C + size D)) ≤ T*H →
    (∀ x (p : primePool H) j, (p.val : 𝓞 ℚ) ∣ V x j - U (x++[p]) j) →
    (∀ x : List (primePool H),
      (∀ (v : Place ℚ) j, v.abv ((up ∘ U x) j) ≤ exp (Gauge.arch v old)) ∧
      (∀ (v : Place ℚ) j, v.abv ((up ∘ V x) j) ≤ exp (Gauge.arch v (4*(T*H))))) →
    ∃ x : List (primePool H), 1 ≤ x.length ∧ ∃ h : x.length < N,
      IsEmpty (ResidueData P r s Λ m o (A x) (S ∘ σ x) id ⟨x.length,h⟩) := by
  intro b g a t y M u σ U V hy hh hN hin hout hw hsize hsep htall hcon entries
  by_contra bad
  have hdata (x : List (primePool H)) (hx : 1 ≤ x.length) (h : x.length < N) :
      Nonempty (ResidueData P r s Λ m o (A x) (S ∘ σ x) id ⟨x.length,h⟩) := by
    by_contra e
    exact bad ⟨x,hx,h,⟨fun d => e ⟨d⟩⟩⟩
  let J := arrayLayout a g t n N α D δ R C
  let pc := budget n a g t α D δ R
  have hμ : 0 ≤ r.mu := r.positive.1.le
  have hμ' : r.mu ≤ 116644 := by cases r <;> norm_num [Design.mu]
  have hd : 0 ≤ r.loss ∧ r.loss < 15000 := by
    cases r <;> norm_num [Design.loss,Design.uL,Design.lambdaR]
  have h100 : 100 ≤ y := by linarith
  obtain ⟨hH,_,hmk,_⟩ := clocks_at_height hμ' hy hh
  have hpos : 0 < H := by linarith
  have hΔ : t^2*y ≤ y := mul_le_of_le_one_left (by linarith)
    (by unfold t; linarith [(designGeometry r hs hΛ).2.2.1])
  have hNN : 1 < N := by
    have ht' : 0 < (r.mu+0.01)*y := mul_pos (by linarith) (by linarith)
    have hgt : 1 < exp ((r.mu+0.01)*y) := by simpa using exp_lt_exp.mpr ht'
    rw [hN]
    exact_mod_cast hgt.trans_le (Nat.le_ceil _)
  have hpp : 0 < (primePool H).card := by
    exact_mod_cast (pow_pos hpos 90).trans_le (primePool_card hH)
  obtain ⟨p,hp'⟩ := Finset.card_pos.mp hpp
  let first : primePool H := ⟨p,hp'⟩
  have rankAt (p : primePool H) : ∀ j : Fin N, HasLeftInv ((S (σ [p] j) 0).map up) := by
    obtain ⟨d⟩ := hdata [p] le_rfl hNN
    let := d.field
    let := d.fB
    let := d.nB
    let := d.fV
    have he : Function.Injective up := Subtype.val_injective
    exact probeRank d.surj he (one_div_nonneg.mpr d.positive.le) d.sectionF d.decode
  -- Singleton prefixes also supply the ranks at a terminal list of length N,
  -- where the induction hypothesis no longer supplies residue data.
  have hprobe (x : List (primePool H)) : ∀ j, HasLeftInv (((S ∘ σ x) j 0).map up) := by
    intro j
    change HasLeftInv ((S (fillLabels N z ρ x j) 0).map up)
    rw [fillLabels]
    split
    · rename_i hj
      simpa [σ,fillLabels] using rankAt x[j.val] ⟨0,by omega⟩
    · simpa [σ,fillLabels] using rankAt first ⟨1,hNN⟩
  have hsep' (x : List (primePool H)) : separate (S ∘ σ x) := fun j => hS (σ x j)
  refine prefix_contradiction P menu (fullSites u) J H T r.mu y (t^2*y) r.loss pc U V
    hμ hy hΔ hd.1 hd.2 hH hw hmk hT.le hT' (Finset.insert_nonempty ..)
    (siteSupport a g t n N α D δ R C) hsize ?_ ?_ ?_
  · exact ⟨first,(listInterval P r hs hΛ hm ho (hA [first]) (hsep' [first]) (hprobe [first]) hr id
      1 le_rfl hNN.le hin hout h100).2.1⟩
  · intro x hx
    exact (listInterval P r hs hΛ hm ho (hA x) (hsep' x) (hprobe x) hr id x.length
      (by omega) (by omega) hin hout h100).2.2
  · intro x hx hx'
    have hxN : x.length < N := by omega
    let i : Fin N := ⟨x.length,hxN⟩
    obtain ⟨hold',hv⟩ := entries x
    obtain ⟨d⟩ := hdata x hx hxN
    have hv' := (listInterval P r hs hΛ hm ho (hA x) (hsep' x) (hprobe x) hr id (x.length+1)
      (by omega) hxN hin hout h100).1
    refine ⟨hv',hv,hcon x,?_⟩
    have hz : σ x i = z := newSlot z ρ x hxN
    let := d.field
    let := d.fB
    let := d.nB
    let := d.fV
    let := d.fI
    let := d.fE
    exact singleJump menu r hs hΛ hn hm ho (hA x) (hsep' x) d.surj d.positive d.cap d.sectionF
      d.decode hr d.lower d.volume id i hx d.W d.card d.cost d.saving
      d.left d.right d.product d.input d.hub d.sectionIn d.sectionHub d.chain d.splitChain
      (mul_pos hT hpos) hold f hf hmean hin hout h100 hsep htall (htr x hxN) hold'
      (by simp only [id_eq,Function.comp_apply,hz]; exact hp)
      (by simp only [id_eq,Function.comp_apply,hz]; exact hsmall)
      d.recovered.1 d.recovered.2.1 d.recovered.2.2 d.costs

/-- Original full-label interface, by restriction to a visible prefix. -/
theorem variable_focus (P : ColdPrice ℚ) (menu : Menu P) (r : Design)
    (hs : r.smin ≤ s) (hΛ : s^3 ≤ Λ) (hn : 1 ≤ n)
    (hm : Balanced m) (ho : Balanced o)
    (A : List (primePool H) → Fin N → Fin n → Matrix D D ℤ)
    (hA : ∀ x i j, (A x i j).det ≠ 0) (hS : separate S)
    (hr : log ((Nat.card R : ℝ)/Nat.card C) ≤ n)
    (z : L) (ρ : primePool H → L)
    (hT : 0 < T) (hT' : T ≤ H^5) (hold : 0 ≤ old)
    (f : Place ℚ → ℝ) (hf : Gauge.Light f) (hmean : Gauge.mean f ≤ -(1/s)*(T*H))
    (hp : ∀ (v : Place ℚ) r c, v.abv (up (S z 0 r c)) ≤ exp (Gauge.arch v (3*(T*H))))
    (hsmall : ∀ v : Place ℚ, ∃ l, ∀ r c, v.abv (up (S z l r c)) ≤ exp (f v))
    (htr : ∀ (u : List (primePool H)) (h : u.length < N) (v : Place ℚ) (y x : Fin n → D),
      v.abv (∏ j, (A u ⟨u.length,h⟩ j (y j) (x j) : ℚ)) ≤ exp (Gauge.arch v ((1/s)*(T*H)/4))) :
    let b := r.cB*Λ*s^6*log s
    let g := r.gap*Λ
    let a := 1/r.uL
    let t := 0.318/s^2
    let y := n*b
    let M := marking r.mu y
    let u := sites (Support.layout a g t)
    let σ := fillLabels N z ρ
    let U := fun x : List (primePool H) => integral m o (A x) (differences S (σ x) x.length)
    let V := fun x : List (primePool H) => integral m o (A x) (differences S (σ x) (x.length+1))
    10^5 ≤ y → exp (120000000*y) ≤ H → N = steps r.mu y →
    size α ≤ b → size δ ≤ r.lambdaR*g*b →
    Flat.width (fullSites u) ≤ H^14 →
    16 + 8 * log (Nat.card (Format n N α D δ R C)) ≤ T*H →
    M*old ≤ (1/s)*(T*H)/4 →
    threshold n N M s b g r.lambdaR * (1 + (size R + size C + size D)) ≤ T*H →
    (∀ x (p : primePool H) j, (p.val : 𝓞 ℚ) ∣ V x j - U (x++[p]) j) →
    (∀ x : List (primePool H),
      (∀ (v : Place ℚ) j, v.abv ((up ∘ U x) j) ≤ exp (Gauge.arch v old)) ∧
      (∀ (v : Place ℚ) j, v.abv ((up ∘ V x) j) ≤ exp (Gauge.arch v (4*(T*H))))) →
    ∃ x : List (primePool H), 1 ≤ x.length ∧ ∃ h : x.length < N,
      IsEmpty (ResidueData P r s Λ m o (A x) S (σ x) ⟨x.length,h⟩) := by
  intro b g a t y M u σ U V hy hh hN hin hout hw hsize hsep htall hcon entries
  obtain ⟨x,hx,hxN,empty⟩ := visible_variable_focus P menu r hs hΛ hn hm ho A hA hS hr
    z ρ hT hT' hold f hf hmean hp hsmall htr hy hh hN hin hout hw hsize hsep htall hcon entries
  exact ⟨x,hx,hxN,⟨fun d => empty.false d.visible⟩⟩

#print axioms ResidueData.visible
#print axioms visible_variable_focus
#print axioms variable_focus
end WittABC.StackPrice
