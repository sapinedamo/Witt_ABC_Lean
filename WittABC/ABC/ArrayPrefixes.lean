import WittABC.Transport.Activation
import WittABC.TensorTransfer.PriceCommon

/-! Transport §13. Use the distinguished label for every unfilled slot.
The same integral arrays occur in the one-step test and in the prime menu. -/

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

def fillLabels (N : ℕ) (z : L) (ρ : X → L) (a : List X) (i : Fin N) : L :=
  if h : i.val < a.length then ρ a[i.val] else z

theorem newSlot (z : L) (ρ : X → L) (a : List X) (ha : a.length < N) :
    fillLabels N z ρ a ⟨a.length,ha⟩ = z := by simp [fillLabels]

theorem difference_congr (S : L → Fin 3 → Matrix R C O)
    (z : L) (ρ : X → L) (a : List X) (p : X) (d : O)
    (hd : ∀ l r c, d ∣ S z l r c - S (ρ p) l r c)
    (i : Fin N) (l : Fin 3) (r : R) (c : C) :
    d ∣ differences S (fillLabels N z ρ a) (a.length+1) i l r c -
      differences S (fillLabels N z ρ (a ++ [p])) (a.length+1) i l r c := by
  by_cases h : i.val < a.length+1
  · simp only [differences, ite_eq_left h, Matrix.sub_apply]
    by_cases hi : i.val < a.length
    · have hi' : i.val < (a ++ [p]).length := by simpa using h
      simp only [fillLabels, dite_eq_left hi, dite_eq_left hi', List.getElem_append_left hi,
        sub_self, dvd_zero]
    · have he : i.val = a.length := by omega
      have he' : fillLabels N z ρ a i = z := by simp [fillLabels,hi]
      have hp : fillLabels N z ρ (a ++ [p]) i = ρ p := by
        simp [fillLabels,he]
      rw [he',hp,sub_sub_sub_comm]
      exact dvd_sub (hd _ _ _) (hd _ _ _)
  · simp [differences,h]

theorem extension_congr (m : D → α) (o : D → δ)
    (A : Fin N → Fin n → Matrix D D ℤ) (S : L → Fin 3 → Matrix R C O)
    (z : L) (ρ : X → L) (a : List X) (p : X) (d : O)
    (hd : ∀ l r c, d ∣ S z l r c - S (ρ p) l r c) :
    ∀ x, d ∣ integral m o A (differences S (fillLabels N z ρ a) (a.length+1)) x -
      integral m o A (differences S (fillLabels N z ρ (a ++ [p])) (a ++ [p]).length) x := by
  rintro ⟨⟨b,u,⟨i,l,v,c⟩,w⟩,r⟩
  simp only [integral, array, List.length_append, List.length_singleton]
  split
  · rw [← mul_sub]
    exact dvd_mul_of_dvd_right (difference_congr S z ρ a p d hd i l r c) _
  · simp

variable [Fintype R] [Nonempty R] [Fintype C] [Nonempty C]
variable [Fintype D] [Nonempty D] [Fintype α] [Nonempty α] [Fintype δ] [Nonempty δ]
variable {m : D → α} {o : D → δ} {A : Fin N → Fin n → Matrix D D ℤ}
variable {S : L → Fin 3 → Matrix R C (𝓞 ℚ)}
variable {s Λ H T old : ℝ}
local notation "up" => algebraMap (𝓞 ℚ) ℚ

/-- The interval for every nonempty prefix follows from the rank of the
first probe. No choice of a residue price is necessary here. -/
theorem listInterval (P : ColdPrice ℚ) (r : Design)
    (hs : r.smin ≤ s) (hΛ : s^3 ≤ Λ)
    (hm : Balanced m) (ho : Balanced o)
    (hA : ∀ i j, (A i j).det ≠ 0) (hS : separate S)
    (hprobe : ∀ l, HasLeftInv ((S l 0).map up))
    (hr : log ((Nat.card R : ℝ)/Nat.card C) ≤ n)
    (σ : Fin N → L) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ N) :
    let b := r.cB*Λ*s^6*log s
    let g := r.gap*Λ
    let a := 1/r.uL
    let t := 0.318/s^2
    let J := arrayLayout a g t n N α D δ R C
    let pc := budget n a g t α D δ R
    let U := integral m o A (differences S σ j)
    size α ≤ b → size δ ≤ r.lambdaR*g*b → 100 ≤ n*b →
    up ∘ U ≠ 0 ∧ pc - r.loss*(t^2*(n*b)) ≤ P.real J (up ∘ U) ∧ P.real J (up ∘ U) ≤ pc := by
  intro b g a t J pc U him hom hy
  let i : Fin N := ⟨0,by omega⟩
  have hi : i.val < j := hj
  have hQ : HasLeftInv ((differences S σ j i 1).map up) := by
    simp only [differences,ite_eq_left hi]
    exact subtractRank hS _ (hprobe _) (by decide)
  obtain ⟨ha,hg,ht,hsmall⟩ := designGeometry r hs hΛ
  have hg' : 0 < g := by unfold g; linarith
  have hl : 0 ≤ r.lambdaR := by cases r <;> norm_num [Design.lambdaR]
  have hb : 0 ≤ b := by
    by_contra! h
    linarith only [hy,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n : (0:ℝ) ≤ n) h.le]
  have heq : r.loss * (t^2*(n*b)) = ((1/a + r.lambdaR)/4 + 0.001)*(n*t^2*b) := by
    simp only [Design.loss,a,one_div,inv_inv]
    ring
  rw [heq]
  exact read_price (integralPrice P.toPrice hm ho (hA i) hQ ha hg' hb hl him hom hr
    (show t^2 ≤ 1 by unfold t; linarith) hsmall)

/-- The field, recovery price and all sections may vary with the focus.
The cost condition is on each surviving matrix, before signed summation. -/
structure ResidueData (P : ColdPrice ℚ) (r : Design) (s Λ : ℝ)
    (m : D → α) (o : D → δ) (A : Fin N → Fin n → Matrix D D ℤ)
    (S : L → Fin 3 → Matrix R C (𝓞 ℚ)) (σ : Fin N → L) (i : Fin N) where
  k : Type
  [field : Field k]
  B : Type
  V : Type
  I : Type
  E : Type
  [fB : Fintype B]
  [nB : Nonempty B]
  [fV : Fintype V]
  [fI : Fintype I]
  [fE : Fintype E]
  rate : ℝ
  positive : 0 < rate
  cap : rate/s^2 ≤ r.cap
  q : 𝓞 ℚ →+* k
  surj : Function.Surjective q
  proj : Matrix B V k
  F : L → Fin n → δ → Matrix V B k
  sectionF : ∀ l j d, proj * F l j d = 1
  decode : HasDecode (1/rate) (fun l j => (S l j).map q) 0 proj F
  lower : size B ≤ size V
  volume : size V - size B ≤ r.cv*s^2*log s
  card : (Fintype.card E : ℝ) ≤ s^3+2
  cost : Fin n → E → ℝ
  saving : ∀ i j, (r.cB*Λ*s^6*log s)/(1.57*s^2) ≤ cost i j
  left : Fin N → Fin n → Matrix D I k
  right : Fin n → Matrix I D k
  product : ∀ i j, (A i j).map (Int.castRingHom k) = left i j * right j
  input : Fin n → α → Matrix V B k
  hub : Fin n → I → Matrix V B k
  sectionIn : ∀ j x, proj * input j x = 1
  sectionHub : ∀ j x, proj * hub j x = 1
  chain : Fin N → Fin n → D → D → E → Matrix V B k
  splitChain : ∀ t j y x, pieces (left t j) (right j) (input j (m x))
      (F (σ t) j (o y)) (hub j) y x Letter.C = ∑ l, chain t j y x l
  W : UpperPrice k
  widthBudget : ℝ
  sizeBudget : ℕ
  recovered :
    let z := marking r.mu (n*(r.cB*Λ*s^6*log s))
    let u := sites (Support.layout (1/r.uL) (r.gap*Λ) (0.318/s^2))
    let J := arrayLayout (1/r.uL) (r.gap*Λ) (0.318/s^2) n N α D δ R C
    let U := integral m o A (differences S σ i.val)
    let Z := integral m o A (spike S σ i 0)
    W.Recovers widthBudget sizeBudget P q (focal J (u 2) (u 0) (u 3) z) (focus z U Z) ∧
    Flat.width (fullSites u) ≤ widthBudget ∧
    Nat.card (FocusIdx z (Format n N α D δ R C)) * Nat.card (Fin n → B) ^ 2 ≤ sizeBudget
  costs :
    let a := 1/r.uL
    let g := r.gap*Λ
    let t := 0.318/s^2
    let u := sites (Support.layout a g t)
    let J := arrayLayout a g t n N α D δ R C
    let pc := budget n a g t α D δ R
    ∀ dec : (Fin n → δ) → Matrix ((Fin n → B) × R) ((Fin n → V) × R) k,
      ∀ G, (G = (fun j l => (differences S σ i.val j l).map q) ∨
            G = (fun j l => (spike S σ i 0 j l).map q)) →
      ∀ w : ↥(kept n (r.d rate n) (r.e rate n) E),
      let p := r.pattern cost saving w
      W.Cheap (J.prod (Layout.wire (u 0) (u 3) (Fin n → B)))
        (Masks.stepTerm m o left right input (F ∘ σ) hub chain G dec w.val)
        (routed s a g (n*size D) p.active n (size B) (size V) p.loss p.charge pc)

/-- Transport §13 on concrete arrays. The probe congruences refer only
to labels. The inequalities on entries, sizes and per-pattern costs remain
construction obligations for an arithmetic application. -/
theorem array_exhaustion (P : ColdPrice ℚ) (menu : Menu P) (r : Design)
    (hs : r.smin ≤ s) (hΛ : s^3 ≤ Λ) (hn : 1 ≤ n)
    (hm : Balanced m) (ho : Balanced o)
    (hA : ∀ i j, (A i j).det ≠ 0) (hS : separate S)
    (hr : log ((Nat.card R : ℝ)/Nat.card C) ≤ n)
    (z : L) (ρ : primePool H → L)
    (hcon : ∀ p l x y, (p.val : 𝓞 ℚ) ∣ S z l x y - S (ρ p) l x y)
    (hT : 0 < T) (hT' : T ≤ H^5) (hold : 0 ≤ old)
    (f : Place ℚ → ℝ) (hf : Gauge.Light f) (hmean : Gauge.mean f ≤ -(1/s)*(T*H))
    (hp : ∀ (v : Place ℚ) r c, v.abv (up (S z 0 r c)) ≤ exp (Gauge.arch v (3*(T*H))))
    (hsmall : ∀ v : Place ℚ, ∃ l, ∀ r c, v.abv (up (S z l r c)) ≤ exp (f v))
    (htr : ∀ (i : Fin N) (v : Place ℚ) (y x : Fin n → D),
      v.abv (∏ j, (A i j (y j) (x j) : ℚ)) ≤ exp (Gauge.arch v ((1/s)*(T*H)/4))) :
    let b := r.cB*Λ*s^6*log s
    let g := r.gap*Λ
    let a := 1/r.uL
    let t := 0.318/s^2
    let y := n*b
    let M := marking r.mu y
    let u := sites (Support.layout a g t)
    let σ := fillLabels N z ρ
    let U := fun x : List (primePool H) => integral m o A (differences S (σ x) x.length)
    let V := fun x : List (primePool H) => integral m o A (differences S (σ x) (x.length+1))
    10^5 ≤ y → exp (120000000*y) ≤ H → N = steps r.mu y →
    size α ≤ b → size δ ≤ r.lambdaR*g*b →
    Flat.width (fullSites u) ≤ H^14 →
    16 + 8 * log (Nat.card (Format n N α D δ R C)) ≤ T*H →
    M*old ≤ (1/s)*(T*H)/4 →
    threshold n N M s b g r.lambdaR * (1 + (size R + size C + size D)) ≤ T*H →
    (∀ x : List (primePool H), 1 ≤ x.length → ∀ h : x.length < N,
      (∀ (v : Place ℚ) j, v.abv ((up ∘ U x) j) ≤ exp (Gauge.arch v old)) ∧
      (∀ (v : Place ℚ) j, v.abv ((up ∘ V x) j) ≤ exp (Gauge.arch v (4*(T*H)))) ∧
      Nonempty (ResidueData P r s Λ m o A S (σ x) ⟨x.length,h⟩)) →
    False := by
  intro b g a t y M u σ U V hy hh hN hin hout hw hsize hsep htall hdata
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
  have hprobe : ∀ l, HasLeftInv ((S l 0).map up) := by
    obtain ⟨d⟩ := (hdata [first] le_rfl hNN).2.2
    let := d.field
    let := d.fB
    let := d.nB
    let := d.fV
    have he : Function.Injective up := Subtype.val_injective
    exact probeRank d.surj he (one_div_nonneg.mpr d.positive.le) d.sectionF d.decode
  refine prefix_contradiction P menu (fullSites u) J H T r.mu y (t^2*y) r.loss pc U V
    hμ hy hΔ hd.1 hd.2 hH hw hmk hT.le hT' (Finset.insert_nonempty ..)
    (siteSupport a g t n N α D δ R C) hsize ?_ ?_ ?_
  · exact ⟨first,(listInterval P r hs hΛ hm ho hA hS hprobe hr (σ [first])
      1 le_rfl hNN.le hin hout h100).2.1⟩
  · intro x hx
    exact (listInterval P r hs hΛ hm ho hA hS hprobe hr (σ x) x.length
      (by omega) (by omega) hin hout h100).2.2
  · intro x hx hx'
    have hxN : x.length < N := by omega
    let i : Fin N := ⟨x.length,hxN⟩
    obtain ⟨hold',hv,⟨d⟩⟩ := hdata x hx hxN
    have hv' := (listInterval P r hs hΛ hm ho hA hS hprobe hr (σ x) (x.length+1)
      (by omega) hxN hin hout h100).1
    refine ⟨hv',hv,fun p => extension_congr m o A S z ρ x p _ (hcon p),?_⟩
    have hz : σ x i = z := newSlot z ρ x hxN
    let := d.field
    let := d.fB
    let := d.nB
    let := d.fV
    let := d.fI
    let := d.fE
    exact singleJump menu r hs hΛ hn hm ho hA hS d.surj d.positive d.cap d.sectionF
      d.decode hr d.lower d.volume (σ x) i hx d.W d.card d.cost d.saving
      d.left d.right d.product d.input d.hub d.sectionIn d.sectionHub d.chain d.splitChain
      (mul_pos hT hpos) hold f hf hmean hin hout h100 hsep htall (htr i) hold'
      (by rw [hz]; exact hp) (by rw [hz]; exact hsmall)
      d.recovered.1 d.recovered.2.1 d.recovered.2.2 d.costs

#print axioms array_exhaustion

end WittABC.StackPrice
