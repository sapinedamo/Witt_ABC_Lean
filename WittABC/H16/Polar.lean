import WittABC.H16.PolarGrid
import WittABC.H16.PolarLabels
import WittABC.H16.Primitive

/-! H16 specialization of the integral grid argument. The input from
Step 2 consists of the attained minors over a domain (in the manuscript, the complex numbers) and
their dimension budget. No prime or integral matrix is an input. -/
noncomputable section
namespace WittABC.H16.Polar
open Matrix MvPolynomial Real
open WittABC.Transport (primePool)
set_option maxHeartbeats 2000000

/-- The selected minors control exactness of any consecutive polynomial
differentials containing them. The complex identity is over the integers. -/
def retained {ι : Type} (p : ℕ) (x : ι → ℤ) (U V : Minor ι) : Prop :=
  ∀ {r m n : Type} [Fintype r] [Fintype m] [Fintype n]
    (D : Matrix r m (MvPolynomial ι ℤ)) (E : Matrix m n (MvPolynomial ι ℤ)),
    D * E = 0 → U.size + V.size = Fintype.card m →
    ∀ (a : Fin U.size → r) (b : Fin U.size → m)
      (c : Fin V.size → m) (d : Fin V.size → n),
      D.submatrix a b = U.mat → E.submatrix c d = V.mat →
      let φ := (Int.castRingHom (ZMod p)).comp (eval x)
      (D.map φ).rank = U.size ∧ (E.map φ).rank = V.size ∧
      LinearMap.range (E.map φ).mulVecLin = LinearMap.ker (D.map φ).mulVecLin

theorem retain {ι : Type} {p : ℕ} [Fact p.Prime] {x : ι → ℤ}
    {U V : Minor ι} (hU : (eval x U.test : ZMod p) ≠ 0)
    (hV : (eval x V.test : ZMod p) ≠ 0) : retained p x U V := by
  intro r m n _ _ _ D E hDE hs a b c d h₁ h₂ φ
  have hzero : D.map φ * E.map φ = 0 := by
    rw [← Matrix.map_mul,hDE]
    ext
    simp
  refine exactAt _ _ hzero U V hs a b c d ?_ ?_ hU hV
  · intro i j
    rw [← h₁]
    rfl
  · intro i j
    rw [← h₂]
    rfl

variable (t : Upstream.Ordered)

abbrev Axis := Coord (widths t)
abbrev Channels := Fin count
abbrev Vars := Channels × Axis t
abbrev Integral := Matrix Channels (Axis t) ℤ

def width := Fintype.card (Axis t)
def orders (_ : Channels) := channelOrder t.H
def Dgrid := gridSize (width t) len (orders t)
def rowBudget : ℤ := (width t : ℤ) * J len * Dgrid t

theorem h16_specialization {R : Type} [CommRing R] [IsDomain R] {τ : Type} [Fintype τ]
    (hh : limit ≤ t.H) (ht : t.R ≤ (1-1/42)*t.H)
    (f : Fin (width t) → Channels) (B : τ → Minor (Vars t))
    (G : Vars t → R)
    (hf : eval₂Hom (Int.castRingHom R) G (column (β := Axis t) f).test ≠ 0)
    (hB : ∀ a, eval₂Hom (Int.castRingHom R) G (B a).test ≠ 0)
    (hd : ∑ a, (B a).size ≤ width t*len*∏ j, (orders t j + 1)^len) :
    ∃ (A₀ : Integral t) (y : Option (primePool t.H) → Axis t → ℤ),
      (∀ l, Valid (read (y l))) ∧
      (∀ i, entry (read (y none)) i = (t.val i:ℤ)) ∧
      (∀ i j, 0 ≤ A₀ i j ∧ A₀ i j ≤ Dgrid t) ∧
      (let A := J len • A₀;
       (∀ i j, 0 ≤ A i j ∧ A i j ≤ J len * Dgrid t) ∧
       (∀ i, ∑ j, |A i j| ≤ rowBudget t) ∧
       (∀ l i, J len ∣ (A *ᵥ y l) i) ∧
       (∀ (l : primePool t.H) i, (l.val:ℤ)^len ∣ (A *ᵥ y none) i - (A *ᵥ y (some l)) i) ∧
       (∀ i, |((A *ᵥ y none) i:ℝ)| ≤ (rowBudget t:ℝ)*(exp (unitCost t)+1)) ∧
       (∀ l i, |((A *ᵥ y (some l)) i:ℝ)| ≤ (rowBudget t:ℝ)*exp ((t.H^(1/1000:ℝ))^5))) ∧
      ∃ N : ℕ, (∑ j, (orders t j + 1)) ≤ N ∧
      ∀ (p : ℕ) [Fact p.Prime], N < p →
      ∀ A ∈ ({A₀, J len • A₀} : Set (Integral t)),
        (red p A).rank = width t ∧
        (∀ a, (eval (Function.uncurry A) (B a).test : ZMod p) ≠ 0) ∧
        ∀ a b, retained p (Function.uncurry A) (B a) (B b) := by
  obtain ⟨A₀,h₀,hp⟩ := specialize len (orders t) f B
    (eval₂Hom (Int.castRingHom R) G) hf hB hd
  obtain ⟨_,z,ρ,hz,ha,hb,hv,hc,hu'⟩ := primitiveFamily t hh ht
  let y : Option (primePool t.H) → Axis t → ℤ := fun l => Option.elim l z ρ
  have hy : ∀ l, Valid (read (y l)) := by
    rintro (_|l)
    · exact hz
    · exact hv l
  have hr := rowBound (show 0 ≤ J len by unfold J; positivity) h₀
  let A := J len • A₀
  have hu (i) : ((∑ j, |A i j| : ℤ):ℝ) ≤ rowBudget t :=
    Int.cast_le.mpr (hr i).2
  refine ⟨A₀,y,hy,ha,h₀,⟨fun i => (hr i).1,fun i => (hr i).2,?_,?_,?_,?_⟩,?_⟩
  · exact fun l i => labelDiv (y l) i
  · exact fun l i => labelCongr (hc l) i
  · exact fun i => (centerBound (A := A) i z hb).trans
      (mul_le_mul_of_nonneg_right (hu i) (by positivity))
  · exact fun l i => (centerBound (A := A) i _ (hu' l)).trans
      (mul_le_mul_of_nonneg_right (hu i) (exp_pos _).le)
  · obtain ⟨N,hN,ht'⟩ := hp
    refine ⟨N,hN,?_⟩
    intro p inst hp' M hM
    obtain ⟨hr',hn⟩ := ht' p hp' M hM
    exact ⟨hr',hn,fun a b => retain (hn a) (hn b)⟩

#print axioms retain
#print axioms h16_specialization
end WittABC.H16.Polar