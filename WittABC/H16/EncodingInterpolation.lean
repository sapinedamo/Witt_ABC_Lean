import WittABC.H16.EncodingOverlap

/-!
# Interpolation discrepancy from local packet data
Only the node spaces, their volume and the local polynomial lifts enter
as inputs. The two global spaces, transfer map, containment tests and
intersection estimate are constructed in this file.
-/
noncomputable section
namespace WittABC.H16.Encoding
open Matrix Polynomial Finset Module
open OAI.NumberTheory.ABC.Transport
set_option maxHeartbeats 1800000

variable {m ν : ℕ} {k V B : Type} [Field k]

def assemble (K : Fin m → Submodule k (V → k)) (T : Matrix (Slot m ν) (Slot m ν) k) :
    (∀ i : Slot m ν, K i.1) →ₗ[k] (Slot m ν × V → k) where
  toFun z p := ∑ i, T p.1 i * (z i).val p.2
  map_add' x y := by ext; simp [mul_add, sum_add_distrib]
  map_smul' a z := by ext; simp [Finset.mul_sum, mul_left_comm]

theorem output_mem (K : Fin m → Submodule k (V → k)) (z : Slot m ν × V → k)
    (hz : ∀ i : Slot m ν, (fun v => z (i,v)) ∈ K i.1) :
    z ∈ LinearMap.range (assemble K 1) := by
  refine ⟨fun i => ⟨_,hz i⟩,?_⟩
  ext ⟨i,v⟩
  simp [assemble, Matrix.one_apply]

theorem input_mem (K : Fin m → Submodule k (V → k)) {a : Fin m → k}
    (ha : Function.Injective a) (d : Fin m → k) (g : V → k[X])
    (hg : ∀ v, (g v).natDegree < m*ν)
    (hk : ∀ i : Slot m ν, (fun v => (taylor (a i.1) (g v)).coeff i.2.val) ∈ K i.1) :
    (fun p : Slot m ν × V => (taylor (d p.1.1) (g p.2)).coeff p.1.2.val) ∈
      LinearMap.range (assemble K (vand d ν * (vand a ν)⁻¹)) := by
  let z : ∀ i : Slot m ν, K i.1 := fun i => ⟨_, hk i⟩
  refine ⟨z,?_⟩
  ext ⟨i,v⟩
  let c := fun j : Slot m ν => (g v).coeff (order m ν j).val
  have he : (fun j => (z j).val v) = vand a ν *ᵥ c := by
    ext j
    exact byCoeffs (hg v) _ _
  change ((vand d ν * (vand a ν)⁻¹) *ᵥ (fun j => (z j).val v)) i = _
  rw [he, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (vand_unit ha ν),
    Matrix.mul_one]
  exact (byCoeffs (hg v) _ _).symm

theorem jet_mul_mem (K : Submodule k (V → k)) (a : k) (g : V → k[X]) (p : k[X])
    (h : ∀ j : Fin ν, (fun v => (taylor a (g v)).coeff j.val) ∈ K) (r : Fin ν) :
    (fun v => (taylor a (p*g v)).coeff r.val) ∈ K := by
  have he : (fun v => (taylor a (p*g v)).coeff r.val) =
      ∑ t ∈ Finset.antidiagonal r.val,
        (taylor a p).coeff t.1 • (fun v => (taylor a (g v)).coeff t.2) := by
    ext v
    simp [taylor_mul, coeff_mul, Finset.sum_apply]
  rw [he]
  apply K.sum_mem
  intro t ht
  have hlt : t.2 < ν := by
    have := Finset.mem_antidiagonal.mp ht
    omega
  exact K.smul_mem _ (h ⟨t.2,hlt⟩)

variable [Fintype V]

theorem assembled_volume (K : Fin m → Submodule k (V → k))
    (T : Matrix (Slot m ν) (Slot m ν) k) {C : ℝ} (hk : ∀ i, (finrank k (K i):ℝ) ≤ C) :
    (finrank k (LinearMap.range (assemble K T)):ℝ) ≤ Fintype.card (Slot m ν)*C := by
  refine (Nat.cast_le (α := ℝ) |>.mpr (LinearMap.finrank_range_le (assemble K T))).trans ?_
  rw [Module.finrank_pi_fintype, Nat.cast_sum]
  simpa using (Finset.sum_le_sum (s := univ) (fun i _ => hk (i : Slot m ν).1))

variable [Fintype B] [DecidableEq B]

theorem interpolation_from_lifts {a : Fin m → k} (ha : Function.Injective a) (w : k)
    (x y : Fin m → Matrix V B k) (π : Matrix B V k)
    (hx : ∀ i, π * x i = 1) (hy : ∀ i, π * y i = 1)
    (K L : Fin m → Submodule k (V → k))
    (hk : ∀ i b, (fun v => x i v b) ∈ K i) (hl : ∀ i b, (fun v => y i v b) ∈ L i)
    (f : Matrix V B k[X]) (hπ : π * f.map (fun g => g.coeff 0) = 1)
    (h₀ : ∀ i b (j : Fin ν), (fun v => (taylor (a i) (f v b)).coeff j.val) ∈ K i)
    (h₁ : ∀ i b (j : Fin ν), (fun v => (taylor (a i+w) (f v b)).coeff j.val) ∈ L i)
    (s σ η q : ℝ) (D : ℕ) (hd : ∀ v b, (f v b).natDegree ≤ D) (hD : (D:ℝ) ≤ 4*s^2*q)
    (hK : ∀ i, (finrank k (K i):ℝ) ≤ (1+4*s^3*σ/η)*Fintype.card B)
    (hL : ∀ i, (finrank k (L i):ℝ) ≤ (1+4*s^3*σ/η)*Fintype.card B) :
    ((discrepancy (fun i => x i.1) (fun i => y i.1) (sample a ν w)).rank:ℝ) ≤
      ((Fintype.card (Slot m ν):ℝ)*(8*s^3*σ/η)+4*s^2*q)*Fintype.card B := by
  let d := fun i => a i + w
  let U := LinearMap.range (assemble K (vand d ν * (vand a ν)⁻¹))
  let W := LinearMap.range (assemble L (1 : Matrix (Slot m ν) (Slot m ν) k))
  refine rank_interpolation (I:=Slot m ν) π (fun i => x i.1) (fun i => y i.1) (sample a ν w) (fun i => hx i.1) (fun i => hy i.1) U W ?_ ?_
    s σ η q ?_ ?_ ?_
  · intro j b
    let g := fun v => basisPoly a j * C (x j.1 v b)
    have hg : ∀ v, (g v).natDegree < m*ν := by
      intro v
      unfold g
      exact natDegree_mul_le.trans_lt (by rw [natDegree_C, add_zero]; exact degree_basis a j)
    have ht (i : Slot m ν) :
        (fun v => (taylor (a i.1) (g v)).coeff i.2.val) ∈ K i.1 := by
      have he : (fun v => (taylor (a i.1) (g v)).coeff i.2.val) =
          sample a ν 0 i j • (fun v => x j.1 v b) := by
        ext v
        simp [g, sample, taylor_mul, taylor_C, coeff_mul_C]
      rw [he]
      by_cases hj : i.1 = j.1
      · rw [hj]
        exact (K j.1).smul_mem _ (hk j.1 b)
      · rw [atNode _ _ _ hj, zero_smul]
        exact (K i.1).zero_mem
    simpa only [g, taylor_mul, taylor_C, coeff_mul_C, d, sample, Matrix.of_apply]
      using input_mem K ha d g hg ht
  · intro u
    apply output_mem
    intro i
    have ht := (L i.1).sum_mem (t := univ) (fun b _ =>
      (L i.1).smul_mem (u (i,b)) (hl i.1 b))
    convert! ht using 1
    ext v
    simp [Finset.sum_apply, mul_comm]
  · rw [mul_assoc]
    exact assembled_volume K _ hK
  · rw [mul_assoc]
    exact assembled_volume L _ hL
  · let R := m*ν-D
    have hcard : (Fintype.card (Slot m ν):ℝ) - 4*s^2*q ≤ R := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have ht : ((m*ν:ℕ):ℝ) ≤ (D:ℝ) + R := by exact_mod_cast (show m*ν ≤ D+R by unfold R; omega)
      linarith
    refine (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)).trans ?_
    by_cases h : m*ν ≤ D
    · simp [R, Nat.sub_eq_zero_of_le h]
    have hR : R ≤ m*ν := Nat.sub_le _ _
    have hdeg (v : V) (b : B) : R + (f v b).natDegree ≤ m*ν := by
      have := hd v b
      unfold R
      omega
    have hd' : Function.Injective d := by intro i j he; exact ha (add_right_cancel he)
    have hU (c : Fin R × B) : (samples d f ν R).col c ∈ U := by
      apply input_mem K ha d (fun v => X ^ c.1.val * f v c.2)
      · intro v
        refine natDegree_mul_le.trans_lt ?_
        rw [natDegree_X_pow]
        exact lt_of_lt_of_le (Nat.add_lt_add_right c.1.isLt _) (hdeg v c.2)
      · intro i
        exact jet_mul_mem _ _ (fun v => f v c.2) _ (h₀ i.1 c.2) i.2
    have hW (c : Fin R × B) : (samples d f ν R).col c ∈ W := by
      apply output_mem
      intro i
      exact jet_mul_mem _ _ (fun v => f v c.2) _ (h₁ i.1 c.2) i.2
    exact_mod_cast overlap hd' f π hπ hR hdeg U W hU hW

#print axioms output_mem
#print axioms input_mem
#print axioms jet_mul_mem
#print axioms assembled_volume
#print axioms interpolation_from_lifts
end WittABC.H16.Encoding
