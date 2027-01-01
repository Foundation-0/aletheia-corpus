import Ising.PaperII.MagneticField.NormalForms.Definitions

/-!
# Stage ExAM: the rank-one inverse identity (equation `field:rank-one`, tex l.4062-4083)

Proofs of the statements of `cubic_ising_onsager.tex`, subsection `field:app-dense`, on the
matrices `B_L = A_{loc,L} - q D_s` and `C_L = B_L + q u uᵗ` of the decorated torus.

* **Units** (tex l.4067): over `R⟦v, q⟧` the determinants of `𝓑(v, 0, 1)`, `B_L` and `C_L` are
  units, their constant-term matrices being `A₀` and `A_L(0, 0)` of determinant `1`
  (`exAM_B1_isUnit`, `exAM_BL_isUnit`, `exAM_CL_isUnit`).
* **The onsite matrix** (tex l.4076): the inverse of a skew-symmetric matrix with zero diagonal
  is again skew-symmetric with zero diagonal over every commutative ring
  (`exAM_rk_inv_isAlt`), hence `a(v) = 𝓑(v, 0, 1)⁻¹` is alternating and `a_{ss} = 0`
  (`exAM_a_isAlt`, `exAM_a_ss`); the single-cell inverse is
  `(𝓑(v, 0, 1) - q E_{ss})⁻¹ = a + q a E_{ss} a` (`exAM_single_cell`).
* **Translation invariance** (tex l.4077): the sums over the cells of the entries of `B_L`
  between two labels are the entries of `𝓑(v, 0, 1) - q E_{ss}` (`exAM_rk_BL_sum_col`,
  `exAM_rk_BL_sum_row`), so `B_L w = u` for `w_{(r, α)} = a_{αs}` and `w' B_L = uᵗ` for
  `w'_{(t, β)} = a_{sβ}`; hence `B_L⁻¹ u = w`, `uᵗ B_L⁻¹ = w'` and `uᵗ B_L⁻¹ u = 0`
  (`exAM_BL_inv_u`).
* **Rank-one identity** (equation `field:rank-one`, tex l.4078-4080): since `uᵗ B_L⁻¹ u = 0`,
  the Sherman-Morrison correction has denominator `1` and
  `C_L⁻¹ = B_L⁻¹ - q w w'` (`exAM_rank_one_gen`, and `exAM_CLp_inv_apply` over
  `(ℤ/2^p)⟦v, q⟧` in terms of the two kinds of links).
* **Symbol** (tex l.4073, 4076): `B_L` is the periodization of the symbol `𝓑(v, q, X)`
  (`exAM_BL_symbol`), and the symbol at `X = 1` is `𝓑(v, 0, 1) - q E_{ss}`
  (`exAM_symbol_one`).

All statements hold for every `L ≥ 1`.
-/

set_option autoImplicit false

open Finset Matrix

namespace Ising3D

/-! ### Inverses of alternating matrices -/

/-- An alternating form vanishes on the diagonal: `∑_{j,k} x_j A_{jk} x_k = 0` for a
skew-symmetric matrix `A` with zero diagonal, over every commutative ring. -/
theorem exAM_rk_alt_form {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]
    (A : Matrix V V R) (hA : cubAI_IsAlt A) (x : V → R) :
    ∑ j, ∑ k, x j * A j k * x k = 0 := by
  rw [← Finset.sum_product' (f := fun j k ↦ x j * A j k * x k)]
  refine Finset.sum_involution (fun p _ ↦ p.swap) (fun p _ ↦ ?_) (fun p _ hp ↦ ?_)
    (fun p _ ↦ Finset.mem_univ _) (fun p _ ↦ Prod.swap_swap p)
  · simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hA.1 p.1 p.2]
    ring
  · intro h
    apply hp
    have h1 : p.2 = p.1 := congrArg Prod.fst h
    rw [h1, hA.2]
    ring

/-- The inverse of a skew-symmetric matrix with zero diagonal and unit determinant is
skew-symmetric with zero diagonal, over every commutative ring. -/
theorem exAM_rk_inv_isAlt {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]
    (A : Matrix V V R) (hA : cubAI_IsAlt A) (h : IsUnit A.det) : cubAI_IsAlt A⁻¹ := by
  have hT : Aᵀ = -A := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply, hA.1]
  have hinvT : A⁻¹ᵀ = -A⁻¹ := by
    have h1 : (-A⁻¹ᵀ) * A = 1 := by
      rw [Matrix.neg_mul, ← Matrix.mul_neg, ← hT, ← Matrix.transpose_mul,
        Matrix.mul_nonsing_inv _ h, Matrix.transpose_one]
    exact neg_eq_iff_eq_neg.mp (Matrix.inv_eq_left_inv h1).symm
  have hskew : ∀ i j, A⁻¹ j i = -A⁻¹ i j := fun i j ↦ by
    have := congrFun (congrFun hinvT i) j
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at this
  refine ⟨hskew, fun i ↦ ?_⟩
  have h2 : A⁻¹ = A⁻¹ * A * A⁻¹ := by
    rw [Matrix.nonsing_inv_mul _ h, Matrix.one_mul]
  have h3 : A⁻¹ i i = -∑ j, ∑ k, A⁻¹ i j * A j k * A⁻¹ i k := by
    conv_lhs => rw [h2]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hskew i k]
    ring
  rw [h3, exAM_rk_alt_form A hA, neg_zero]

/-! ### Ring homomorphisms and the constant terms -/

/-- The entries of the intercell matrix `∑_i (E_{a_i b_i} - E_{b_i a_i})`. -/
theorem exAM_rk_hop_apply (R : Type*) [CommRing R] (α β : Fin 22) :
    exAM_hop R α β = ∑ i : Fin 3, ((if α = exAL_out i ∧ β = exAL_in i then 1 else 0) -
      (if α = exAL_in i ∧ β = exAL_out i then 1 else 0)) := by
  simp only [exAM_hop, Matrix.sum_apply, Matrix.sub_apply, Matrix.single_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1 <;> exact if_congr (by rw [eq_comm, @eq_comm _ β]) rfl rfl

/-- `𝓑(v, 0, 1)` is compatible with ring homomorphisms. -/
theorem exAM_rk_B1_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : R) :
    (exAM_B1 R v).map f = exAM_B1 S (f v) := by
  ext α β
  simp only [exAM_B1, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    map_add, map_mul, ← exAL_A0_map f, exAM_rk_hop_apply, map_sum, map_sub, apply_ite f,
    map_one, map_zero]

/-- At `v = 0` the matrix `𝓑(v, 0, 1)` is `A₀`. -/
theorem exAM_rk_B1_zero (R : Type*) [CommRing R] : exAM_B1 R 0 = exAL_A0 R := by
  rw [exAM_B1, zero_smul, add_zero]

/-- The indicator of the field stubs is compatible with ring homomorphisms. -/
theorem exAM_rk_u_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {L : ℕ}
    (x : exAL_Vtx L) : f (exAM_u R L x) = exAM_u S L x := by
  simp only [exAM_u, apply_ite f, map_one, map_zero]

/-- `B_L` is compatible with ring homomorphisms. -/
theorem exAM_rk_BL_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {L : ℕ}
    [NeZero L] (v q : R) : (exAM_BL R L v q).map f = exAM_BL S L (f v) (f q) := by
  ext x y
  have h := congrFun (congrFun (exAL_AL_map f (L := L) v 0) x) y
  rw [Matrix.map_apply, map_zero] at h
  simp only [exAM_BL, exAM_Aloc, exAM_Ds, Matrix.map_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, h, Matrix.diagonal_apply, apply_ite f,
    exAM_rk_u_map, map_zero]

/-- `C_L` is compatible with ring homomorphisms. -/
theorem exAM_rk_CL_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {L : ℕ}
    [NeZero L] (v q : R) : (exAM_CL R L v q).map f = exAM_CL S L (f v) (f q) := by
  ext x y
  have h := congrFun (congrFun (exAM_rk_BL_map f (L := L) v q) x) y
  rw [Matrix.map_apply] at h
  simp only [exAM_CL, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    map_add, map_mul, h, Matrix.vecMulVec_apply, exAM_rk_u_map]

/-- At `v = q = 0` the matrix `B_L` is `A_L(0, 0)`. -/
theorem exAM_rk_BL_zero (R : Type*) [CommRing R] (L : ℕ) [NeZero L] :
    exAM_BL R L 0 0 = exAL_AL R L 0 0 := by
  rw [exAM_BL, exAM_Aloc, zero_smul, sub_zero]

/-- At `v = q = 0` the matrix `C_L` is `A_L(0, 0)`. -/
theorem exAM_rk_CL_zero (R : Type*) [CommRing R] (L : ℕ) [NeZero L] :
    exAM_CL R L 0 0 = exAL_AL R L 0 0 := by
  rw [exAM_CL, exAM_rk_BL_zero, zero_smul, add_zero]

/-- `det A_L(0, 0) = 1` over every commutative ring. -/
theorem exAM_rk_det_AL_zero (R : Type*) [CommRing R] (L : ℕ) [NeZero L] :
    (exAL_AL R L 0 0).det = 1 := by
  rw [cubAI_det_eq_Pf_sq _ (exAL_AL_isAlt R 0 0), exAL_Pf_AL_zero, one_pow]

/-- A square matrix over `R⟦v, q⟧` has unit determinant as soon as its constant-term matrix
has determinant `1`. -/
theorem exAM_rk_isUnit_det {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (M : Matrix n n (MvPowerSeries (Fin 2) R))
    (h : (M.map (MvPowerSeries.constantCoeff (R := R) (σ := Fin 2))).det = 1) :
    IsUnit M.det := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, h]
  exact isUnit_one

/-- The determinant of `𝓑(v, 0, 1)` is a unit of `R⟦v, q⟧` (its constant term is
`det A₀ = 1`). -/
theorem exAM_B1_isUnit (R : Type*) [CommRing R] :
    IsUnit (exAM_B1 (MvPowerSeries (Fin 2) R) (MvPowerSeries.X 0)).det := by
  apply exAM_rk_isUnit_det
  rw [exAM_rk_B1_map, MvPowerSeries.constantCoeff_X, exAM_rk_B1_zero, exAL_det_A0]

/-- The determinant of `B_L` is a unit of `R⟦v, q⟧` (tex l.4067: all inverses exist in the
formal ring since their constant matrix is invertible). -/
theorem exAM_BL_isUnit (R : Type*) [CommRing R] (L : ℕ) [NeZero L] :
    IsUnit (exAM_BL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1)).det := by
  apply exAM_rk_isUnit_det
  rw [exAM_rk_BL_map, MvPowerSeries.constantCoeff_X, MvPowerSeries.constantCoeff_X,
    exAM_rk_BL_zero, exAM_rk_det_AL_zero]

/-- The determinant of `C_L` is a unit of `R⟦v, q⟧` (tex l.4067). -/
theorem exAM_CL_isUnit (R : Type*) [CommRing R] (L : ℕ) [NeZero L] :
    IsUnit (exAM_CL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1)).det := by
  apply exAM_rk_isUnit_det
  rw [exAM_rk_CL_map, MvPowerSeries.constantCoeff_X, MvPowerSeries.constantCoeff_X,
    exAM_rk_CL_zero, exAM_rk_det_AL_zero]

/-! ### The onsite matrix `a(v)` -/

/-- The intercell matrix `∑_i (E_{a_i b_i} - E_{b_i a_i})` is skew-symmetric with zero
diagonal. -/
theorem exAM_rk_hop_isAlt (R : Type*) [CommRing R] : cubAI_IsAlt (exAM_hop R) := by
  refine ⟨fun α β ↦ ?_, fun α ↦ ?_⟩
  · rw [exAM_rk_hop_apply, exAM_rk_hop_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_sub]
    congr 1 <;> exact if_congr and_comm rfl rfl
  · rw [exAM_rk_hop_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 : ¬(α = exAL_out i ∧ α = exAL_in i) := fun h ↦ exAL_out_ne_in i i (h.1.symm.trans h.2)
    have h2 : ¬(α = exAL_in i ∧ α = exAL_out i) := fun h ↦ exAL_out_ne_in i i (h.2.symm.trans h.1)
    simp only [h1, h2, ↓reduceIte, sub_self]

/-- `𝓑(v, 0, 1)` is skew-symmetric with zero diagonal. -/
theorem exAM_rk_B1_isAlt (R : Type*) [CommRing R] (v : R) : cubAI_IsAlt (exAM_B1 R v) := by
  have h0 := exAL_A0_isAlt R
  have h1 := exAM_rk_hop_isAlt R
  refine ⟨fun α β ↦ ?_, fun α ↦ ?_⟩
  · simp only [exAM_B1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h0.1 α β, h1.1 α β]
    ring
  · simp only [exAM_B1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h0.2 α, h1.2 α,
      mul_zero, add_zero]

/-- The matrix `a(v) = 𝓑(v, 0, 1)⁻¹` is alternating (the inverse of an alternating matrix is
alternating, over every commutative ring in which the determinant is a unit; tex l.4076). -/
theorem exAM_a_isAlt (R : Type*) [CommRing R] (v : R) (h : IsUnit (exAM_B1 R v).det) :
    cubAI_IsAlt (exAM_a R v) :=
  exAM_rk_inv_isAlt _ (exAM_rk_B1_isAlt R v) h

/-- `a_{ss}(v) = 0`, `s = 13` (tex l.4076). -/
theorem exAM_a_ss (R : Type*) [CommRing R] (v : R) (h : IsUnit (exAM_B1 R v).det) :
    exAM_a R v 13 13 = 0 :=
  (exAM_a_isAlt R v h).2 13

/-- `E_{ss} a E_{ss} = a_{ss} E_{ss} = 0`. -/
theorem exAM_rk_EaE (R : Type*) [CommRing R] (v : R) (h : IsUnit (exAM_B1 R v).det) :
    exAM_Ess R * exAM_a R v * exAM_Ess R = 0 := by
  rw [exAM_Ess, Matrix.single_mul_mul_single, exAM_a_ss R v h, mul_zero, zero_mul,
    Matrix.single_zero]

/-- The entries of `M E_{ss} N`: `(M E_{ss} N)_{αβ} = M_{αs} N_{sβ}`. -/
theorem exAM_rk_MEN_apply (R : Type*) [CommRing R] (M N : Matrix (Fin 22) (Fin 22) R)
    (α β : Fin 22) : (M * exAM_Ess R * N) α β = M α 13 * N 13 β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 13]
  · rw [exAM_Ess, Matrix.mul_single_apply_same, mul_one]
  · intro j _ hj
    rw [exAM_Ess, Matrix.mul_single_apply_of_ne _ _ _ _ _ hj, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `(𝓑(v, 0, 1) - q E_{ss}) (a + q a E_{ss} a) = 1`. -/
theorem exAM_rk_single_mul (R : Type*) [CommRing R] (v q : R)
    (h : IsUnit (exAM_B1 R v).det) :
    (exAM_B1 R v - q • exAM_Ess R) *
      (exAM_a R v + q • (exAM_a R v * exAM_Ess R * exAM_a R v)) = 1 := by
  have h1 : exAM_B1 R v * exAM_a R v = 1 := Matrix.mul_nonsing_inv _ h
  have h2 : exAM_Ess R * (exAM_a R v * exAM_Ess R * exAM_a R v) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, exAM_rk_EaE R v h, Matrix.zero_mul]
  have h3 : exAM_B1 R v * (exAM_a R v * exAM_Ess R * exAM_a R v) =
      exAM_Ess R * exAM_a R v := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, h1, Matrix.mul_smul, h3,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, h2, smul_zero, smul_zero, add_zero]
  abel

/-- The single-cell inverse at `X = 1` after subtracting `q E_{ss}` is `a + q a E_{ss} a`; in
particular its `s` column and its `s` row are those of `a` (tex l.4076). -/
theorem exAM_single_cell (R : Type*) [CommRing R] (v q : R) (h : IsUnit (exAM_B1 R v).det) :
    IsUnit (exAM_B1 R v - q • exAM_Ess R).det ∧
      (exAM_B1 R v - q • exAM_Ess R)⁻¹ =
        exAM_a R v + q • (exAM_a R v * exAM_Ess R * exAM_a R v) ∧
      (∀ α, (exAM_B1 R v - q • exAM_Ess R)⁻¹ α 13 = exAM_a R v α 13) ∧
      ∀ β, (exAM_B1 R v - q • exAM_Ess R)⁻¹ 13 β = exAM_a R v 13 β := by
  have hm := exAM_rk_single_mul R v q h
  have hinv := Matrix.inv_eq_right_inv hm
  have hss := exAM_a_ss R v h
  refine ⟨Matrix.isUnit_det_of_right_inverse hm, hinv, fun α ↦ ?_, fun β ↦ ?_⟩
  · rw [hinv, Matrix.add_apply, Matrix.smul_apply, exAM_rk_MEN_apply, hss, mul_zero,
      smul_zero, add_zero]
  · rw [hinv, Matrix.add_apply, Matrix.smul_apply, exAM_rk_MEN_apply, hss, zero_mul,
      smul_zero, add_zero]

/-! ### The entries of `B_L` and their sums over the cells -/

/-- The entries of `𝓑(v, 0, 1) - q E_{ss}`. -/
theorem exAM_rk_B1E_apply (R : Type*) [CommRing R] (v q : R) (α β : Fin 22) :
    (exAM_B1 R v - q • exAM_Ess R) α β =
      exAL_A0 R α β +
        ∑ i : Fin 3, ((if α = exAL_out i ∧ β = exAL_in i then v else 0) -
          (if α = exAL_in i ∧ β = exAL_out i then v else 0)) -
        (if α = 13 ∧ β = 13 then q else 0) := by
  simp only [exAM_B1, exAM_Ess, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, exAM_rk_hop_apply, Finset.mul_sum, mul_sub, mul_ite, mul_one, mul_zero,
    Matrix.single_apply]
  congr 1
  exact if_congr (and_congr eq_comm eq_comm) rfl rfl

/-- **Explicit form of `B_L`**: the entry from `(u, α)` to `(w, β)` is `(A₀)_{αβ}` if
`u = w`, plus `v` if `(α, β) = (a_i, b_i)` and `w = u + e_i`, minus `v` if
`(α, β) = (b_i, a_i)` and `u = w + e_i`, minus `q` if `α = β = 13` and `u = w`. -/
theorem exAM_rk_BL_apply (R : Type*) [CommRing R] {L : ℕ} [NeZero L] (v q : R)
    (x y : exAL_Vtx L) :
    exAM_BL R L v q x y =
      (if exAL_site x = exAL_site y then exAL_A0 R (exAL_label x) (exAL_label y) else 0) +
        ∑ i : Fin 3,
          ((if exAL_label x = exAL_out i ∧ exAL_label y = exAL_in i ∧
              exAL_site y = exAL_site x + infraUnit L i then v else 0) -
            (if exAL_label x = exAL_in i ∧ exAL_label y = exAL_out i ∧
              exAL_site x = exAL_site y + infraUnit L i then v else 0)) -
        (if exAL_label x = 13 ∧ exAL_label y = 13 ∧ exAL_site y = exAL_site x then q
          else 0) := by
  rw [exAM_BL, exAM_Aloc, Matrix.sub_apply, exAL_AL_apply, Matrix.smul_apply, exAM_Ds,
    Matrix.diagonal_apply]
  simp only [ite_self, sub_self, add_zero]
  congr 1
  by_cases hxy : x = y
  · subst hxy
    by_cases hl : exAL_label x = 13
    · simp [exAM_u, hl]
    · simp [exAM_u, hl]
  · have hn : ¬(exAL_label x = 13 ∧ exAL_label y = 13 ∧ exAL_site y = exAL_site x) :=
      fun h ↦ hxy (exAL_vtx_ext h.2.2.symm (h.1.trans h.2.1.symm))
    simp only [hxy, hn, ↓reduceIte, smul_zero]

/-- A sum over the vertices of the decorated torus is a double sum over labels and cells. -/
theorem exAM_rk_sum_vtx {M : Type*} [AddCommMonoid M] (L : ℕ) [NeZero L]
    (F : exAL_Vtx L → M) :
    ∑ z : exAL_Vtx L, F z = ∑ β : Fin 22, ∑ t : InfraSite L, F (exAL_cell L t β) :=
  Fintype.sum_prod_type_right F

/-- A sum of indicators `[A ∧ B ∧ Q t] c` over `t`, where `Q` has a unique solution, is
`[A ∧ B] c`. -/
theorem exAM_rk_sum_ite {ι M : Type*} [Fintype ι] [AddCommMonoid M] (A B : Prop)
    [Decidable A] [Decidable B] (Q : ι → Prop) [DecidablePred Q] (a : ι)
    (hQ : ∀ t, Q t ↔ t = a) (c : M) :
    ∑ t : ι, (if A ∧ B ∧ Q t then c else 0) = if A ∧ B then c else 0 := by
  classical
  by_cases hAB : A ∧ B
  · rw [Finset.sum_eq_single a]
    · simp only [hAB.1, hAB.2, (hQ a).mpr rfl, and_self, ↓reduceIte]
    · intro t _ ht
      have hn : ¬(A ∧ B ∧ Q t) := fun h ↦ ht ((hQ t).mp h.2.2)
      simp only [hn, ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hn : ∀ t, ¬(A ∧ B ∧ Q t) := fun t h ↦ hAB ⟨h.1, h.2.1⟩
    simp only [hn, hAB, ↓reduceIte, Finset.sum_const_zero]

/-- A sum of indicators `[Q t] c` over `t`, where `Q` has a unique solution, is `c`. -/
theorem exAM_rk_sum_ite_one {ι M : Type*} [Fintype ι] [AddCommMonoid M] (Q : ι → Prop)
    [DecidablePred Q] (a : ι) (hQ : ∀ t, Q t ↔ t = a) (c : M) :
    ∑ t : ι, (if Q t then c else 0) = c := by
  classical
  rw [Finset.sum_eq_single a]
  · simp only [(hQ a).mpr rfl, ↓reduceIte]
  · intro t _ ht
    have hn : ¬Q t := fun h ↦ ht ((hQ t).mp h)
    simp only [hn, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Column sums of `B_L` over the cells**: for a row vertex `x` and a column label `β`, the
sum over the cells `t` of the entries of `B_L` from `x` to `(t, β)` is the entry of
`𝓑(v, 0, 1) - q E_{ss}` between the two labels. -/
theorem exAM_rk_BL_sum_col (R : Type*) [CommRing R] {L : ℕ} [NeZero L] (v q : R)
    (x : exAL_Vtx L) (β : Fin 22) :
    ∑ t : InfraSite L, exAM_BL R L v q x (exAL_cell L t β) =
      (exAM_B1 R v - q • exAM_Ess R) (exAL_label x) β := by
  simp only [exAM_rk_BL_apply, exAM_rk_B1E_apply, exAL_site_cell, exAL_label_cell]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · congr 1
    · exact exAM_rk_sum_ite_one _ (exAL_site x) (fun t ↦ eq_comm) _
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_sub_distrib]
      congr 1
      · exact exAM_rk_sum_ite _ _ _ (exAL_site x + infraUnit L i) (fun t ↦ Iff.rfl) v
      · exact exAM_rk_sum_ite _ _ _ (exAL_site x - infraUnit L i)
          (fun t ↦ by rw [eq_sub_iff_add_eq, eq_comm]) v
  · exact exAM_rk_sum_ite _ _ _ (exAL_site x) (fun t ↦ Iff.rfl) q

/-- **Row sums of `B_L` over the cells**: for a row label `α` and a column vertex `y`, the sum
over the cells `t` of the entries of `B_L` from `(t, α)` to `y` is the entry of
`𝓑(v, 0, 1) - q E_{ss}` between the two labels. -/
theorem exAM_rk_BL_sum_row (R : Type*) [CommRing R] {L : ℕ} [NeZero L] (v q : R)
    (α : Fin 22) (y : exAL_Vtx L) :
    ∑ t : InfraSite L, exAM_BL R L v q (exAL_cell L t α) y =
      (exAM_B1 R v - q • exAM_Ess R) α (exAL_label y) := by
  simp only [exAM_rk_BL_apply, exAM_rk_B1E_apply, exAL_site_cell, exAL_label_cell]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · congr 1
    · exact exAM_rk_sum_ite_one _ (exAL_site y) (fun t ↦ Iff.rfl) _
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_sub_distrib]
      congr 1
      · exact exAM_rk_sum_ite _ _ _ (exAL_site y - infraUnit L i)
          (fun t ↦ by rw [eq_sub_iff_add_eq, eq_comm]) v
      · exact exAM_rk_sum_ite _ _ _ (exAL_site y + infraUnit L i) (fun t ↦ Iff.rfl) v
  · exact exAM_rk_sum_ite _ _ _ (exAL_site y) (fun t ↦ eq_comm) q

/-! ### The vectors `B_L⁻¹ u` and `uᵗ B_L⁻¹` -/

/-- The `s` column of `(𝓑(v, 0, 1) - q E_{ss}) a` is the `s` column of the identity. -/
theorem exAM_rk_B1E_mul_a (R : Type*) [CommRing R] (v q : R) (h : IsUnit (exAM_B1 R v).det)
    (α : Fin 22) :
    ((exAM_B1 R v - q • exAM_Ess R) * exAM_a R v) α 13 = if α = 13 then 1 else 0 := by
  have h1 : exAM_B1 R v * exAM_a R v = 1 := Matrix.mul_nonsing_inv _ h
  have h2 := exAM_rk_MEN_apply R 1 (exAM_a R v) α 13
  rw [Matrix.one_mul, exAM_a_ss R v h, mul_zero] at h2
  rw [Matrix.sub_mul, h1, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, h2, smul_zero,
    sub_zero, Matrix.one_apply]

/-- The `s` row of `a (𝓑(v, 0, 1) - q E_{ss})` is the `s` row of the identity. -/
theorem exAM_rk_a_mul_B1E (R : Type*) [CommRing R] (v q : R) (h : IsUnit (exAM_B1 R v).det)
    (β : Fin 22) :
    (exAM_a R v * (exAM_B1 R v - q • exAM_Ess R)) 13 β = if β = 13 then 1 else 0 := by
  have h1 : exAM_a R v * exAM_B1 R v = 1 := Matrix.nonsing_inv_mul _ h
  have h2 := exAM_rk_MEN_apply R (exAM_a R v) 1 13 β
  rw [Matrix.mul_one, exAM_a_ss R v h, zero_mul] at h2
  rw [Matrix.mul_sub, h1, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, h2, smul_zero,
    sub_zero, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

/-- `B_L w = u` for the cell-independent vector `w_{(r, α)} = a_{αs}(v)`. -/
theorem exAM_rk_BL_mulVec (R : Type*) [CommRing R] {L : ℕ} [NeZero L] (v q : R)
    (h1 : IsUnit (exAM_B1 R v).det) :
    exAM_BL R L v q *ᵥ (fun x ↦ exAM_a R v (exAL_label x) 13) = exAM_u R L := by
  funext x
  rw [Matrix.mulVec, dotProduct, exAM_rk_sum_vtx]
  simp only [exAL_label_cell]
  rw [exAM_u, ← exAM_rk_B1E_mul_a R v q h1, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← Finset.sum_mul, exAM_rk_BL_sum_col]

/-- `w' B_L = uᵗ` for the cell-independent vector `w'_{(t, β)} = a_{sβ}(v)`. -/
theorem exAM_rk_vecMul_BL (R : Type*) [CommRing R] {L : ℕ} [NeZero L] (v q : R)
    (h1 : IsUnit (exAM_B1 R v).det) :
    (fun y ↦ exAM_a R v 13 (exAL_label y)) ᵥ* exAM_BL R L v q = exAM_u R L := by
  funext y
  rw [Matrix.vecMul, dotProduct, exAM_rk_sum_vtx]
  simp only [exAL_label_cell]
  rw [exAM_u, ← exAM_rk_a_mul_B1E R v q h1, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.mul_sum, exAM_rk_BL_sum_row]

/-- `uᵗ w = 0` for the cell-independent vector `w_{(r, α)} = a_{αs}(v)`: every term is
`a_{ss}(v) = 0`. -/
theorem exAM_rk_u_dot (R : Type*) [CommRing R] (L : ℕ) [NeZero L] (v : R)
    (h1 : IsUnit (exAM_B1 R v).det) :
    exAM_u R L ⬝ᵥ (fun x ↦ exAM_a R v (exAL_label x) 13) = 0 := by
  rw [dotProduct]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [exAM_u]
  split_ifs with hl
  · rw [hl, exAM_a_ss R v h1, mul_zero]
  · rw [zero_mul]

/-- By translation invariance `B_L⁻¹ u` is constant across cells with local value `a_{αs}`,
`uᵗ B_L⁻¹` has local value `a_{sβ}`, and `uᵗ B_L⁻¹ u = 0` (tex l.4077). -/
theorem exAM_BL_inv_u (R : Type*) [CommRing R] {L : ℕ} [NeZero L] (v q : R)
    (h1 : IsUnit (exAM_B1 R v).det) (hB : IsUnit (exAM_BL R L v q).det) :
    ((exAM_BL R L v q)⁻¹ *ᵥ exAM_u R L = fun x ↦ exAM_a R v (exAL_label x) 13) ∧
      (exAM_u R L ᵥ* (exAM_BL R L v q)⁻¹ = fun y ↦ exAM_a R v 13 (exAL_label y)) ∧
      exAM_u R L ⬝ᵥ ((exAM_BL R L v q)⁻¹ *ᵥ exAM_u R L) = 0 := by
  have hw : (exAM_BL R L v q)⁻¹ *ᵥ exAM_u R L = fun x ↦ exAM_a R v (exAL_label x) 13 := by
    conv_lhs => rw [← exAM_rk_BL_mulVec R v q h1]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]
  refine ⟨hw, ?_, ?_⟩
  · conv_lhs => rw [← exAM_rk_vecMul_BL R v q h1]
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hB, Matrix.vecMul_one]
  · rw [hw, exAM_rk_u_dot R L v h1]

/-! ### The rank-one inverse identity -/

/-- The rank-one inverse identity, equation `field:rank-one` (tex l.4078-4080), over every
commutative ring in which `𝓑(v, 0, 1)` and `B_L` are invertible: `C_L` is invertible and
`(C_L⁻¹)_{(r,α),(t,β)} = (B_L⁻¹)_{(r,α),(t,β)} - q a_{αs}(v) a_{sβ}(v)`. -/
theorem exAM_rank_one_gen (R : Type*) [CommRing R] {L : ℕ} [NeZero L] (v q : R)
    (h1 : IsUnit (exAM_B1 R v).det) (hB : IsUnit (exAM_BL R L v q).det) :
    IsUnit (exAM_CL R L v q).det ∧
      ∀ x y, (exAM_CL R L v q)⁻¹ x y =
        (exAM_BL R L v q)⁻¹ x y -
          q * exAM_a R v (exAL_label x) 13 * exAM_a R v 13 (exAL_label y) := by
  have hm : exAM_CL R L v q * ((exAM_BL R L v q)⁻¹ -
      q • Matrix.vecMulVec (fun x : exAL_Vtx L ↦ exAM_a R v (exAL_label x) 13)
        (fun y : exAL_Vtx L ↦ exAM_a R v 13 (exAL_label y))) = 1 := by
    rw [exAM_CL, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_nonsing_inv _ hB,
      Matrix.mul_smul, Matrix.mul_vecMulVec, exAM_rk_BL_mulVec R v q h1, Matrix.smul_mul,
      Matrix.vecMulVec_mul, (exAM_BL_inv_u R v q h1 hB).2.1, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.vecMulVec_mul_vecMulVec, exAM_rk_u_dot R L v h1, zero_smul,
      Matrix.vecMulVec_zero, smul_zero, smul_zero, sub_zero]
    abel
  refine ⟨Matrix.isUnit_det_of_right_inverse hm, fun x y ↦ ?_⟩
  rw [Matrix.inv_eq_right_inv hm, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, mul_assoc]

/-- Equation `field:rank-one` in `R_p⟦v, q⟧`, in terms of the two kinds of links. -/
theorem exAM_CLp_inv_apply (p L : ℕ) [NeZero L] (x y : exAL_Vtx L) :
    (exAM_CLp p L)⁻¹ x y =
      exAM_link p L false x y - MvPowerSeries.X 1 * exAM_link p L true x y := by
  have h := (exAM_rank_one_gen (exAM_Sp p) (L := L) (MvPowerSeries.X 0) (MvPowerSeries.X 1)
    (exAM_B1_isUnit (ZMod (2 ^ p))) (exAM_BL_isUnit (ZMod (2 ^ p)) L)).2 x y
  rw [exAM_CLp, h, mul_assoc]
  simp only [exAM_link, exAM_BLp, exAM_ap, Bool.false_eq_true, ↓reduceIte]

/-! ### The symbol -/

/-- A matrix-unit entry `[a = α ∧ b = β] c X^r` is the monomial `([α = a ∧ β = b] c) X^r`. -/
theorem exAM_rk_single_ite (R : Type*) [CommRing R] (r : Fin 3 → ℤ) (a b α β : Fin 22)
    (c : R) :
    (if a = α ∧ b = β then (AddMonoidAlgebra.single r c : exAM_Lau R) else 0) =
      AddMonoidAlgebra.single r (if α = a ∧ β = b then c else 0) := by
  by_cases h : α = a ∧ β = b
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ↓reduceIte]
  · have h2 : ¬(a = α ∧ b = β) := fun h3 ↦ h ⟨h3.1.symm, h3.2.symm⟩
    simp only [h, h2, ↓reduceIte, AddMonoidAlgebra.single_zero]

/-- **The entries of the symbol** `𝓑(v, q, X)` for constant weights `v, q`:
`𝓑_{αβ} = (A₀)_{αβ} + ∑_i ([(α, β) = (a_i, b_i)] v X_i - [(α, β) = (b_i, a_i)] v X_i⁻¹)
- [α = β = 13] q`. -/
theorem exAM_rk_symbol_apply (R : Type*) [CommRing R] (v q : R) (α β : Fin 22) :
    exAM_symbol R (AddMonoidAlgebra.single 0 v) (AddMonoidAlgebra.single 0 q) α β =
      AddMonoidAlgebra.single 0 (exAL_A0 R α β) +
        ∑ i : Fin 3,
          (AddMonoidAlgebra.single (cubAK_unit i)
              (if α = exAL_out i ∧ β = exAL_in i then v else 0) -
            AddMonoidAlgebra.single (-cubAK_unit i)
              (if α = exAL_in i ∧ β = exAL_out i then v else 0)) -
        AddMonoidAlgebra.single 0 (if α = 13 ∧ β = 13 then q else 0) := by
  have hA : exAL_A0 (exAM_Lau R) α β = AddMonoidAlgebra.single 0 (exAL_A0 R α β) := by
    rw [← exAL_A0_map (AddMonoidAlgebra.singleZeroRingHom (R := R) (M := Fin 3 → ℤ))]
    rfl
  simp only [exAM_symbol, exAM_Ess, exAM_mono, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.single_apply, smul_eq_mul, hA, Finset.mul_sum,
    mul_sub, mul_ite, mul_zero, AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
    exAM_rk_single_ite]

/-- The image of the coefficient function of an entry of the symbol under an additive map
`T`, in terms of the images of the monomials. -/
theorem exAM_rk_symbol_hom (R : Type*) [CommRing R] (v q : R) (α β : Fin 22)
    (T : ((Fin 3 → ℤ) →₀ R) →+ R) :
    T (exAM_symbol R (AddMonoidAlgebra.single 0 v) (AddMonoidAlgebra.single 0 q) α β).coeff =
      T (Finsupp.single 0 (exAL_A0 R α β)) +
        ∑ i : Fin 3,
          (T (Finsupp.single (cubAK_unit i)
              (if α = exAL_out i ∧ β = exAL_in i then v else 0)) -
            T (Finsupp.single (-cubAK_unit i)
              (if α = exAL_in i ∧ β = exAL_out i then v else 0))) -
        T (Finsupp.single 0 (if α = 13 ∧ β = 13 then q else 0)) := by
  rw [exAM_rk_symbol_apply]
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum,
    AddMonoidAlgebra.coeff_single, map_add, map_sub, map_sum]

/-- An indicator of three conditions as a nested indicator. -/
theorem exAM_rk_ite_ite {M : Type*} [Zero M] (A B C D : Prop) [Decidable A] [Decidable B]
    [Decidable C] [Decidable D] (h : C ↔ D) (c : M) :
    (if A ∧ B ∧ C then c else 0) = if D then (if A ∧ B then c else 0) else 0 := by
  by_cases hD : D <;> by_cases hA : A <;> by_cases hB : B <;> simp [h, hD, hA, hB]

/-- The symbol of `B_L` is `𝓑(v, q, X)` (tex l.4073): the entry of `B_L` from `(u, α)` to
`(w, β)` is the sum of the coefficients of `X^r` in `𝓑_{αβ}` over the displacements `r`
congruent to `w - u` modulo `L`. -/
theorem exAM_BL_symbol (R : Type*) [CommRing R] {L : ℕ} [NeZero L] (v q : R)
    (x y : exAL_Vtx L) :
    exAM_BL R L v q x y =
      Finsupp.mapDomain (cubAK_pd_red L)
        (exAM_symbol R (AddMonoidAlgebra.single 0 v) (AddMonoidAlgebra.single 0 q)
          (exAL_label x) (exAL_label y)).coeff (exAL_site y - exAL_site x) := by
  have h := exAM_rk_symbol_hom R v q (exAL_label x) (exAL_label y)
    ((Finsupp.applyAddHom (exAL_site y - exAL_site x)).comp
      (Finsupp.mapDomain.addMonoidHom (cubAK_pd_red L)))
  simp only [AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.applyAddHom_apply, Finsupp.mapDomain_single, Finsupp.single_apply, map_zero,
    map_neg, cubAK_pd_red_unit] at h
  have h0 : (0 : InfraSite L) = exAL_site y - exAL_site x ↔ exAL_site x = exAL_site y := by
    rw [eq_comm, sub_eq_zero, eq_comm]
  have h0' : exAL_site y = exAL_site x ↔ (0 : InfraSite L) = exAL_site y - exAL_site x := by
    rw [eq_comm, h0]
  have hp : ∀ i : Fin 3, exAL_site y = exAL_site x + infraUnit L i ↔
      infraUnit L i = exAL_site y - exAL_site x := fun i ↦ by
    rw [eq_sub_iff_add_eq, add_comm, eq_comm]
  have hm : ∀ i : Fin 3, exAL_site x = exAL_site y + infraUnit L i ↔
      -infraUnit L i = exAL_site y - exAL_site x := fun i ↦ by
    rw [neg_eq_iff_eq_neg, neg_sub, eq_sub_iff_add_eq, eq_comm, add_comm]
  rw [h, exAM_rk_BL_apply]
  congr 1
  · congr 1
    · exact if_congr h0.symm rfl rfl
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [exAM_rk_ite_ite _ _ _ _ (hp i), exAM_rk_ite_ite _ _ _ _ (hm i)]
  · exact exAM_rk_ite_ite _ _ _ _ h0' q

/-- The symbol at `X = 1` (the sum of the coefficients of each entry) is
`𝓑(v, 0, 1) - q E_{ss}` (tex l.4076). -/
theorem exAM_symbol_one (R : Type*) [CommRing R] (v q : R) (α β : Fin 22) :
    ((exAM_symbol R (AddMonoidAlgebra.single 0 v) (AddMonoidAlgebra.single 0 q) α β).coeff.sum
        fun _ c ↦ c) = (exAM_B1 R v - q • exAM_Ess R) α β := by
  have h := exAM_rk_symbol_hom R v q α β
    (Finsupp.liftAddHom fun _ : Fin 3 → ℤ ↦ AddMonoidHom.id R)
  simp only [Finsupp.liftAddHom_apply, AddMonoidHom.id_apply, Finsupp.sum_single_index] at h
  rw [exAM_rk_B1E_apply]
  exact h

end Ising3D
