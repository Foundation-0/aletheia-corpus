import Ising.PaperII.MagneticField.NormalForms.Definitions

/-!
# Stage ExAM: periodization of matrices over a Laurent ring, and the light cone (helpers)

Ring-generic helpers for the periodization of `B_L⁻¹` (tex l.4081-4082), over a commutative
coefficient ring `R` (used with `R = ℤ[q]`); a port of the zero-field stage AK
(`CubAKPeriod.lean`, `CubAKGreen.lean`) to the 22-label gadget with coefficients in `R`.

* `exAM_pd_per R L`: the periodization ring homomorphism
  `M₂₂(R[X₁^{±1}, X₂^{±1}, X₃^{±1}]) → M_{𝒟_L}(R)` (the quotient `X_i^L = 1` followed by the
  block regular representation of the torus group ring `R[(ℤ/L)³]`); its entry from `(u, α)`
  to `(t, β)` is the sum of the coefficients of `M_{αβ}` over the displacements congruent to
  `t - u` modulo `L` (`exAM_pd_per_apply`, `exAM_pd_fibre`).
* `exAM_pd_BL_apply`, `exAM_pd_BL_map`: the explicit entries of `B_L(v, q)` and its
  compatibility with ring homomorphisms.
* `exAM_pd_BL_X`: over `R⟦z⟧`, `B_L(z, q₀) = P + z Q` with `P` the periodization of
  `A₀ - q₀ E_{ss}` and `Q` the periodization of the intercell part `exAM_pd_hopLau` of the
  symbol.
* `exAM_pd_BL_inv_coeffMat`: if `N (A₀ - q₀ E_{ss}) = 1` over the Laurent ring, then `B_L(z, q₀)`
  is invertible over `R⟦z⟧` and `[z^ν] B_L⁻¹` is the periodization of `(-N 𝒜₁)^ν N`.
* `exAM_pd_cone`, `exAM_pd_cone_geom`: the light cone; if the entries of `N` are constants, the
  entries of `(-N 𝒜₁)^ν N` only contain monomials `X^r` with `‖r‖₁ ≤ ν`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

section Generic

variable (R : Type*) [CommRing R]

/-! ### The quotient `X_i^L = 1` and the block regular representation -/

/-- A sum over the vertices `(s, γ)` of the decorated torus is a double sum over cells and
labels. -/
theorem exAM_pd_sum_vtx (L : ℕ) [NeZero L] (F : exAL_Vtx L → R) :
    ∑ z : exAL_Vtx L, F z = ∑ s : InfraSite L, ∑ γ : Fin 22, F (exAL_cell L s γ) :=
  Fintype.sum_prod_type F

/-- The block regular representation of a `22 × 22` matrix `M` over the torus group ring
`R[(ℤ/L)³]`: the entry from `(u, α)` to `(t, β)` is the coefficient of `X^{t-u}` in `M_{αβ}`. -/
def exAM_pd_regFun (L : ℕ) (M : Matrix (Fin 22) (Fin 22) (AddMonoidAlgebra R (InfraSite L))) :
    Matrix (exAL_Vtx L) (exAL_Vtx L) R :=
  Matrix.of fun x y ↦ (M (exAL_label x) (exAL_label y)).coeff (exAL_site y - exAL_site x)

/-- The entries of the block regular representation. -/
theorem exAM_pd_regFun_apply (L : ℕ)
    (M : Matrix (Fin 22) (Fin 22) (AddMonoidAlgebra R (InfraSite L))) (x y : exAL_Vtx L) :
    exAM_pd_regFun R L M x y =
      (M (exAL_label x) (exAL_label y)).coeff (exAL_site y - exAL_site x) := rfl

/-- The block regular representation is multiplicative: the convolution over the finite group
`(ℤ/L)³` becomes the matrix product over the cells. -/
theorem exAM_pd_regFun_mul (L : ℕ) [NeZero L]
    (M N : Matrix (Fin 22) (Fin 22) (AddMonoidAlgebra R (InfraSite L))) :
    exAM_pd_regFun R L (M * N) = exAM_pd_regFun R L M * exAM_pd_regFun R L N := by
  ext x y
  rw [Matrix.mul_apply, exAM_pd_sum_vtx]
  simp only [exAM_pd_regFun_apply, Matrix.mul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_mul_apply_left, exAL_site_cell,
    exAL_label_cell]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  refine (Fintype.sum_equiv (Equiv.addRight (exAL_site x)) _ _ fun t ↦ ?_)
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  congr 2
  abel

/-- The block regular representation sends the identity to the identity. -/
theorem exAM_pd_regFun_one (L : ℕ) [NeZero L] :
    exAM_pd_regFun R L 1 = 1 := by
  ext x y
  rw [exAM_pd_regFun_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hl : exAL_label x = exAL_label y
  · by_cases hs : exAL_site x = exAL_site y
    · have hxy : x = y := exAL_vtx_ext hs hl
      simp [hxy, AddMonoidAlgebra.one_def]
    · have hxy : x ≠ y := fun h ↦ hs (h ▸ rfl)
      have hne : (0 : InfraSite L) ≠ exAL_site y - exAL_site x := by
        intro h; exact hs (sub_eq_zero.mp h.symm).symm
      simp [hl, hxy, AddMonoidAlgebra.one_def, hne]
  · have hxy : x ≠ y := fun h ↦ hl (h ▸ rfl)
    simp [hl, hxy]

/-- The block regular representation `M_{22}(R[(ℤ/L)³]) → M_{𝒟_L}(R)` as a ring
homomorphism. -/
noncomputable def exAM_pd_reg (L : ℕ) [NeZero L] :
    Matrix (Fin 22) (Fin 22) (AddMonoidAlgebra R (InfraSite L)) →+*
      Matrix (exAL_Vtx L) (exAL_Vtx L) R where
  toFun := exAM_pd_regFun R L
  map_one' := exAM_pd_regFun_one R L
  map_mul' := exAM_pd_regFun_mul R L
  map_zero' := by ext x y; rfl
  map_add' M N := by ext x y; rfl

/-- The quotient `R[X^{±1}] → R[(ℤ/L)³]` by the relations `X_i^L = 1`. -/
noncomputable def exAM_pd_quot (L : ℕ) : exAM_Lau R →+* AddMonoidAlgebra R (InfraSite L) :=
  AddMonoidAlgebra.mapDomainRingHom R (cubAK_pd_red L)

/-- The periodization ring homomorphism `M_{22}(R[X^{±1}]) → M_{𝒟_L}(R)`: the quotient
`X_i^L = 1` entrywise, followed by the block regular representation. -/
noncomputable def exAM_pd_per (L : ℕ) [NeZero L] :
    Matrix (Fin 22) (Fin 22) (exAM_Lau R) →+* Matrix (exAL_Vtx L) (exAL_Vtx L) R :=
  (exAM_pd_reg R L).comp (exAM_pd_quot R L).mapMatrix

/-- The entry from `(u, α)` to `(t, β)` of the periodization of `M` is the sum of the
coefficients of `M_{αβ}` over the displacements congruent to `t - u` modulo `L`. -/
theorem exAM_pd_per_apply (L : ℕ) [NeZero L] (M : Matrix (Fin 22) (Fin 22) (exAM_Lau R))
    (x y : exAL_Vtx L) :
    exAM_pd_per R L M x y = (Finsupp.mapDomain (cubAK_pd_red L)
      (M (exAL_label x) (exAL_label y)).coeff) (exAL_site y - exAL_site x) := by
  rfl

/-- The periodization of the matrix unit `c X^r E_{ab}`: the entry from `(u, α)` to `(t, β)` is
`c` if `(α, β) = (a, b)` and `r ≡ t - u` modulo `L`, and `0` otherwise. -/
theorem exAM_pd_per_single (L : ℕ) [NeZero L] (a b : Fin 22) (r : Fin 3 → ℤ) (c : R)
    (x y : exAL_Vtx L) :
    exAM_pd_per R L (Matrix.single a b (AddMonoidAlgebra.single r c)) x y =
      if exAL_label x = a ∧ exAL_label y = b ∧
        cubAK_pd_red L r = exAL_site y - exAL_site x then c else 0 := by
  rw [exAM_pd_per_apply, Matrix.single_apply]
  by_cases h : a = exAL_label x ∧ b = exAL_label y
  · obtain ⟨rfl, rfl⟩ := h
    simp [AddMonoidAlgebra.coeff_single, Finsupp.mapDomain_single,
      Finsupp.single_apply]
  · have hn : ¬(exAL_label x = a ∧ exAL_label y = b ∧
        cubAK_pd_red L r = exAL_site y - exAL_site x) := fun hc ↦ h ⟨hc.1.symm, hc.2.1.symm⟩
    simp only [h, hn, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.mapDomain_zero,
      Finsupp.coe_zero, Pi.zero_apply]

/-! ### The periodization of the symbol -/

/-- The entries of `A₀` over the Laurent ring are constants. -/
theorem exAM_pd_A0_lau (α β : Fin 22) :
    exAL_A0 (exAM_Lau R) α β = AddMonoidAlgebra.single 0 (exAL_A0 R α β) := by
  simp only [exAL_A0, Matrix.of_apply]
  split_ifs
  · rfl
  · rw [AddMonoidAlgebra.single_neg]; rfl
  · rw [AddMonoidAlgebra.single_zero]

/-- The periodization of `A₀` is the block-diagonal copy of `A₀`. -/
theorem exAM_pd_per_A0 (L : ℕ) [NeZero L] (x y : exAL_Vtx L) :
    exAM_pd_per R L (exAL_A0 (exAM_Lau R)) x y =
      if exAL_site x = exAL_site y then exAL_A0 R (exAL_label x) (exAL_label y) else 0 := by
  rw [exAM_pd_per_apply, exAM_pd_A0_lau, AddMonoidAlgebra.coeff_single,
    Finsupp.mapDomain_single, Finsupp.single_apply, map_zero]
  exact if_congr (by rw [eq_comm, sub_eq_zero, eq_comm]) rfl rfl

/-- The intercell part `∑_i (X_i E_{a_i b_i} - X_i⁻¹ E_{b_i a_i})` of the symbol. -/
noncomputable def exAM_pd_hopLau : Matrix (Fin 22) (Fin 22) (exAM_Lau R) :=
  ∑ i : Fin 3, (Matrix.single (exAL_out i) (exAL_in i) (exAM_mono R (cubAK_unit i)) -
    Matrix.single (exAL_in i) (exAL_out i) (exAM_mono R (-cubAK_unit i)))

/-- The periodization of the intercell part of the symbol: `+1` on the oriented intercell
edges `(u, a_i) → (u + e_i, b_i)` and `-1` on their reversals. -/
theorem exAM_pd_per_hopLau (L : ℕ) [NeZero L] (x y : exAL_Vtx L) :
    exAM_pd_per R L (exAM_pd_hopLau R) x y =
      ∑ i : Fin 3,
        ((if exAL_label x = exAL_out i ∧ exAL_label y = exAL_in i ∧
            exAL_site y = exAL_site x + infraUnit L i then 1 else 0) -
          (if exAL_label x = exAL_in i ∧ exAL_label y = exAL_out i ∧
            exAL_site x = exAL_site y + infraUnit L i then 1 else 0)) := by
  rw [exAM_pd_hopLau, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sub, Matrix.sub_apply, exAM_mono, exAM_mono, exAM_pd_per_single,
    exAM_pd_per_single, map_neg, cubAK_pd_red_unit]
  congr 1
  · refine if_congr (and_congr Iff.rfl (and_congr Iff.rfl ?_)) rfl rfl
    rw [eq_sub_iff_add_eq, add_comm, eq_comm]
  · refine if_congr (and_congr Iff.rfl (and_congr Iff.rfl ?_)) rfl rfl
    rw [neg_eq_iff_eq_neg, neg_sub, eq_sub_iff_add_eq, eq_comm, add_comm]

/-! ### The matrix `B_L` and its inverse over `R⟦z⟧` -/

/-- **Explicit form of `B_L(v, q)`**: the entry from `(u, α)` to `(w, β)` is `(A₀)_{αβ}` if
`u = w`, plus `v` if `(α, β) = (a_i, b_i)` and `w = u + e_i`, minus `v` if
`(α, β) = (b_i, a_i)` and `u = w + e_i`, minus `q` if `α = β = 13` and `u = w`. -/
theorem exAM_pd_BL_apply (L : ℕ) [NeZero L] (v q : R) (x y : exAL_Vtx L) :
    exAM_BL R L v q x y =
      (if exAL_site x = exAL_site y then exAL_A0 R (exAL_label x) (exAL_label y) else 0) +
        ∑ i : Fin 3,
          ((if exAL_label x = exAL_out i ∧ exAL_label y = exAL_in i ∧
              exAL_site y = exAL_site x + infraUnit L i then v else 0) -
            (if exAL_label x = exAL_in i ∧ exAL_label y = exAL_out i ∧
              exAL_site x = exAL_site y + infraUnit L i then v else 0)) -
        (if exAL_label x = 13 ∧ exAL_label y = 13 ∧ exAL_site x = exAL_site y then q
          else 0) := by
  rw [exAM_BL, exAM_Aloc, Matrix.sub_apply, exAL_AL_apply, Matrix.smul_apply, exAM_Ds,
    Matrix.diagonal_apply, exAM_u]
  simp only [ite_self, sub_self, add_zero, smul_eq_mul]
  congr 1
  by_cases hxy : x = y
  · subst hxy
    by_cases h : exAL_label x = 13 <;> simp [h]
  · have hn : ¬(exAL_label x = 13 ∧ exAL_label y = 13 ∧ exAL_site x = exAL_site y) :=
      fun hc ↦ hxy (exAL_vtx_ext hc.2.2 (hc.1.trans hc.2.1.symm))
    simp only [hxy, hn, ↓reduceIte, mul_zero]

/-- The compatibility of `B_L(v, q)` with ring homomorphisms. -/
theorem exAM_pd_BL_map {S : Type*} [CommRing S] (f : R →+* S) (L : ℕ) [NeZero L] (v q : R) :
    (exAM_BL R L v q).map f = exAM_BL S L (f v) (f q) := by
  ext x y
  rw [Matrix.map_apply, exAM_pd_BL_apply, exAM_pd_BL_apply, ← exAL_A0_map f]
  simp only [Matrix.map_apply, map_sub, map_add, map_sum, apply_ite f, map_zero]

/-- Over `R⟦z⟧`, `B_L(z, q₀) = P + z Q` with `P` the periodization of `A₀ - q₀ E_{ss}` and `Q`
the periodization of the intercell part of the symbol. -/
theorem exAM_pd_BL_X (L : ℕ) [NeZero L] (q₀ : R) :
    exAM_BL (PowerSeries R) L PowerSeries.X (PowerSeries.C q₀) =
      (exAM_pd_per R L (exAL_A0 (exAM_Lau R) -
          Matrix.single 13 13 (AddMonoidAlgebra.single 0 q₀))).map PowerSeries.C +
        (PowerSeries.X : PowerSeries R) • (exAM_pd_per R L (exAM_pd_hopLau R)).map
          PowerSeries.C := by
  refine Matrix.ext fun x y ↦ ?_
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply,
    exAM_pd_BL_apply, map_sub, Matrix.sub_apply, exAM_pd_per_A0, exAM_pd_per_single,
    exAM_pd_per_hopLau, ← exAL_A0_map (PowerSeries.C (R := R))]
  have hc : (cubAK_pd_red L 0 = exAL_site y - exAL_site x) ↔ exAL_site x = exAL_site y := by
    rw [map_zero, eq_comm, sub_eq_zero, eq_comm]
  simp only [hc]
  simp only [Matrix.map_apply, smul_eq_mul, map_sum, map_sub, Finset.mul_sum, mul_sub,
    mul_ite, mul_one, mul_zero, apply_ite PowerSeries.C, map_zero, map_one]
  abel

/-- `B_L(z, q₀)` is invertible over `R⟦z⟧` when `A₀ - q₀ E_{ss}` has a left inverse `N` over
the Laurent ring, and the coefficient of `z^ν` of its inverse is the periodization of
`(-N 𝒜₁)^ν N` (geometric expansion). -/
theorem exAM_pd_BL_inv_coeffMat (L : ℕ) [NeZero L] (q₀ : R)
    (N : Matrix (Fin 22) (Fin 22) (exAM_Lau R))
    (hN : N * (exAL_A0 (exAM_Lau R) -
      Matrix.single 13 13 (AddMonoidAlgebra.single 0 q₀)) = 1) (ν : ℕ) :
    exAM_BL (PowerSeries R) L PowerSeries.X (PowerSeries.C q₀) *
        (exAM_BL (PowerSeries R) L PowerSeries.X (PowerSeries.C q₀))⁻¹ = 1 ∧
      ((exAM_BL (PowerSeries R) L PowerSeries.X (PowerSeries.C q₀))⁻¹).map
          (PowerSeries.coeff ν) =
        exAM_pd_per R L ((-(N * exAM_pd_hopLau R)) ^ ν * N) := by
  have hB : exAM_pd_per R L N * exAM_pd_per R L (exAL_A0 (exAM_Lau R) -
      Matrix.single 13 13 (AddMonoidAlgebra.single 0 q₀)) = 1 := by
    rw [← map_mul, hN, map_one]
  have hdet : IsUnit (exAM_BL (PowerSeries R) L PowerSeries.X (PowerSeries.C q₀)).det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply,
      exAM_pd_BL_X]
    have hc : ((exAM_pd_per R L (exAL_A0 (exAM_Lau R) -
          Matrix.single 13 13 (AddMonoidAlgebra.single 0 q₀))).map PowerSeries.C +
        (PowerSeries.X : PowerSeries R) • (exAM_pd_per R L (exAM_pd_hopLau R)).map
          PowerSeries.C).map PowerSeries.constantCoeff =
        exAM_pd_per R L (exAL_A0 (exAM_Lau R) -
          Matrix.single 13 13 (AddMonoidAlgebra.single 0 q₀)) := by
      refine Matrix.ext fun x y ↦ ?_
      simp [Matrix.map_apply]
    rw [hc]
    exact Matrix.isUnit_det_of_left_inverse hB
  have hG := Matrix.mul_nonsing_inv _ hdet
  refine ⟨hG, ?_⟩
  have hG2 : ((exAM_pd_per R L (exAL_A0 (exAM_Lau R) -
          Matrix.single 13 13 (AddMonoidAlgebra.single 0 q₀))).map PowerSeries.C +
        (PowerSeries.X : PowerSeries R) • (exAM_pd_per R L (exAM_pd_hopLau R)).map
          PowerSeries.C) *
      (exAM_BL (PowerSeries R) L PowerSeries.X (PowerSeries.C q₀))⁻¹ = 1 := by
    rw [← exAM_pd_BL_X]
    exact hG
  rw [cubAK_coeff_inv_geom _ _ _ hB _ hG2 ν, map_mul, map_pow, map_neg, map_mul]

/-! ### Fibres of the reduction modulo `L` -/

/-- The coefficient at `d ∈ (ℤ/L)³` of the reduction of `f` is the sum of `f` over the fibre
`{r ∈ ℤ³ : r ≡ d mod L}`. -/
theorem exAM_pd_mapDomain_apply (L : ℕ) (f : (Fin 3 → ℤ) →₀ R) (d : InfraSite L) :
    Finsupp.mapDomain (cubAK_pd_red L) f d = ∑ᶠ r ∈ {r | cubAK_pd_red L r = d}, f r := by
  classical
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset
    ({r | cubAK_pd_red L r = d}.indicator f) (s := f.support)
    (fun r hr ↦ Finsupp.mem_support_iff.mpr fun h ↦ hr (by simp [Set.indicator_apply, h]))]
  simp only [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.single_apply, Set.indicator_apply,
    Set.mem_ofPred_eq]
  rfl

/-- The coefficient of `X^{t-u}` in the reduction modulo `X_i^L = 1` of a Laurent polynomial
`f` is the sum of its coefficients at the windings `t - u + L w`, `w ∈ ℤ³`, finitely many of
which are nonzero. -/
theorem exAM_pd_fibre (L : ℕ) [NeZero L] (u t : InfraSite L) (f : exAM_Lau R) :
    (Function.support fun w : Fin 3 → ℤ ↦
        f.coeff (fun i ↦ ((t i).val : ℤ) - (u i).val + L * w i)).Finite ∧
      Finsupp.mapDomain (cubAK_pd_red L) f.coeff (t - u) =
        ∑ᶠ w : Fin 3 → ℤ, f.coeff (fun i ↦ ((t i).val : ℤ) - (u i).val + L * w i) := by
  have hinj := cubAK_pd_wind_injective L u t
  constructor
  · have hfin : (Function.support f.coeff).Finite := by
      rw [Finsupp.fun_support_eq]
      exact Finset.finite_toSet _
    exact (hfin.preimage hinj.injOn).subset fun w hw ↦ hw
  · rw [exAM_pd_mapDomain_apply, ← cubAK_pd_wind_range L u t, finsum_mem_range hinj]

/-! ### The light cone -/

/-- A Laurent polynomial `f` lies in the cone of radius `k` if every monomial `X^r` occurring in
`f` has `‖r‖₁ = ∑ |r_i| ≤ k`. -/
def exAM_pd_cone (k : ℕ) (f : exAM_Lau R) : Prop :=
  ∀ r ∈ f.coeff.support, ∑ i, |r i| ≤ (k : ℤ)

variable {R}

/-- The zero polynomial lies in every cone. -/
theorem exAM_pd_cone_zero (k : ℕ) : exAM_pd_cone R k 0 := by
  intro r hr
  simp at hr

/-- The cone of radius `k` is closed under addition. -/
theorem exAM_pd_cone_add {k : ℕ} {f g : exAM_Lau R} (hf : exAM_pd_cone R k f)
    (hg : exAM_pd_cone R k g) : exAM_pd_cone R k (f + g) := by
  classical
  intro r hr
  rw [AddMonoidAlgebra.coeff_add] at hr
  rcases Finset.mem_union.1 (Finsupp.support_add hr) with h | h
  · exact hf r h
  · exact hg r h

/-- The cone of radius `k` is closed under negation. -/
theorem exAM_pd_cone_neg {k : ℕ} {f : exAM_Lau R} (hf : exAM_pd_cone R k f) :
    exAM_pd_cone R k (-f) := by
  intro r hr
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.support_neg] at hr
  exact hf r hr

/-- The cone of radius `k` is closed under finite sums. -/
theorem exAM_pd_cone_sum {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → exAM_Lau R)
    (hf : ∀ i ∈ s, exAM_pd_cone R k (f i)) : exAM_pd_cone R k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exAM_pd_cone_zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact exAM_pd_cone_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Radii add under multiplication, by the triangle inequality `‖x + y‖₁ ≤ ‖x‖₁ + ‖y‖₁`. -/
theorem exAM_pd_cone_mul {a b : ℕ} {f g : exAM_Lau R} (hf : exAM_pd_cone R a f)
    (hg : exAM_pd_cone R b g) : exAM_pd_cone R (a + b) (f * g) := by
  classical
  intro r hr
  obtain ⟨x, hx, y, hy, rfl⟩ :=
    Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset f g hr)
  calc ∑ i, |(x + y) i| ≤ ∑ i, (|x i| + |y i|) :=
        Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)
    _ = ∑ i, |x i| + ∑ i, |y i| := Finset.sum_add_distrib
    _ ≤ (a : ℤ) + b := add_le_add (hf x hx) (hg y hy)
    _ = ((a + b : ℕ) : ℤ) := by push_cast; ring

/-- A single term `c X^r` with `‖r‖₁ ≤ k` lies in the cone of radius `k`. -/
theorem exAM_pd_cone_single (k : ℕ) (r : Fin 3 → ℤ) (c : R) (h : ∑ i, |r i| ≤ (k : ℤ)) :
    exAM_pd_cone R k (AddMonoidAlgebra.single r c) := by
  classical
  intro x hx
  rw [AddMonoidAlgebra.coeff_single] at hx
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx)]
  exact h

/-- Constants lie in the cone of radius `0`. -/
theorem exAM_pd_cone_const (c : R) : exAM_pd_cone R 0 (AddMonoidAlgebra.single 0 c) :=
  exAM_pd_cone_single 0 0 c (by simp)

/-- The cone of radius `0` is closed under multiplication. -/
theorem exAM_pd_cone_mul_zero {f g : exAM_Lau R} (hf : exAM_pd_cone R 0 f)
    (hg : exAM_pd_cone R 0 g) : exAM_pd_cone R 0 (f * g) :=
  exAM_pd_cone_mul hf hg

/-- If all entries of `M` lie in the cone of radius `a` and all entries of `N` in the cone of
radius `b`, then all entries of `M N` lie in the cone of radius `a + b`. -/
theorem exAM_pd_cone_matMul {a b : ℕ} {M N : Matrix (Fin 22) (Fin 22) (exAM_Lau R)}
    (hM : ∀ α β, exAM_pd_cone R a (M α β)) (hN : ∀ α β, exAM_pd_cone R b (N α β))
    (α β : Fin 22) : exAM_pd_cone R (a + b) ((M * N) α β) := by
  rw [Matrix.mul_apply]
  exact exAM_pd_cone_sum _ _ fun γ _ ↦ exAM_pd_cone_mul (hM α γ) (hN γ β)

/-- The entries of the intercell part of the symbol have displacement norm at most `1`. -/
theorem exAM_pd_cone_hopLau (α β : Fin 22) : exAM_pd_cone R 1 (exAM_pd_hopLau R α β) := by
  rw [exAM_pd_hopLau, Matrix.sum_apply]
  refine exAM_pd_cone_sum _ _ fun i _ ↦ ?_
  rw [Matrix.sub_apply, sub_eq_add_neg, Matrix.single_apply, Matrix.single_apply]
  refine exAM_pd_cone_add ?_ (exAM_pd_cone_neg ?_)
  · split_ifs
    · exact exAM_pd_cone_single 1 _ _
        (le_of_eq (by fin_cases i <;> simp [Fin.sum_univ_three, cubAK_unit]))
    · exact exAM_pd_cone_zero 1
  · split_ifs
    · exact exAM_pd_cone_single 1 _ _
        (le_of_eq (by fin_cases i <;> simp [Fin.sum_univ_three, cubAK_unit]))
    · exact exAM_pd_cone_zero 1

/-- If the entries of `N` have displacement zero, the entries of `(-N 𝒜₁)^k` have displacement
norm at most `k`. -/
theorem exAM_pd_cone_pow {N : Matrix (Fin 22) (Fin 22) (exAM_Lau R)}
    (hN : ∀ α β, exAM_pd_cone R 0 (N α β)) (k : ℕ) (α β : Fin 22) :
    exAM_pd_cone R k (((-(N * exAM_pd_hopLau R)) ^ k) α β) := by
  induction k generalizing α β with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact exAM_pd_cone_const 1
    · exact exAM_pd_cone_zero 0
  | succ k ih =>
    rw [pow_succ]
    refine exAM_pd_cone_matMul ih (fun γ δ ↦ ?_) α β
    rw [Matrix.neg_apply]
    have := exAM_pd_cone_matMul hN exAM_pd_cone_hopLau γ δ
    rw [zero_add] at this
    exact exAM_pd_cone_neg this

/-- **Light cone**: if the entries of `N` have displacement zero, the coefficient of `X^r` in an
entry of `(-N 𝒜₁)^k N` vanishes for `‖r‖₁ > k`. -/
theorem exAM_pd_cone_geom {N : Matrix (Fin 22) (Fin 22) (exAM_Lau R)}
    (hN : ∀ α β, exAM_pd_cone R 0 (N α β)) (k : ℕ) (α β : Fin 22) (r : Fin 3 → ℤ)
    (h : (k : ℤ) < ∑ i, |r i|) :
    (((-(N * exAM_pd_hopLau R)) ^ k * N) α β).coeff r = 0 := by
  have hc := exAM_pd_cone_matMul (exAM_pd_cone_pow hN k) hN α β
  rw [add_zero] at hc
  by_contra hne
  exact absurd (hc r (Finsupp.mem_support_iff.2 hne)) (not_le.2 h)

end Generic

end Ising3D
