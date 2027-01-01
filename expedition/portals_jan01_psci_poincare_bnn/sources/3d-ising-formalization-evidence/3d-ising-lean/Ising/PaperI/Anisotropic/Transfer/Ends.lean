import Ising.PaperI.Anisotropic.Transfer.EndsReg

/-!
# Comparison of the Schur complements of `T` and of its normal form (audit entry ENp2)

`manuscript/ising_obstructions_combined.tex`, l.687-704 (proof of Lemma `aniso:ends`), on the
isolated tree: `X` is a set of `2r` sites, `F` an all-odd spanning tree of `X`, `(𝒜, 𝒜⁻¹, W')`
a resonant normal form of the strip `(X, F)` whose conjugating matrix `𝒜` respects the boundary
multigrading (`combAN_Loc`; such a normal form exists, `combQA_resonant_normal_form_T`). The
notation is that of `CombQAEndsReg.lean`: `λ = 1 + s`, `L = λ I - T` with `T` the transfer matrix
in the variables `c` (`combQA_Tc`), `L' = 𝒜 L 𝒜⁻¹`, `P` the two states `∅, X`, and `B`, `B'` the
Schur complements of `L`, `L'`.

* `combQA_ends_intertwine`: `B' M₁ = M₂ B` for these matrices (the algebraic identity is
  `combQA_schur_intertwine`), with the blocks `L_QQ`, `L'_QQ` invertible.
* `combQA_ends_M_degree`: `M₁` and `M₂` reduce to `I` at zero activity, their off-diagonal
  entries have degree at least `m = 2r - 1` and their diagonal entries have no term of degree
  one.
* `combQA_ends_schur_diff`: in degree `m`, at `λ = 1`, `B'_{X,∅} - B_{X,∅}` is a regular
  multiple of `1 - q^r` (the manuscript's "regular multiples of `λ - 1` and `λ - q^r`").
* `combQA_ends_normal_coeff`: in degree `m`, at `λ = 1`, `B'_{X,∅} = -q^r W'_{X,∅}` (the normal
  form does not couple `P` and `Q`).
* `combQA_ends_transition`: the transition coefficient of the normal form at `ζ` is
  `-[c^F] B_{X,∅}` at `(1, ζ)`, and equals `-[w^F] B_{X,∅}` for the transfer matrix in the
  variables `w`.
* `combQA_schur_squarefree`: the squarefree coefficients of the Schur complements of `T` in
  the variables `w` and `c` coincide.

Organisation of the proofs (auxiliary declarations `combQA_end_*`).

* Ring homomorphisms commute with Schur complements when `L_QQ` is invertible
  (`combQA_end_map_schur`); `L_QQ` is invertible for every `T` equal to `D` at zero activity
  (`combQA_end_isUnit_det`: its value at `(λ, c) = (1, 0)` is `diag(1 - q^{k(S)})`, `S ≠ ∅`), and
  `L' = λ I - 𝒜 T 𝒜⁻¹` (`combQA_end_conjL_eq`).
* Squarefree coefficients: `tanh c_b ≡ c_b` modulo the ideal of the series without squarefree
  monomials of bounded degree (`combQA_end_sqMk_tanh`), hence `T_c ≡ T_w` and the Schur
  complements agree modulo this ideal.
* Normal form: modulo degree `> 2m` the matrix `𝒜 T 𝒜⁻¹` is `C_G D exp W'`
  (`combQA_normal_form_T`), whose `PQ` block vanishes (`combQA_end_not_res`).
* Multigrading: a matrix over `BondSeries⟦s⟧` is `F`-graded (`combQA_end_Gr`) if its entries
  are fixed by the projection onto the monomials supported in `F` (`combQA_end_twF`) and the sign
  change of the bond variables at every site `x` (`combQA_end_twX`) multiplies the entry
  `(S', S)` by `(-1)^{[x ∈ S'] + [x ∈ S]}`; then every non-zero coefficient `c^ν s^n` has its
  support in `F` and satisfies `S' Δ S = ∂ν` (`combQA_end_gr_coeff`). Being defined by ring
  endomorphisms, the grading passes to products, inverses and Schur complements
  (`combQA_end_gr_core`); `T` is graded because `tanh` is odd (`combQA_end_gr0_Tc`), `𝒜` because
  it is local (`combQA_end_gr0_of_loc`). On the tree an exponent supported in `F` with boundary
  `X` has degree at least `2r - 1` (`combQA_end_tree_degree`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- The matrix `L' = 𝒜 L 𝒜⁻¹`, `L = λ I - T`, for the transfer matrix `T` in the variables `c`
and a pair `(A, B)` of mutually inverse matrices. -/
noncomputable def combQA_conjL {Ω : Finset Site} (𝔅 : Finset Bond) (A B : combA_Mat Ω) :
    combQA_MatS Ω :=
  A.map (PowerSeries.C : BondSeries →+* PowerSeries BondSeries) *
    combQA_resolventL (combQA_Tc Ω 𝔅) *
      B.map (PowerSeries.C : BondSeries →+* PowerSeries BondSeries)

/-- The end state `∅` as an element of the range of `P`. -/
def combQA_endVac (Ω : Finset Site) (X : combA_State Ω) : {S // combQA_endsP Ω X S} :=
  ⟨combA_vac Ω, Or.inl rfl⟩

/-- The end state `X` as an element of the range of `P`. -/
def combQA_endX (Ω : Finset Site) (X : combA_State Ω) : {S // combQA_endsP Ω X S} :=
  ⟨X, Or.inr rfl⟩

/-! ### Ring homomorphisms and Schur complements -/

section Hom

variable {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n] [DecidableEq n]

/-- A ring homomorphism maps the inverse of a matrix with unit determinant to the inverse of
the image. -/
theorem combQA_end_map_inv (φ : R →+* S) (M : Matrix n n R) (h : IsUnit M.det) :
    M⁻¹.map φ = (M.map φ)⁻¹ := by
  symm
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ h, Matrix.map_one _ (map_zero _) (map_one _)]

/-- Ring homomorphisms commute with the Schur complement when `L_QQ` is invertible. -/
theorem combQA_end_map_schur (φ : R →+* S) (p : n → Prop) [DecidablePred p] (L : Matrix n n R)
    (h : IsUnit (L.toBlock (fun i ↦ ¬ p i) fun i ↦ ¬ p i).det) :
    (combQA_schur p L).map φ = combQA_schur p (L.map φ) := by
  unfold combQA_schur
  rw [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, Matrix.map_mul, combQA_end_map_inv φ _ h]
  rfl

/-- Ring homomorphisms commute with `M₁` when `L_QQ` is invertible. -/
theorem combQA_end_map_schurM1 (φ : R →+* S) (p : n → Prop) [DecidablePred p]
    (A L : Matrix n n R) (h : IsUnit (L.toBlock (fun i ↦ ¬ p i) fun i ↦ ¬ p i).det) :
    (combQA_schurM1 p A L).map φ = combQA_schurM1 p (A.map φ) (L.map φ) := by
  unfold combQA_schurM1
  rw [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, Matrix.map_mul, combQA_end_map_inv φ _ h]
  rfl

/-- Ring homomorphisms commute with `M₂` when `L'_QQ` is invertible. -/
theorem combQA_end_map_schurM2 (φ : R →+* S) (p : n → Prop) [DecidablePred p]
    (A L : Matrix n n R) (h : IsUnit (L.toBlock (fun i ↦ ¬ p i) fun i ↦ ¬ p i).det) :
    (combQA_schurM2 p A L).map φ = combQA_schurM2 p (A.map φ) (L.map φ) := by
  unfold combQA_schurM2
  rw [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, Matrix.map_mul, combQA_end_map_inv φ _ h]
  rfl

end Hom

/-! ### The value at `(λ, c) = (1, 0)` and the invertibility of `L_QQ` -/

/-- A matrix `T` on the states of `Ω` equal to `D = diag(q^{k(S)})` at zero activity. -/
def combQA_end_ConstD {Ω : Finset Site} (T : combA_Mat Ω) : Prop :=
  ∀ S' S : combA_State Ω, MvPowerSeries.constantCoeff (T S' S) =
    if S' = S then (RatFunc.X : RatFunc ℚ) ^ ((S : Finset Site).card / 2) else 0

/-- The value at `(λ, c) = (1, 0)`: the constant coefficient in `s`, then in the bond
variables. -/
noncomputable def combQA_end_eta : PowerSeries BondSeries →+* RatFunc ℚ :=
  (MvPowerSeries.constantCoeff (σ := Bond) (R := RatFunc ℚ)).comp PowerSeries.constantCoeff

/-- The entries of `L = λ I - T` at `(λ, c) = (1, 0)`: the matrix is `I - D`. -/
theorem combQA_end_eta_resolventL {Ω : Finset Site} {T : combA_Mat Ω}
    (hT0 : combQA_end_ConstD T) (S' S : combA_State Ω) :
    combQA_end_eta (combQA_resolventL T S' S) =
      if S' = S then 1 - (RatFunc.X : RatFunc ℚ) ^ ((S : Finset Site).card / 2) else 0 := by
  simp only [combQA_resolventL, combQA_end_eta, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, smul_eq_mul, RingHom.comp_apply, map_sub, map_mul,
    map_add, map_one, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, map_zero,
    add_zero, one_mul]
  rw [hT0]
  split_ifs
  · simp
  · simp

/-- For every matrix `T` equal to `D` at zero activity, the block `L_QQ` of `L = λ I - T` on
the states different from `∅, X` is invertible over `BondSeries⟦s⟧`. -/
theorem combQA_end_isUnit_det {Ω : Finset Site} {T : combA_Mat Ω} (hT0 : combQA_end_ConstD T)
    (Xs : combA_State Ω) :
    IsUnit ((combQA_resolventL T).toBlock (fun S ↦ ¬ combQA_endsP Ω Xs S)
      fun S ↦ ¬ combQA_endsP Ω Xs S).det := by
  classical
  set Q : combA_State Ω → Prop := fun S ↦ ¬ combQA_endsP Ω Xs S with hQ
  have hdiag : combQA_end_eta.mapMatrix ((combQA_resolventL T).toBlock Q Q) =
      Matrix.diagonal fun S : {S // Q S} ↦
        1 - (RatFunc.X : RatFunc ℚ) ^ ((S.1 : Finset Site).card / 2) := by
    ext S' S : 1
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.toBlock_apply, Matrix.diagonal_apply,
      combQA_end_eta_resolventL hT0]
    by_cases h : S' = S
    · simp only [h, ↓reduceIte]
    · have : (S' : combA_State Ω) ≠ S := fun h' ↦ h (Subtype.ext h')
      simp only [this, h, ↓reduceIte]
  have hdet := RingHom.map_det combQA_end_eta ((combQA_resolventL T).toBlock Q Q)
  rw [hdiag, Matrix.det_diagonal] at hdet
  have hu : IsUnit (combQA_end_eta ((combQA_resolventL T).toBlock Q Q).det) := by
    rw [hdet]
    refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun S _ ↦ ?_)
    exact combAN_one_sub_ne_zero fun h ↦ S.2 (Or.inl h)
  exact PowerSeries.isUnit_iff_constantCoeff.mpr (MvPowerSeries.isUnit_iff_constantCoeff.mpr hu)

/-- The matrix `L' = 𝒜 L 𝒜⁻¹` is `λ I - 𝒜 T 𝒜⁻¹`. -/
theorem combQA_end_conjL_eq {Ω : Finset Site} (𝔅 : Finset Bond) {A B : combA_Mat Ω}
    (hAB : A * B = 1) :
    combQA_conjL 𝔅 A B = combQA_resolventL (A * combQA_Tc Ω 𝔅 * B) := by
  unfold combQA_conjL combQA_resolventL
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    ← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _), ← Matrix.map_mul,
    ← Matrix.map_mul]

/-- If `B A = 1` and `A = I` at zero activity, then `B = I` at zero activity. -/
theorem combQA_end_inv_const {Ω : Finset Site} {A B : combA_Mat Ω} (hBA : B * A = 1)
    (hc : ∀ S' S, MvPowerSeries.constantCoeff (A S' S) = if S' = S then 1 else 0) :
    B.map MvPowerSeries.constantCoeff = 1 := by
  have hA1 : A.map MvPowerSeries.constantCoeff = 1 := by
    ext S' S
    rw [Matrix.map_apply, hc, Matrix.one_apply]
  have := congrArg (fun M ↦ M.map (MvPowerSeries.constantCoeff (R := RatFunc ℚ)
    (σ := Bond))) hBA
  simp only [Matrix.map_mul, hA1, Matrix.mul_one, Matrix.map_one, map_zero, map_one] at this
  exact this

/-- Conjugation by a matrix equal to `I` at zero activity preserves the value `D` at zero
activity. -/
theorem combQA_end_constD_conj {Ω : Finset Site} {A B T : combA_Mat Ω} (hBA : B * A = 1)
    (hc : ∀ S' S, MvPowerSeries.constantCoeff (A S' S) = if S' = S then 1 else 0)
    (hT : combQA_end_ConstD T) : combQA_end_ConstD (A * T * B) := by
  have hA1 : A.map MvPowerSeries.constantCoeff = 1 := by
    ext S' S
    rw [Matrix.map_apply, hc, Matrix.one_apply]
  have hB1 := combQA_end_inv_const hBA hc
  have h : (A * T * B).map (MvPowerSeries.constantCoeff (R := RatFunc ℚ) (σ := Bond)) =
      T.map MvPowerSeries.constantCoeff := by
    rw [Matrix.map_mul, Matrix.map_mul, hA1, hB1, Matrix.one_mul, Matrix.mul_one]
  intro S' S
  have h' := congrFun (congrFun h S') S
  rw [Matrix.map_apply, Matrix.map_apply] at h'
  rw [h', hT]

/-- **ENp2** (l.687-695): for every cross-section `Ω`, bond set `𝔅`, end state `X` and every
pair of mutually inverse matrices `𝒜 = I + O(c)`, `𝒜⁻¹`, the blocks `L_QQ` and `L'_QQ` are
invertible and `B' M₁ = M₂ B`, with `M₁ = 𝒜_PP - 𝒜_PQ L_QQ⁻¹ L_QP` and
`M₂ = 𝒜_PP - L'_PQ (L'_QQ)⁻¹ 𝒜_QP`. -/
theorem combQA_ends_intertwine {Ω : Finset Site} (𝔅 : Finset Bond) {A B : combA_Mat Ω}
    (hAB : A * B = 1) (hBA : B * A = 1)
    (hc : ∀ S' S, MvPowerSeries.constantCoeff (A S' S) = if S' = S then 1 else 0)
    (Xs : combA_State Ω) :
    IsUnit ((combQA_resolventL (combQA_Tc Ω 𝔅)).toBlock (fun S ↦ ¬ combQA_endsP Ω Xs S)
        fun S ↦ ¬ combQA_endsP Ω Xs S).det ∧
      IsUnit ((combQA_conjL 𝔅 A B).toBlock (fun S ↦ ¬ combQA_endsP Ω Xs S)
        fun S ↦ ¬ combQA_endsP Ω Xs S).det ∧
      combQA_schur (combQA_endsP Ω Xs) (combQA_conjL 𝔅 A B) *
          combQA_schurM1 (combQA_endsP Ω Xs) (A.map PowerSeries.C)
            (combQA_resolventL (combQA_Tc Ω 𝔅)) =
        combQA_schurM2 (combQA_endsP Ω Xs) (A.map PowerSeries.C) (combQA_conjL 𝔅 A B) *
          combQA_schur (combQA_endsP Ω Xs) (combQA_resolventL (combQA_Tc Ω 𝔅)) := by
  have hT : combQA_end_ConstD (combQA_Tc Ω 𝔅) := (combQA_Tc_hyp 1 Ω 𝔅).1
  have h1 := combQA_end_isUnit_det hT Xs
  have h2 : IsUnit ((combQA_conjL 𝔅 A B).toBlock (fun S ↦ ¬ combQA_endsP Ω Xs S)
      fun S ↦ ¬ combQA_endsP Ω Xs S).det := by
    rw [combQA_end_conjL_eq 𝔅 hAB]
    exact combQA_end_isUnit_det (combQA_end_constD_conj hBA hc hT) Xs
  refine ⟨h1, h2, combQA_schur_intertwine _ _ _ _ ?_ h1 h2⟩
  unfold combQA_conjL
  rw [Matrix.mul_assoc, ← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_one]

/-- The Schur complement of `L = λ I - T` at `(λ, c) = (1, 0)`: the block `(I - D)_PP`. -/
theorem combQA_end_eta_schur {Ω : Finset Site} {T : combA_Mat Ω} (hT0 : combQA_end_ConstD T)
    (Xs : combA_State Ω) (i j : {S // combQA_endsP Ω Xs S}) :
    combQA_end_eta (combQA_schur (combQA_endsP Ω Xs) (combQA_resolventL T) i j) =
      if i = j then 1 - (RatFunc.X : RatFunc ℚ) ^ (((i : combA_State Ω) : Finset Site).card / 2)
      else 0 := by
  have h1 := combQA_end_map_schur combQA_end_eta (combQA_endsP Ω Xs) _
    (combQA_end_isUnit_det hT0 Xs)
  have hPQ : ((combQA_resolventL T).map combQA_end_eta).toBlock (combQA_endsP Ω Xs)
      (fun S ↦ ¬ combQA_endsP Ω Xs S) = 0 := by
    ext S' S : 1
    have hne : (S' : combA_State Ω) ≠ S := fun h ↦ S.2 (h ▸ S'.2)
    rw [Matrix.toBlock_apply, Matrix.map_apply, Matrix.zero_apply,
      combQA_end_eta_resolventL hT0]
    simp only [hne, ↓reduceIte]
  have h3 : combQA_schur (combQA_endsP Ω Xs) ((combQA_resolventL T).map combQA_end_eta) =
      ((combQA_resolventL T).map combQA_end_eta).toBlock (combQA_endsP Ω Xs)
        (combQA_endsP Ω Xs) := by
    unfold combQA_schur
    rw [hPQ, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  rw [h3] at h1
  have h2 := congrFun (congrFun h1 i) j
  rw [Matrix.map_apply, Matrix.toBlock_apply, Matrix.map_apply,
    combQA_end_eta_resolventL hT0] at h2
  rw [h2]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
  · have hne : (i : combA_State Ω) ≠ j := fun h ↦ hij (Subtype.ext h)
    simp only [hij, hne, ↓reduceIte]

/-! ### Squarefree coefficients in the variables `w` and `c` -/

/-- The matrix `λ I - T` only depends on the image of `T` under a ring homomorphism, after
applying the homomorphism coefficientwise in `s`. -/
theorem combQA_end_map_resolventL_congr {Ω : Finset Site} {S : Type*} [CommRing S]
    (ψ : BondSeries →+* S) {T T' : combA_Mat Ω} (h : T.map ψ = T'.map ψ) :
    (combQA_resolventL T).map (PowerSeries.map ψ) =
      (combQA_resolventL T').map (PowerSeries.map ψ) := by
  ext S' S : 1
  have h1 := congrFun (congrFun h S') S
  simp only [Matrix.map_apply] at h1
  simp only [combQA_resolventL, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, map_sub, map_mul, map_add, map_one, PowerSeries.map_X,
    PowerSeries.map_C, h1]

/-- The coefficient of `x⁰` of `tanh` vanishes. -/
theorem combQA_end_coeff_zero_tanhS : PowerSeries.coeff 0 combQA_tanhS = 0 := by
  have hs0 : PowerSeries.coeff 0 combQA_sinhS = 0 := by
    rw [combQA_sinhS, PowerSeries.coeff_mk]
    simp
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, combQA_tanhS, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hs0, zero_mul]

/-- `tanh c_b` and `c_b` have the same coefficients at all squarefree monomials. -/
theorem combQA_end_sqMk_tanh (d : ℕ) (b : Bond) :
    combAN_sqMk d (combQA_tanh b) = combAN_sqMk d (MvPowerSeries.X b) := by
  classical
  refine combAN_sqMk_eq_iff.mpr fun B _ ↦ ?_
  by_cases h1 : bondExp B = Finsupp.single b 1
  · rw [h1, (combQA_coeff_tanh b).2, MvPowerSeries.coeff_X, ite_eq_left rfl]
  · rw [MvPowerSeries.coeff_X, ite_eq_right h1, combQA_tanh, combQA_coeff_subst_X]
    split_ifs with h2
    · rw [bondExp_apply] at h2 ⊢
      by_cases hb : b ∈ B
      · simp only [hb, ↓reduceIte] at h2
        exact absurd h2 h1
      · simp only [hb, ↓reduceIte]
        exact combQA_end_coeff_zero_tanhS
    · rfl

/-- The transfer matrices in the variables `c` and `w` have the same coefficients at all
squarefree monomials. -/
theorem combQA_end_sqMk_Tc (d : ℕ) (Ω : Finset Site) (𝔅 : Finset Bond) :
    (combQA_Tc Ω 𝔅).map (combAN_sqMk d) = (combQA_Tw Ω 𝔅).map (combAN_sqMk d) := by
  rw [combQA_Tc, combQA_Tw, Matrix.map_mul, Matrix.map_mul, combQA_PiC, ← combQA_kernel_X]
  congr 1
  ext S' S
  simp only [Matrix.map_apply, combQA_kernel, map_sum, map_prod, combQA_end_sqMk_tanh]

/-- **ENp2** (l.703-704): squarefree coefficients coincide in the variables `w` and `c`. For
every cross-section `Ω`, bond set `𝔅` and end state `X`, the Schur complements of
`λ I - T` for the transfer matrix in the variables `w` and in the variables `c_b = artanh w_b`
have the same coefficients at all squarefree monomials (and all powers of `s = λ - 1`). -/
theorem combQA_schur_squarefree {Ω : Finset Site} (𝔅 : Finset Bond)
    (Xs : combA_State Ω) (i j : {S // combQA_endsP Ω Xs S}) (n : ℕ) (E : Finset Bond) :
    MvPowerSeries.coeff (bondExp E) (PowerSeries.coeff n
        (combQA_schur (combQA_endsP Ω Xs) (combQA_resolventL (combQA_Tc Ω 𝔅)) i j)) =
      MvPowerSeries.coeff (bondExp E) (PowerSeries.coeff n
        (combQA_schur (combQA_endsP Ω Xs) (combQA_resolventL (combQA_Tw Ω 𝔅)) i j)) := by
  have hc : combQA_end_ConstD (combQA_Tc Ω 𝔅) := (combQA_Tc_hyp 1 Ω 𝔅).1
  have hw : combQA_end_ConstD (combQA_Tw Ω 𝔅) := (combQA_Tw_hyp 1 Ω 𝔅).1
  have hmap := combQA_end_map_resolventL_congr (combAN_sqMk E.card)
    (combQA_end_sqMk_Tc E.card Ω 𝔅)
  have h1 := combQA_end_map_schur (PowerSeries.map (combAN_sqMk E.card)) (combQA_endsP Ω Xs) _
    (combQA_end_isUnit_det hc Xs)
  have h2 := combQA_end_map_schur (PowerSeries.map (combAN_sqMk E.card)) (combQA_endsP Ω Xs) _
    (combQA_end_isUnit_det hw Xs)
  rw [hmap, ← h2] at h1
  have h3 := congrFun (congrFun h1 i) j
  simp only [Matrix.map_apply] at h3
  have h4 := congrArg (PowerSeries.coeff n) h3
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at h4
  exact combAN_sqMk_eq_iff.mp h4 E le_rfl


/-! ### The normal form does not couple `P` and `Q` -/

/-- An off-diagonal entry of `L = λ I - T` is `-T(S', S)`. -/
theorem combQA_end_resolventL_apply_ne {Ω : Finset Site} (T : combA_Mat Ω)
    {S' S : combA_State Ω} (h : S' ≠ S) :
    combQA_resolventL T S' S = -PowerSeries.C (T S' S) := by
  simp [combQA_resolventL, Matrix.one_apply_ne h]

/-- If `g` has no term of degree below `|μ|`, then `[c^μ] (f g) = f(0) [c^μ] g`. -/
theorem combQA_end_coeff_mul_of_lt {f g : BondSeries} {μ : Bond →₀ ℕ}
    (hg : ∀ ν : Bond →₀ ℕ, ν.degree < μ.degree → MvPowerSeries.coeff ν g = 0) :
    MvPowerSeries.coeff μ (f * g) =
      MvPowerSeries.constantCoeff f * MvPowerSeries.coeff μ g := by
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (0, μ)]
  · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hd : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp]
    have h1 : p.1 ≠ 0 := by
      rintro h0
      apply hne
      rw [h0, zero_add] at hp
      exact Prod.ext h0 hp
    have h3 : p.1.degree ≠ 0 := fun h' ↦ h1 ((Finsupp.degree_eq_zero_iff _).mp h')
    rw [hg p.2 (by omega), mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add μ)) h

/-- The scalar `C_G = ∏_b sech c_b` has constant coefficient `1`. -/
theorem combQA_end_constantCoeff_CGc (𝔅 : Finset Bond) :
    MvPowerSeries.constantCoeff (combQA_CGc 𝔅) = 1 := by
  rw [combQA_CGc, map_prod]
  exact Finset.prod_eq_one fun b _ ↦ combQA_constantCoeff_sech b

/-- The entries of the normal form `C_G D exp W'`. -/
theorem combQA_end_normal_apply {Ω : Finset Site} (𝔅 : Finset Bond) (W : combA_Mat Ω) (d : ℕ)
    (S' S : combA_State Ω) :
    (combQA_CGc 𝔅 • (combA_diagD Ω * combA_expTrunc W d)) S' S =
      combQA_CGc 𝔅 * (MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((S' : Finset Site).card / 2)) *
        combA_expTrunc W d S' S) := by
  rw [Matrix.smul_apply, smul_eq_mul, combA_diagD, Matrix.diagonal_mul]

/-- The normal form `C_G D exp W'` equals `D` at zero activity. -/
theorem combQA_end_constD_normal {Ω : Finset Site} (𝔅 : Finset Bond) {W : combA_Mat Ω}
    (h0 : ∀ S' S, MvPowerSeries.constantCoeff (W S' S) = 0) (d : ℕ) :
    combQA_end_ConstD (combQA_CGc 𝔅 • (combA_diagD Ω * combA_expTrunc W d)) := by
  intro S' S
  rw [combQA_end_normal_apply, map_mul, map_mul, combQA_end_constantCoeff_CGc,
    MvPowerSeries.constantCoeff_C, combAN_constantCoeff_expTrunc h0, one_mul]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]

/-! ### Twists by characters of the exponents -/

/-- The series with coefficients `χ(ν) [c^ν] f`. -/
noncomputable def combQA_end_twFun (χ : (Bond →₀ ℕ) → RatFunc ℚ) (f : BondSeries) :
    BondSeries :=
  fun ν ↦ χ ν * MvPowerSeries.coeff ν f

/-- The coefficients of `combQA_end_twFun χ f`. -/
theorem combQA_end_coeff_twFun (χ : (Bond →₀ ℕ) → RatFunc ℚ) (f : BondSeries)
    (ν : Bond →₀ ℕ) :
    MvPowerSeries.coeff ν (combQA_end_twFun χ f) = χ ν * MvPowerSeries.coeff ν f :=
  rfl

/-- The twist `c^ν ↦ χ(ν) c^ν` of a series by a multiplicative function `χ` of the exponent, as
a ring endomorphism. -/
noncomputable def combQA_end_tw (χ : (Bond →₀ ℕ) → RatFunc ℚ) (h0 : χ 0 = 1)
    (hadd : ∀ p q, χ (p + q) = χ p * χ q) : BondSeries →+* BondSeries where
  toFun := combQA_end_twFun χ
  map_one' := by
    classical
    ext ν
    rw [combQA_end_coeff_twFun, MvPowerSeries.coeff_one]
    split_ifs with h
    · rw [h, h0, mul_one]
    · rw [mul_zero]
  map_mul' f g := by
    classical
    ext ν
    rw [combQA_end_coeff_twFun, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [combQA_end_coeff_twFun, combQA_end_coeff_twFun, ← hp, hadd]
    ring
  map_zero' := by
    ext ν
    rw [combQA_end_coeff_twFun, map_zero, mul_zero]
  map_add' f g := by
    ext ν
    rw [combQA_end_coeff_twFun, map_add, map_add, combQA_end_coeff_twFun,
      combQA_end_coeff_twFun, mul_add]

/-- The coefficients of a twisted series. -/
theorem combQA_end_coeff_tw (χ : (Bond →₀ ℕ) → RatFunc ℚ) (h0 : χ 0 = 1)
    (hadd : ∀ p q, χ (p + q) = χ p * χ q) (f : BondSeries) (ν : Bond →₀ ℕ) :
    MvPowerSeries.coeff ν (combQA_end_tw χ h0 hadd f) = χ ν * MvPowerSeries.coeff ν f :=
  rfl

/-- A twist fixes the constants. -/
theorem combQA_end_tw_C (χ : (Bond →₀ ℕ) → RatFunc ℚ) (h0 : χ 0 = 1)
    (hadd : ∀ p q, χ (p + q) = χ p * χ q) (a : RatFunc ℚ) :
    combQA_end_tw χ h0 hadd (MvPowerSeries.C a) = MvPowerSeries.C a := by
  classical
  ext ν
  rw [combQA_end_coeff_tw, MvPowerSeries.coeff_C]
  split_ifs with h
  · rw [h, h0, one_mul]
  · rw [mul_zero]

/-- The sign `(-1)^{[x ∈ S]}` of a site `x` on a set of sites `S`. -/
noncomputable def combQA_end_sgn (x : Site) (S : Finset Site) : RatFunc ℚ :=
  if x ∈ S then -1 else 1

/-- The sign is multiplicative for the symmetric difference. -/
theorem combQA_end_sgn_symmDiff (x : Site) (S T : Finset Site) :
    combQA_end_sgn x (symmDiff S T) = combQA_end_sgn x S * combQA_end_sgn x T := by
  unfold combQA_end_sgn
  by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp [Finset.mem_symmDiff, h1, h2]

/-- The square of a sign is `1`. -/
theorem combQA_end_sgn_mul_self (x : Site) (S : Finset Site) :
    combQA_end_sgn x S * combQA_end_sgn x S = 1 := by
  unfold combQA_end_sgn
  split_ifs <;> simp

/-- Two sets with the same sign at `x` both contain `x` or both do not. -/
theorem combQA_end_sgn_eq_iff (x : Site) (S T : Finset Site) :
    combQA_end_sgn x S = combQA_end_sgn x T ↔ (x ∈ S ↔ x ∈ T) := by
  unfold combQA_end_sgn
  have hne : (-1 : RatFunc ℚ) ≠ 1 := by norm_num
  by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp [h1, h2, hne, hne.symm]

/-- The indicator of the exponents supported in `F`. -/
noncomputable def combQA_end_chiF (F : Finset Bond) (ν : Bond →₀ ℕ) : RatFunc ℚ :=
  if ν.support ⊆ F then 1 else 0

/-- The indicator of the exponents supported in `F` is multiplicative. -/
theorem combQA_end_chiF_add (F : Finset Bond) (p q : Bond →₀ ℕ) :
    combQA_end_chiF F (p + q) = combQA_end_chiF F p * combQA_end_chiF F q := by
  classical
  have hs : (p + q).support = p.support ∪ q.support := by
    ext b
    simp only [Finsupp.mem_support_iff, Finset.mem_union, Finsupp.add_apply, ne_eq,
      Nat.add_eq_zero_iff]
    tauto
  unfold combQA_end_chiF
  simp only [hs, Finset.union_subset_iff]
  by_cases h1 : p.support ⊆ F <;> by_cases h2 : q.support ⊆ F <;> simp [h1, h2]

/-- The projection onto the monomials supported in `F` (the other bond variables are set to
zero), as a ring endomorphism. -/
noncomputable def combQA_end_twF (F : Finset Bond) : BondSeries →+* BondSeries :=
  combQA_end_tw (combQA_end_chiF F) (by simp [combQA_end_chiF]) (combQA_end_chiF_add F)

/-- The sign change `c_b ↦ -c_b` of the bond variables at the site `x`: the monomial `c^ν` is
multiplied by `(-1)^{[x ∈ ∂ν]}`. -/
noncomputable def combQA_end_twX (x : Site) : BondSeries →+* BondSeries :=
  combQA_end_tw (fun ν ↦ combQA_end_sgn x (combA_bdry ν))
    (by
      show combQA_end_sgn x (combA_bdry 0) = 1
      rw [combAN_bdry_zero]
      simp [combQA_end_sgn])
    (fun p q ↦ by
      show combQA_end_sgn x (combA_bdry (p + q)) = _
      rw [combAN_bdry_add, combQA_end_sgn_symmDiff])

/-- The coefficients of the projection onto the monomials supported in `F`. -/
theorem combQA_end_coeff_twF (F : Finset Bond) (f : BondSeries) (ν : Bond →₀ ℕ) :
    MvPowerSeries.coeff ν (combQA_end_twF F f) =
      combQA_end_chiF F ν * MvPowerSeries.coeff ν f :=
  rfl

/-- The coefficients of the sign change at `x`. -/
theorem combQA_end_coeff_twX (x : Site) (f : BondSeries) (ν : Bond →₀ ℕ) :
    MvPowerSeries.coeff ν (combQA_end_twX x f) =
      combQA_end_sgn x (combA_bdry ν) * MvPowerSeries.coeff ν f :=
  rfl

/-- The projection onto the monomials supported in `F` fixes the constants. -/
theorem combQA_end_twF_C (F : Finset Bond) (a : RatFunc ℚ) :
    combQA_end_twF F (MvPowerSeries.C a) = MvPowerSeries.C a :=
  combQA_end_tw_C _ _ _ a

/-- The sign change at `x` fixes the constants. -/
theorem combQA_end_twX_C (x : Site) (a : RatFunc ℚ) :
    combQA_end_twX x (MvPowerSeries.C a) = MvPowerSeries.C a :=
  combQA_end_tw_C _ _ _ a

/-! ### Equivariant matrices -/

section Eqv

variable {R : Type*} [CommRing R] {ι κ τ : Type*}

/-- A matrix `M` is equivariant for the ring endomorphism `φ` and the weights `e₁`, `e₂` if
`φ(M_{ij}) = e₁(i) e₂(j) M_{ij}`. -/
def combQA_end_Eqv (φ : R →+* R) (e₁ : ι → R) (e₂ : κ → R) (M : Matrix ι κ R) : Prop :=
  ∀ i j, φ (M i j) = e₁ i * e₂ j * M i j

/-- Differences of equivariant matrices are equivariant. -/
theorem combQA_end_eqv_sub {φ : R →+* R} {e₁ : ι → R} {e₂ : κ → R} {M N : Matrix ι κ R}
    (hM : combQA_end_Eqv φ e₁ e₂ M) (hN : combQA_end_Eqv φ e₁ e₂ N) :
    combQA_end_Eqv φ e₁ e₂ (M - N) := by
  intro i j
  rw [Matrix.sub_apply, map_sub, hM, hN, mul_sub]

/-- Products of equivariant matrices are equivariant (the weights square to `1`). -/
theorem combQA_end_eqv_mul [Fintype κ] {φ : R →+* R} {e₁ : ι → R} {e₂ : κ → R} {e₃ : τ → R}
    (h2 : ∀ k, e₂ k * e₂ k = 1) {M : Matrix ι κ R} {N : Matrix κ τ R}
    (hM : combQA_end_Eqv φ e₁ e₂ M) (hN : combQA_end_Eqv φ e₂ e₃ N) :
    combQA_end_Eqv φ e₁ e₃ (M * N) := by
  intro i j
  rw [Matrix.mul_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, hM, hN]
  linear_combination (e₁ i * e₃ j * M i k * N k j) * h2 k

/-- The inverse of an equivariant matrix with unit determinant is equivariant. -/
theorem combQA_end_eqv_inv [Fintype ι] [DecidableEq ι] {φ : R →+* R} {e : ι → R}
    (he : ∀ i, e i * e i = 1) {M : Matrix ι ι R} (hdet : IsUnit M.det)
    (hM : combQA_end_Eqv φ e e M) : combQA_end_Eqv φ e e M⁻¹ := by
  have h1 : M⁻¹.map φ = Matrix.of fun i j ↦ e i * e j * M⁻¹ i j := by
    rw [combQA_end_map_inv φ M hdet]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h2 : ∀ k, (M.map φ) i k * (Matrix.of fun i j ↦ e i * e j * M⁻¹ i j) k j =
        e i * e j * (M i k * M⁻¹ k j) := by
      intro k
      rw [Matrix.map_apply, hM, Matrix.of_apply]
      linear_combination (e i * e j * M i k * M⁻¹ k j) * he k
    rw [Finset.sum_congr rfl fun k _ ↦ h2 k, ← Finset.mul_sum, ← Matrix.mul_apply,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply]
    split_ifs with h
    · rw [h, he, mul_one]
    · rw [mul_zero]
  intro i j
  have h3 := congrFun (congrFun h1 i) j
  rwa [Matrix.map_apply, Matrix.of_apply] at h3

/-- The combination `U - V W⁻¹ Z` of equivariant blocks is equivariant. -/
theorem combQA_end_eqv_core [Fintype κ] [DecidableEq κ] {φ : R →+* R} {e₁ : ι → R}
    {e₂ : κ → R} {e₃ : τ → R} (h2 : ∀ k, e₂ k * e₂ k = 1) {U : Matrix ι τ R}
    {V : Matrix ι κ R} {W : Matrix κ κ R} {Z : Matrix κ τ R} (hdet : IsUnit W.det)
    (hU : combQA_end_Eqv φ e₁ e₃ U) (hV : combQA_end_Eqv φ e₁ e₂ V)
    (hW : combQA_end_Eqv φ e₂ e₂ W) (hZ : combQA_end_Eqv φ e₂ e₃ Z) :
    combQA_end_Eqv φ e₁ e₃ (U - V * W⁻¹ * Z) :=
  combQA_end_eqv_sub hU (combQA_end_eqv_mul h2
    (combQA_end_eqv_mul h2 hV (combQA_end_eqv_inv h2 hdet hW)) hZ)

end Eqv

/-! ### The boundary multigrading of matrices over `BondSeries⟦s⟧` -/

/-- The weight `(-1)^{[x ∈ S]}` as an element of `BondSeries⟦s⟧`. -/
noncomputable def combQA_end_wt (x : Site) (S : Finset Site) : PowerSeries BondSeries :=
  PowerSeries.C (MvPowerSeries.C (combQA_end_sgn x S))

/-- The square of a weight is `1`. -/
theorem combQA_end_wt_mul_self (x : Site) (S : Finset Site) :
    combQA_end_wt x S * combQA_end_wt x S = 1 := by
  rw [combQA_end_wt, ← map_mul, ← map_mul, combQA_end_sgn_mul_self, map_one, map_one]

/-- A matrix over `BondSeries⟦s⟧` whose rows and columns are labelled by sets of sites
(`f(i)`, `g(j)`) is `F`-graded if its entries are fixed by the projection onto the monomials
supported in `F`, and the sign change at every site `x` multiplies the entry `(i, j)` by
`(-1)^{[x ∈ f(i)] + [x ∈ g(j)]}`. Then every non-zero coefficient `c^ν s^n` of the entry
`(i, j)` has its support in `F` and satisfies `f(i) Δ g(j) = ∂ν` (`combQA_end_gr_coeff`). -/
def combQA_end_Gr (F : Finset Bond) {ι κ : Type*} (f : ι → Finset Site) (g : κ → Finset Site)
    (M : Matrix ι κ (PowerSeries BondSeries)) : Prop :=
  combQA_end_Eqv (PowerSeries.map (combQA_end_twF F)) (fun _ : ι ↦ 1) (fun _ : κ ↦ 1) M ∧
    ∀ x : Site, combQA_end_Eqv (PowerSeries.map (combQA_end_twX x))
      (fun i ↦ combQA_end_wt x (f i)) (fun j ↦ combQA_end_wt x (g j)) M

section Gr

variable {F : Finset Bond} {ι κ τ : Type*} {f : ι → Finset Site} {g : κ → Finset Site}
  {h : τ → Finset Site}

/-- A non-zero coefficient `c^ν s^n` of the entry `(i, j)` of an `F`-graded matrix has its
support in `F` and `f(i) Δ g(j) = ∂ν`. -/
theorem combQA_end_gr_coeff {M : Matrix ι κ (PowerSeries BondSeries)}
    (hM : combQA_end_Gr F f g M) (i : ι) (j : κ) (n : ℕ) (ν : Bond →₀ ℕ)
    (hν : MvPowerSeries.coeff ν (PowerSeries.coeff n (M i j)) ≠ 0) :
    ν.support ⊆ F ∧ symmDiff (f i) (g j) = combA_bdry ν := by
  constructor
  · by_contra hsub
    have h1 := congrArg (fun y ↦ MvPowerSeries.coeff ν (PowerSeries.coeff n y)) (hM.1 i j)
    simp only [PowerSeries.coeff_map, one_mul] at h1
    rw [combQA_end_coeff_twF, combQA_end_chiF] at h1
    simp only [hsub, ↓reduceIte, zero_mul] at h1
    exact hν h1.symm
  · ext x
    have h1 := congrArg (fun y ↦ MvPowerSeries.coeff ν (PowerSeries.coeff n y)) (hM.2 x i j)
    simp only [PowerSeries.coeff_map, combQA_end_wt] at h1
    rw [← map_mul, ← map_mul, PowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul,
      combQA_end_coeff_twX, ← combQA_end_sgn_symmDiff] at h1
    exact ((combQA_end_sgn_eq_iff x _ _).mp (mul_right_cancel₀ hν h1)).symm

/-- Differences of `F`-graded matrices are `F`-graded. -/
theorem combQA_end_gr_sub {M N : Matrix ι κ (PowerSeries BondSeries)}
    (hM : combQA_end_Gr F f g M) (hN : combQA_end_Gr F f g N) : combQA_end_Gr F f g (M - N) :=
  ⟨combQA_end_eqv_sub hM.1 hN.1, fun x ↦ combQA_end_eqv_sub (hM.2 x) (hN.2 x)⟩

/-- Products of `F`-graded matrices are `F`-graded. -/
theorem combQA_end_gr_mul [Fintype κ] {M : Matrix ι κ (PowerSeries BondSeries)}
    {N : Matrix κ τ (PowerSeries BondSeries)} (hM : combQA_end_Gr F f g M)
    (hN : combQA_end_Gr F g h N) : combQA_end_Gr F f h (M * N) :=
  ⟨combQA_end_eqv_mul (fun _ ↦ one_mul 1) hM.1 hN.1,
    fun x ↦ combQA_end_eqv_mul (fun k ↦ combQA_end_wt_mul_self x (g k)) (hM.2 x) (hN.2 x)⟩

/-- The inverse of an `F`-graded matrix with unit determinant is `F`-graded. -/
theorem combQA_end_gr_inv [Fintype κ] [DecidableEq κ] {M : Matrix κ κ (PowerSeries BondSeries)}
    (hdet : IsUnit M.det) (hM : combQA_end_Gr F g g M) : combQA_end_Gr F g g M⁻¹ :=
  ⟨combQA_end_eqv_inv (fun _ ↦ one_mul 1) hdet hM.1,
    fun x ↦ combQA_end_eqv_inv (fun k ↦ combQA_end_wt_mul_self x (g k)) hdet (hM.2 x)⟩

/-- The blocks of an `F`-graded matrix are `F`-graded. -/
theorem combQA_end_gr_toBlock {M : Matrix ι κ (PowerSeries BondSeries)}
    (hM : combQA_end_Gr F f g M) (p : ι → Prop) (q : κ → Prop) :
    combQA_end_Gr F (fun i : {i // p i} ↦ f i) (fun j : {j // q j} ↦ g j) (M.toBlock p q) :=
  ⟨fun i j ↦ hM.1 i j, fun x i j ↦ hM.2 x i j⟩

/-- The combination `U - V W⁻¹ Z` of `F`-graded blocks is `F`-graded. -/
theorem combQA_end_gr_core [Fintype κ] [DecidableEq κ] {U : Matrix ι τ (PowerSeries BondSeries)}
    {V : Matrix ι κ (PowerSeries BondSeries)} {W : Matrix κ κ (PowerSeries BondSeries)}
    {Z : Matrix κ τ (PowerSeries BondSeries)} (hdet : IsUnit W.det)
    (hU : combQA_end_Gr F f h U) (hV : combQA_end_Gr F f g V) (hW : combQA_end_Gr F g g W)
    (hZ : combQA_end_Gr F g h Z) : combQA_end_Gr F f h (U - V * W⁻¹ * Z) :=
  combQA_end_gr_sub hU (combQA_end_gr_mul (combQA_end_gr_mul hV (combQA_end_gr_inv hdet hW)) hZ)

end Gr

/-! ### The transfer matrix and local matrices are graded -/

/-- The coefficients of `tanh` at the even powers vanish. -/
theorem combQA_end_coeff_tanhS_even {n : ℕ} (hn : Even n) :
    PowerSeries.coeff n combQA_tanhS = 0 := by
  have hcosh : PowerSeries.evalNegHom combQA_coshS = combQA_coshS := by
    ext k
    rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, combQA_coshS, PowerSeries.coeff_mk]
    split_ifs with h
    · rw [h.neg_one_pow, one_mul]
    · rw [mul_zero]
  have hsinh : PowerSeries.evalNegHom combQA_sinhS = -combQA_sinhS := by
    ext k
    rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, map_neg, combQA_sinhS,
      PowerSeries.coeff_mk]
    split_ifs with h
    · rw [h.neg_one_pow, neg_one_mul]
    · rw [mul_zero, neg_zero]
  have hsech : PowerSeries.evalNegHom combQA_sechS = combQA_sechS := by
    have h1 := congrArg PowerSeries.evalNegHom combQA_cosh_mul_sech
    rw [map_mul, map_one, hcosh] at h1
    calc PowerSeries.evalNegHom combQA_sechS
        = (combQA_sechS * combQA_coshS) * PowerSeries.evalNegHom combQA_sechS := by
          rw [mul_comm combQA_sechS, combQA_cosh_mul_sech, one_mul]
      _ = combQA_sechS := by rw [mul_assoc, h1, mul_one]
  have htanh : PowerSeries.evalNegHom combQA_tanhS = -combQA_tanhS := by
    rw [combQA_tanhS, map_mul, hsinh, hsech, neg_mul]
  have h2 := congrArg (PowerSeries.coeff n) htanh
  rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, hn.neg_one_pow, one_mul, map_neg] at h2
  have h3 : (2 : RatFunc ℚ) * PowerSeries.coeff n combQA_tanhS = 0 := by
    linear_combination h2
  exact (mul_eq_zero.mp h3).resolve_left two_ne_zero

/-- The boundary of `c_b^n` with `n` odd is the pair of ends of `b`. -/
theorem combQA_end_bdry_single_odd (b : Bond) {n : ℕ} (hn : Odd n) :
    combA_bdry (Finsupp.single b n) = combA_bdry (Finsupp.single b 1) := by
  classical
  unfold combA_bdry
  congr 1
  ext b'
  rw [combAN_mem_oddPart, combAN_mem_oddPart, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · simp [hn]
  · rfl

/-- The projection onto the monomials supported in `F` fixes `tanh c_b` for `b ∈ F`. -/
theorem combQA_end_twF_tanh {F : Finset Bond} {b : Bond} (hb : b ∈ F) :
    combQA_end_twF F (combQA_tanh b) = combQA_tanh b := by
  classical
  ext ν
  rw [combQA_end_coeff_twF, combQA_tanh, combQA_coeff_subst_X]
  split_ifs with h
  · have hs : ν.support ⊆ F := by
      intro b' hb'
      rw [h] at hb'
      have h1 := Finsupp.support_single_subset hb'
      rw [Finset.mem_singleton] at h1
      rw [h1]
      exact hb
    simp only [combQA_end_chiF, hs, ↓reduceIte, one_mul]
  · rw [mul_zero]

/-- The sign change at `x` multiplies `tanh c_b` by the sign of `x` on the ends of `b`
(`tanh` is odd). -/
theorem combQA_end_twX_tanh (x : Site) (b : Bond) :
    combQA_end_twX x (combQA_tanh b) =
      MvPowerSeries.C (combQA_end_sgn x (combA_bdry (Finsupp.single b 1))) * combQA_tanh b := by
  classical
  ext ν
  rw [combQA_end_coeff_twX, MvPowerSeries.coeff_C_mul, combQA_tanh, combQA_coeff_subst_X]
  split_ifs with h
  · by_cases hpar : Even (ν b)
    · rw [combQA_end_coeff_tanhS_even hpar, mul_zero, mul_zero]
    · have hb : combA_bdry ν = combA_bdry (Finsupp.single b 1) := by
        rw [h]
        exact combQA_end_bdry_single_odd b (Nat.not_even_iff_odd.mp hpar)
      rw [hb]
  · rw [mul_zero, mul_zero]

/-- The product of the signs of `x` on the ends of the bonds of `B` is the sign of `x` on the
odd sites of `B`. -/
theorem combQA_end_prod_sgn (x : Site) (B : Finset Bond) :
    ∏ b ∈ B, combQA_end_sgn x (combA_bdry (Finsupp.single b 1)) =
      combQA_end_sgn x (oddSites B) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, oddSites_empty]
    simp [combQA_end_sgn]
  | insert b B hb ih =>
    rw [Finset.prod_insert hb, ih, oddSites_insert B b hb, combQA_end_sgn_symmDiff,
      combAN_bdry_single, mul_comm]

/-- The grading of a matrix `T` over `BondSeries`: every entry is fixed by the projection onto
the monomials supported in `F`, and the sign change at `x` multiplies the entry `(S', S)` by
`(-1)^{[x ∈ S'] + [x ∈ S]}`. -/
def combQA_end_Gr0 {Ω : Finset Site} (F : Finset Bond) (T : combA_Mat Ω) : Prop :=
  (∀ S' S, combQA_end_twF F (T S' S) = T S' S) ∧
    ∀ (x : Site) (S' S : combA_State Ω), combQA_end_twX x (T S' S) =
      MvPowerSeries.C (combQA_end_sgn x S' * combQA_end_sgn x S) * T S' S

/-- A local matrix (support in `F`, boundary multigrading) is graded. -/
theorem combQA_end_gr0_of_loc {Ω : Finset Site} {F : Finset Bond} {A : combA_Mat Ω}
    (h : combAN_Loc F A) : combQA_end_Gr0 F A := by
  refine ⟨fun S' S ↦ ?_, fun x S' S ↦ ?_⟩
  · ext ν
    rw [combQA_end_coeff_twF, combQA_end_chiF]
    by_cases h0 : MvPowerSeries.coeff ν (A S' S) = 0
    · rw [h0, mul_zero]
    · simp only [h.sup S' S ν h0, ↓reduceIte, one_mul]
  · ext ν
    rw [combQA_end_coeff_twX, MvPowerSeries.coeff_C_mul]
    by_cases h0 : MvPowerSeries.coeff ν (A S' S) = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [h.grading S' S ν h0, combQA_end_sgn_symmDiff]
      linear_combination (-(combQA_end_sgn x (combA_bdry ν)) *
        MvPowerSeries.coeff ν (A S' S)) * combQA_end_sgn_mul_self x S

/-- The transfer matrix in the variables `c` of the bond set `F` is graded. -/
theorem combQA_end_gr0_Tc (Ω : Finset Site) (F : Finset Bond) :
    combQA_end_Gr0 F (combQA_Tc Ω F) := by
  classical
  have hentry : ∀ S' S : combA_State Ω, combQA_Tc Ω F S' S =
      MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((S' : Finset Site).card / 2)) *
        ∑ B ∈ F.powerset.filter (fun B ↦ oddSites B = symmDiff (S : Finset Site) S'),
          ∏ b ∈ B, combQA_tanh b := by
    intro S' S
    rw [combQA_Tc, combA_diagD, Matrix.diagonal_mul]
    rfl
  refine ⟨fun S' S ↦ ?_, fun x S' S ↦ ?_⟩
  · rw [hentry, map_mul, combQA_end_twF_C, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [map_prod]
    exact Finset.prod_congr rfl fun b hb ↦
      combQA_end_twF_tanh (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1 hb)
  · rw [hentry, map_mul, combQA_end_twX_C, map_sum, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hp : ∏ b ∈ B, combQA_end_twX x (combQA_tanh b) = ∏ b ∈ B,
        (MvPowerSeries.C (combQA_end_sgn x (combA_bdry (Finsupp.single b 1))) *
          combQA_tanh b) :=
      Finset.prod_congr rfl fun b _ ↦ combQA_end_twX_tanh x b
    rw [map_prod, hp, Finset.prod_mul_distrib, ← map_prod, combQA_end_prod_sgn,
      (Finset.mem_filter.mp hB).2, combQA_end_sgn_symmDiff, mul_comm (combQA_end_sgn x S)]

/-- The image in `BondSeries⟦s⟧` of a graded matrix over `BondSeries` is `F`-graded. -/
theorem combQA_end_gr_mapC {Ω : Finset Site} {F : Finset Bond} {T : combA_Mat Ω}
    (h : combQA_end_Gr0 F T) :
    combQA_end_Gr F (fun S : combA_State Ω ↦ (S : Finset Site))
      (fun S : combA_State Ω ↦ (S : Finset Site)) (T.map PowerSeries.C) := by
  refine ⟨fun S' S ↦ ?_, fun x S' S ↦ ?_⟩
  · rw [Matrix.map_apply, PowerSeries.map_C, h.1, one_mul, one_mul]
  · rw [Matrix.map_apply, PowerSeries.map_C, h.2, map_mul, map_mul, map_mul]
    rfl

/-- The matrix `λ I - T` of a graded matrix `T` is `F`-graded. -/
theorem combQA_end_gr_resolventL {Ω : Finset Site} {F : Finset Bond} {T : combA_Mat Ω}
    (h : combQA_end_Gr0 F T) :
    combQA_end_Gr F (fun S : combA_State Ω ↦ (S : Finset Site))
      (fun S : combA_State Ω ↦ (S : Finset Site)) (combQA_resolventL T) := by
  refine combQA_end_gr_sub ⟨fun S' S ↦ ?_, fun x S' S ↦ ?_⟩ (combQA_end_gr_mapC h)
  · rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_add, map_one, PowerSeries.map_X,
      Matrix.one_apply, one_mul, one_mul]
    split_ifs
    · rw [map_one]
    · rw [map_zero]
  · rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_add, map_one, PowerSeries.map_X,
      Matrix.one_apply]
    split_ifs with hS
    · rw [map_one, hS, combQA_end_wt_mul_self, one_mul]
    · rw [map_zero, mul_zero, mul_zero]

/-- The four matrices of the intertwining relation `B' M₁ = M₂ B` are `F`-graded when `𝒜` is
local for `F`: the Schur complements `B` of `L` and `B'` of `L'`, and `M₁`, `M₂`. -/
theorem combQA_end_gr_ends {Ω : Finset Site} (F : Finset Bond) {A B : combA_Mat Ω}
    (hAB : A * B = 1) (hBA : B * A = 1)
    (hc : ∀ S' S, MvPowerSeries.constantCoeff (A S' S) = if S' = S then 1 else 0)
    (hloc : combAN_Loc F A) (Xs : combA_State Ω) :
    combQA_end_Gr F (fun i : {S // combQA_endsP Ω Xs S} ↦ ((i : combA_State Ω) : Finset Site))
        (fun i : {S // combQA_endsP Ω Xs S} ↦ ((i : combA_State Ω) : Finset Site))
        (combQA_schur (combQA_endsP Ω Xs) (combQA_resolventL (combQA_Tc Ω F))) ∧
      combQA_end_Gr F (fun i : {S // combQA_endsP Ω Xs S} ↦ ((i : combA_State Ω) : Finset Site))
        (fun i : {S // combQA_endsP Ω Xs S} ↦ ((i : combA_State Ω) : Finset Site))
        (combQA_schur (combQA_endsP Ω Xs) (combQA_conjL F A B)) ∧
      combQA_end_Gr F (fun i : {S // combQA_endsP Ω Xs S} ↦ ((i : combA_State Ω) : Finset Site))
        (fun i : {S // combQA_endsP Ω Xs S} ↦ ((i : combA_State Ω) : Finset Site))
        (combQA_schurM1 (combQA_endsP Ω Xs) (A.map PowerSeries.C)
          (combQA_resolventL (combQA_Tc Ω F))) ∧
      combQA_end_Gr F (fun i : {S // combQA_endsP Ω Xs S} ↦ ((i : combA_State Ω) : Finset Site))
        (fun i : {S // combQA_endsP Ω Xs S} ↦ ((i : combA_State Ω) : Finset Site))
        (combQA_schurM2 (combQA_endsP Ω Xs) (A.map PowerSeries.C) (combQA_conjL F A B)) := by
  obtain ⟨h1, h2, -⟩ := combQA_ends_intertwine F hAB hBA hc Xs
  have hGA := combQA_end_gr_mapC (combQA_end_gr0_of_loc hloc)
  have hGL := combQA_end_gr_resolventL (combQA_end_gr0_Tc Ω F)
  have hABs : A.map (PowerSeries.C : BondSeries →+* PowerSeries BondSeries) *
      B.map (PowerSeries.C : BondSeries →+* PowerSeries BondSeries) = 1 := by
    rw [← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _)]
  have hGB : combQA_end_Gr F (fun S : combA_State Ω ↦ (S : Finset Site))
      (fun S : combA_State Ω ↦ (S : Finset Site))
      (B.map (PowerSeries.C : BondSeries →+* PowerSeries BondSeries)) := by
    rw [← Matrix.inv_eq_right_inv hABs]
    exact combQA_end_gr_inv (Matrix.isUnit_det_of_right_inverse hABs) hGA
  have hGL' : combQA_end_Gr F (fun S : combA_State Ω ↦ (S : Finset Site))
      (fun S : combA_State Ω ↦ (S : Finset Site)) (combQA_conjL F A B) :=
    combQA_end_gr_mul (combQA_end_gr_mul hGA hGL) hGB
  exact ⟨combQA_end_gr_core h1 (combQA_end_gr_toBlock hGL _ _) (combQA_end_gr_toBlock hGL _ _)
      (combQA_end_gr_toBlock hGL _ _) (combQA_end_gr_toBlock hGL _ _),
    combQA_end_gr_core h2 (combQA_end_gr_toBlock hGL' _ _) (combQA_end_gr_toBlock hGL' _ _)
      (combQA_end_gr_toBlock hGL' _ _) (combQA_end_gr_toBlock hGL' _ _),
    combQA_end_gr_core h1 (combQA_end_gr_toBlock hGA _ _) (combQA_end_gr_toBlock hGA _ _)
      (combQA_end_gr_toBlock hGL _ _) (combQA_end_gr_toBlock hGL _ _),
    combQA_end_gr_core h2 (combQA_end_gr_toBlock hGA _ _) (combQA_end_gr_toBlock hGL' _ _)
      (combQA_end_gr_toBlock hGL' _ _) (combQA_end_gr_toBlock hGA _ _)⟩

/-- At zero activity `M₁` and `M₂` are the identity (constant in `s`). -/
theorem combQA_end_M_const {Ω : Finset Site} (𝔅 : Finset Bond) {A B : combA_Mat Ω}
    (hAB : A * B = 1) (hBA : B * A = 1)
    (hc : ∀ S' S, MvPowerSeries.constantCoeff (A S' S) = if S' = S then 1 else 0)
    (Xs : combA_State Ω)
    (M : Matrix {S // combQA_endsP Ω Xs S} {S // combQA_endsP Ω Xs S} (PowerSeries BondSeries))
    (hM : M = combQA_schurM1 (combQA_endsP Ω Xs) (A.map PowerSeries.C)
        (combQA_resolventL (combQA_Tc Ω 𝔅)) ∨
      M = combQA_schurM2 (combQA_endsP Ω Xs) (A.map PowerSeries.C) (combQA_conjL 𝔅 A B))
    (i j : {S // combQA_endsP Ω Xs S}) (n : ℕ) :
    MvPowerSeries.constantCoeff (PowerSeries.coeff n (M i j)) =
      if i = j ∧ n = 0 then 1 else 0 := by
  classical
  obtain ⟨h1, h2, -⟩ := combQA_ends_intertwine 𝔅 hAB hBA hc Xs
  have hA : (A.map (PowerSeries.C : BondSeries →+* PowerSeries BondSeries)).map
      (PowerSeries.map (MvPowerSeries.constantCoeff (σ := Bond) (R := RatFunc ℚ))) = 1 := by
    ext S' S : 1
    rw [Matrix.map_apply, Matrix.map_apply, PowerSeries.map_C, hc, Matrix.one_apply]
    split_ifs
    · rw [map_one]
    · rw [map_zero]
  have hd1 : (1 : Matrix (combA_State Ω) (combA_State Ω) (PowerSeries (RatFunc ℚ))).toBlock
      (combQA_endsP Ω Xs) (fun S ↦ ¬ combQA_endsP Ω Xs S) = 0 := by
    ext S' S : 1
    have hne : (S' : combA_State Ω) ≠ S := fun h ↦ S.2 (h ▸ S'.2)
    rw [Matrix.toBlock_apply, Matrix.zero_apply, Matrix.one_apply_ne hne]
  have hd2 : (1 : Matrix (combA_State Ω) (combA_State Ω) (PowerSeries (RatFunc ℚ))).toBlock
      (fun S ↦ ¬ combQA_endsP Ω Xs S) (combQA_endsP Ω Xs) = 0 := by
    ext S' S : 1
    have hne : (S' : combA_State Ω) ≠ S := fun h ↦ S'.2 (h ▸ S.2)
    rw [Matrix.toBlock_apply, Matrix.zero_apply, Matrix.one_apply_ne hne]
  have hone : M.map (PowerSeries.map
      (MvPowerSeries.constantCoeff (σ := Bond) (R := RatFunc ℚ))) = 1 := by
    rcases hM with rfl | rfl
    · rw [combQA_end_map_schurM1 _ _ _ _ h1, hA]
      unfold combQA_schurM1
      rw [Matrix.toBlock_one_self, hd1, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
    · rw [combQA_end_map_schurM2 _ _ _ _ h2, hA]
      unfold combQA_schurM2
      rw [Matrix.toBlock_one_self, hd2, Matrix.mul_zero, sub_zero]
  have h3 := congrArg (PowerSeries.coeff n) (congrFun (congrFun hone i) j)
  rw [Matrix.map_apply, PowerSeries.coeff_map, Matrix.one_apply] at h3
  rw [h3]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, PowerSeries.coeff_one, true_and]
  · simp only [hij, ↓reduceIte, map_zero, false_and]

section Tree

variable {ζ : ℂ} {r : ℕ} {X : Finset Site} {F : Finset Bond} {A B W : combA_Mat X}

/-- On a cross-section of `2r` sites, an end state `∅, X` is not resonant with an intermediate
state. -/
theorem combQA_end_not_res (hX : X.card = 2 * r) (Xs : combA_State X)
    (hXs : (Xs : Finset Site) = X) {S' S : combA_State X} (hS' : combQA_endsP X Xs S')
    (hS : ¬ combQA_endsP X Xs S) : ¬ combAN_Res r S' S ∧ ¬ combAN_Res r S S' := by
  have key : ¬ combAN_Res r S' S := by
    intro h
    apply combQA_reg_not_dvd hX Xs hXs S hS
    unfold combAN_Res at h
    rcases hS' with h' | h'
    · rw [h'] at h
      simp only [combA_vac, Finset.card_empty, Nat.zero_div, Nat.cast_zero, zero_sub,
        dvd_neg] at h
      exact Int.natCast_dvd_natCast.mp h
    · have hk : (S' : Finset Site).card / 2 = r := by rw [h', hXs, hX]; omega
      rw [hk] at h
      have h2 := dvd_sub (dvd_refl (r : ℤ)) h
      rw [sub_sub_cancel] at h2
      exact Int.natCast_dvd_natCast.mp h2
  exact ⟨key, fun h ↦ key (combAN_res_symm h)⟩

/-- The end state `X` of a cross-section of `2r ≥ 2` sites is not the empty state. -/
theorem combQA_end_ne_vac (hr : 1 ≤ r) (hX : X.card = 2 * r) (Xs : combA_State X)
    (hXs : (Xs : Finset Site) = X) : Xs ≠ combA_vac X := by
  intro h
  have h1 := congrArg (fun S : combA_State X ↦ (S : Finset Site).card) h
  simp only [combA_vac, Finset.card_empty, hXs, hX] at h1
  omega

/-- **ENp2** (l.701-703): the normal form does not couple `P` and `Q` through the required
degree, so in degree `m = 2r - 1` and at `λ = 1` the entry `B'_{X,∅}` of the Schur complement of
`L' = 𝒜 L 𝒜⁻¹` is `-q^r` times the transition coefficient of `W'`. -/
theorem combQA_ends_normal_coeff (hr : 2 ≤ r) (hX : X.card = 2 * r)
    (Xs : combA_State X) (hXs : (Xs : Finset Site) = X) (hF : IsOddSpanTree F X)
    (hW : combA_IsNormalForm ζ r X F A B W) (μ : Bond →₀ ℕ) (hμ : μ.degree = 2 * r - 1) :
    MvPowerSeries.coeff μ (PowerSeries.constantCoeff
        (combQA_schur (combQA_endsP X Xs) (combQA_conjL F A B)
          (combQA_endX X Xs) (combQA_endVac X Xs))) =
      -((RatFunc.X : RatFunc ℚ) ^ r * MvPowerSeries.coeff μ (W Xs (combA_vac X))) := by
  classical
  set d := 2 * (2 * r - 1) with hd
  set N := combQA_CGc F • (combA_diagD X * combA_expTrunc W d) with hNdef
  have hgrc := combAN_grc_of_isResonantNormal hW.2.2.2.2.1
  have hXv := combQA_end_ne_vac (by omega) hX Xs hXs
  have hk : (Xs : Finset Site).card / 2 = r := by rw [hXs, hX]; omega
  have hN := combQA_normal_form_T (subset_bonds_of_isOddSpanTree hF) hW
  have hmap := combQA_end_map_resolventL_congr (combAN_degMk d) (combAN_eqModDeg_iff.mp hN)
  have hT : combQA_end_ConstD (combQA_Tc X F) := (combQA_Tc_hyp 1 X F).1
  have hT1 := combQA_end_constD_conj hW.2.1 hW.2.2.1 hT
  have hN0 : combQA_end_ConstD N := combQA_end_constD_normal F hgrc.noConst d
  have h1 := combQA_end_map_schur (PowerSeries.map (combAN_degMk d)) (combQA_endsP X Xs) _
    (combQA_end_isUnit_det hT1 Xs)
  have h2 := combQA_end_map_schur (PowerSeries.map (combAN_degMk d)) (combQA_endsP X Xs) _
    (combQA_end_isUnit_det hN0 Xs)
  rw [hmap, ← h2] at h1
  have h3 := congrFun (congrFun h1 (combQA_endX X Xs)) (combQA_endVac X Xs)
  simp only [Matrix.map_apply] at h3
  have h4 := congrArg (PowerSeries.coeff 0) h3
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at h4
  have h5 := combAN_degMk_eq_iff.mp h4 μ (by omega)
  rw [combQA_end_conjL_eq F hW.1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h5]
  -- the Schur complement of the normal form is its `PP` block
  have hPQ : (combQA_resolventL N).toBlock (combQA_endsP X Xs)
      (fun S ↦ ¬ combQA_endsP X Xs S) = 0 := by
    ext S' S : 1
    have hne : (S' : combA_State X) ≠ S := fun h ↦ S.2 (h ▸ S'.2)
    rw [Matrix.toBlock_apply, Matrix.zero_apply, combQA_end_resolventL_apply_ne N hne, hNdef,
      combQA_end_normal_apply, combAN_expTrunc_eq_zero hgrc d
        (combQA_end_not_res hX Xs hXs S'.2 S.2).1, mul_zero, mul_zero, map_zero, neg_zero]
  have hS : combQA_schur (combQA_endsP X Xs) (combQA_resolventL N) (combQA_endX X Xs)
      (combQA_endVac X Xs) = combQA_resolventL N Xs (combA_vac X) := by
    unfold combQA_schur
    rw [hPQ, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
    rfl
  rw [hS, combQA_end_resolventL_apply_ne N hXv, map_neg,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_C, map_neg, hNdef,
    combQA_end_normal_apply, combQA_end_coeff_mul_of_lt, combQA_end_constantCoeff_CGc, one_mul,
    MvPowerSeries.coeff_C_mul, combAN_coeff_expTrunc_vac_eq hgrc (by omega) hXv (by omega), hk]
  intro ν hν
  rw [MvPowerSeries.coeff_C_mul, combAN_coeff_expTrunc_vac_lt hgrc d hXv (by omega), mul_zero]

/-- On an all-odd spanning tree `F` of `2r` sites `X`, an exponent supported in `F` with
boundary `X` has degree at least `2r - 1`: its bonds of odd multiplicity are all of `F`. -/
theorem combQA_end_tree_degree (hX : X.card = 2 * r) (hF : IsOddSpanTree F X) {μ : Bond →₀ ℕ}
    (hsup : μ.support ⊆ F) (hb : combA_bdry μ = X) : 2 * r - 1 ≤ μ.degree := by
  classical
  have hO : μ.support.filter (fun b ↦ Odd (μ b)) ⊆ F := (Finset.filter_subset _ _).trans hsup
  have h1 : oddSites (symmDiff (μ.support.filter fun b ↦ Odd (μ b)) F) = ∅ := by
    rw [combAN_oddSites_symmDiff, hF.2.2]
    exact symmDiff_eq_bot.mpr hb
  have h2 : symmDiff (μ.support.filter fun b ↦ Odd (μ b)) F ⊆ F := by
    intro b hb'
    rcases Finset.mem_symmDiff.mp hb' with h | h
    · exact hO h.1
    · exact h.1
  have h3 := bondAcyclic_of_isOddSpanTree hF _ h2 h1
  have h4 : μ.support.filter (fun b ↦ Odd (μ b)) = F := symmDiff_eq_bot.mp h3
  have h5 : F.card ≤ μ.degree := by
    calc F.card = (μ.support.filter fun b ↦ Odd (μ b)).card := by rw [h4]
      _ ≤ μ.support.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ μ.degree := combAN_card_support_le_degree μ
  have h6 := hF.2.1
  omega

/-- On the tree, the off-diagonal entries (between `∅` and `X`) of an `F`-graded matrix on the
end states vanish below degree `2r - 1`. -/
theorem combQA_end_gr_offdiag (hX : X.card = 2 * r) (Xs : combA_State X)
    (hXs : (Xs : Finset Site) = X) (hF : IsOddSpanTree F X)
    {M : Matrix {S // combQA_endsP X Xs S} {S // combQA_endsP X Xs S} (PowerSeries BondSeries)}
    (hM : combQA_end_Gr F (fun i : {S // combQA_endsP X Xs S} ↦ ((i : combA_State X) : Finset Site))
      (fun i : {S // combQA_endsP X Xs S} ↦ ((i : combA_State X) : Finset Site)) M)
    {i j : {S // combQA_endsP X Xs S}} (hij : i ≠ j) (n : ℕ) {μ : Bond →₀ ℕ}
    (hμ : μ.degree < 2 * r - 1) :
    MvPowerSeries.coeff μ (PowerSeries.coeff n (M i j)) = 0 := by
  by_contra h0
  obtain ⟨hsup, hbd⟩ := combQA_end_gr_coeff hM i j n μ h0
  have hvac : ((combA_vac X : combA_State X) : Finset Site) = ∅ := rfl
  have hsd : symmDiff ((i : combA_State X) : Finset Site) ((j : combA_State X) : Finset Site) =
      X := by
    rcases i.2 with hi | hi <;> rcases j.2 with hj | hj
    · exact absurd (Subtype.ext (hi.trans hj.symm)) hij
    · rw [hi, hj, hvac, hXs]
      exact bot_symmDiff X
    · rw [hi, hj, hvac, hXs]
      exact symmDiff_bot X
    · exact absurd (Subtype.ext (hi.trans hj.symm)) hij
  have := combQA_end_tree_degree hX hF hsup (hbd.symm.trans hsd)
  omega

/-- An exponent of degree `1` is a single bond variable. -/
theorem combQA_end_degree_one {μ : Bond →₀ ℕ} (h : μ.degree = 1) :
    ∃ b, μ = Finsupp.single b 1 := by
  classical
  have hne : μ ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hb0 : μ b ≠ 0 := Finsupp.mem_support_iff.mp hb
  have hb1 : μ b ≤ 1 := h ▸ Finsupp.le_degree b μ
  refine ⟨b, ?_⟩
  ext b'
  by_cases hb' : b' = b
  · subst hb'
    rw [Finsupp.single_eq_same]
    omega
  · have hbb : ¬ b = b' := fun h' ↦ hb' h'.symm
    rw [Finsupp.single_apply]
    simp only [hbb, ↓reduceIte]
    by_contra h0
    have h2 : μ b + μ b' ≤ μ.degree := by
      rw [Finsupp.degree_apply, ← Finset.sum_pair (Ne.symm hb')]
      refine Finset.sum_le_sum_of_subset fun c hc ↦ ?_
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact hb
      · rw [Finset.mem_singleton.mp hc]
        exact Finsupp.mem_support_iff.mpr h0
    omega

/-- **ENp2** (l.696-698): the degree properties of `M₁` and `M₂` on the tree. Both reduce to
`I` at zero activity; by the multigrading their off-diagonal entries have degree at least
`m = 2r - 1`, and their diagonal entries have no term of degree one (the non-constant terms have
degree at least two). -/
theorem combQA_ends_M_degree (hX : X.card = 2 * r)
    (Xs : combA_State X) (hXs : (Xs : Finset Site) = X) (hF : IsOddSpanTree F X)
    (hW : combA_IsNormalForm ζ r X F A B W) (hloc : combAN_Loc F A)
    (M : Matrix {S // combQA_endsP X Xs S} {S // combQA_endsP X Xs S} (PowerSeries BondSeries))
    (hM : M = combQA_schurM1 (combQA_endsP X Xs) (A.map PowerSeries.C)
        (combQA_resolventL (combQA_Tc X F)) ∨
      M = combQA_schurM2 (combQA_endsP X Xs) (A.map PowerSeries.C) (combQA_conjL F A B)) :
    (∀ i j n, MvPowerSeries.constantCoeff (PowerSeries.coeff n (M i j)) =
        if i = j ∧ n = 0 then 1 else 0) ∧
      (∀ i j n (μ : Bond →₀ ℕ), i ≠ j → μ.degree < 2 * r - 1 →
        MvPowerSeries.coeff μ (PowerSeries.coeff n (M i j)) = 0) ∧
      ∀ i n (μ : Bond →₀ ℕ), μ.degree = 1 →
        MvPowerSeries.coeff μ (PowerSeries.coeff n (M i i)) = 0 := by
  obtain ⟨-, -, hG1, hG2⟩ := combQA_end_gr_ends F hW.1 hW.2.1 hW.2.2.1 hloc Xs
  have hG : combQA_end_Gr F
      (fun i : {S // combQA_endsP X Xs S} ↦ ((i : combA_State X) : Finset Site))
      (fun i : {S // combQA_endsP X Xs S} ↦ ((i : combA_State X) : Finset Site)) M := by
    rcases hM with rfl | rfl
    · exact hG1
    · exact hG2
  refine ⟨combQA_end_M_const F hW.1 hW.2.1 hW.2.2.1 Xs M hM, fun i j n μ hij hμ ↦
    combQA_end_gr_offdiag hX Xs hXs hF hG hij n hμ, fun i n μ hμ ↦ ?_⟩
  by_contra h0
  obtain ⟨b, rfl⟩ := combQA_end_degree_one hμ
  have hbd := (combQA_end_gr_coeff hG i i n _ h0).2
  rw [symmDiff_self, combAN_bdry_single] at hbd
  exact (Finset.insert_nonempty _ _).ne_empty hbd.symm

/-- If `f` has no term of degree below `|μ|`, then `[c^μ] (f g) = [c^μ] f · g(0)`. -/
theorem combQA_end_coeff_mul_of_lt_left {f g : BondSeries} {μ : Bond →₀ ℕ}
    (hf : ∀ ν : Bond →₀ ℕ, ν.degree < μ.degree → MvPowerSeries.coeff ν f = 0) :
    MvPowerSeries.coeff μ (f * g) =
      MvPowerSeries.coeff μ f * MvPowerSeries.constantCoeff g := by
  rw [mul_comm, combQA_end_coeff_mul_of_lt hf, mul_comm]

/-- A series with coefficients regular at `ζ`, as a series over `regAt ζ`. -/
noncomputable def combQA_end_regLift (f : BondSeries) (h : seriesRegAt ζ f) :
    MvPowerSeries Bond (regAt ζ) :=
  fun μ ↦ ⟨MvPowerSeries.coeff μ f, h μ⟩

/-- The series `combQA_end_regLift f` maps to `f` under the inclusion of the coefficients. -/
theorem combQA_end_map_regLift (f : BondSeries) (h : seriesRegAt ζ f) :
    MvPowerSeries.map (regAt ζ).subtype (combQA_end_regLift f h) = f := by
  ext μ
  rw [MvPowerSeries.coeff_map]
  rfl

/-- The series regular at `(λ, q) = (1, ζ)` are the image of `(regAt ζ)⟦w⟧⟦s⟧`; in particular
they form a subring. -/
theorem combQA_end_regS_iff (x : PowerSeries BondSeries) :
    combQA_RegS ζ x ↔ x ∈ (combQA_reg_incl ζ).range := by
  constructor
  · intro h
    refine ⟨PowerSeries.mk fun n ↦ combQA_end_regLift (PowerSeries.coeff n x) (h n), ?_⟩
    ext n : 1
    rw [combQA_reg_incl, PowerSeries.coeff_map, PowerSeries.coeff_mk, combQA_end_map_regLift]
  · rintro ⟨y, rfl⟩
    exact combQA_reg_incl_regS ζ y

/-- The entries of `M₁ = 𝒜_PP - 𝒜_PQ L_QQ⁻¹ L_QP` are regular at `(λ, q) = (1, ζ)` when `𝒜`
is regular at `ζ`. -/
theorem combQA_end_regS_M1 (hζ : IsPrimitiveRoot ζ r) (hX : X.card = 2 * r)
    (Xs : combA_State X) (hXs : (Xs : Finset Site) = X)
    (hA : ∀ S' S, seriesRegAt ζ (A S' S)) (i j : {S // combQA_endsP X Xs S}) :
    combQA_RegS ζ (combQA_schurM1 (combQA_endsP X Xs) (A.map PowerSeries.C)
      (combQA_resolventL (combQA_Tc X F)) i j) := by
  have hT := combQA_Tc_hyp ζ X F
  obtain ⟨-, hinv, -⟩ := combQA_schur_regular hζ hX Xs hXs _ hT.1 hT.2
  have hA' : ∀ S' S, (A.map (PowerSeries.C : BondSeries →+* PowerSeries BondSeries)) S' S ∈
      (combQA_reg_incl ζ).range := by
    intro S' S
    rw [← combQA_end_regS_iff]
    intro n μ
    rw [Matrix.map_apply, PowerSeries.coeff_C]
    split_ifs
    · exact hA S' S μ
    · rw [map_zero]
      exact Subring.zero_mem _
  have hL : ∀ S' S, combQA_resolventL (combQA_Tc X F) S' S ∈ (combQA_reg_incl ζ).range := by
    intro S' S
    rw [← combQA_reg_map_liftL _ hT.2]
    exact ⟨_, rfl⟩
  rw [combQA_end_regS_iff]
  unfold combQA_schurM1
  rw [Matrix.sub_apply, Matrix.mul_apply]
  refine Subring.sub_mem _ (hA' _ _) (Subring.sum_mem _ fun k _ ↦
    Subring.mul_mem _ ?_ (hL _ _))
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun l _ ↦
    Subring.mul_mem _ (hA' _ _) ((combQA_end_regS_iff _).mp (hinv l k))

/-- **ENp2** (l.698-701): in degree `m = 2r - 1` and at `λ = 1`, the difference between
`B'_{X,∅}` and `B_{X,∅}` is a regular multiple of `1 - q^r` (the specialisation at `λ = 1` of
the manuscript's regular multiples of `λ - 1` and `λ - q^r`), which vanishes at `ζ`. -/
theorem combQA_ends_schur_diff (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ r) (hX : X.card = 2 * r)
    (Xs : combA_State X) (hXs : (Xs : Finset Site) = X) (hF : IsOddSpanTree F X)
    (hW : combA_IsNormalForm ζ r X F A B W) (hloc : combAN_Loc F A) (μ : Bond →₀ ℕ)
    (hμ : μ.degree = 2 * r - 1) :
    ∃ ρ ∈ regAt ζ,
      MvPowerSeries.coeff μ (PowerSeries.constantCoeff
          (combQA_schur (combQA_endsP X Xs) (combQA_conjL F A B)
            (combQA_endX X Xs) (combQA_endVac X Xs))) -
        MvPowerSeries.coeff μ (PowerSeries.constantCoeff
          (combQA_schur (combQA_endsP X Xs) (combQA_resolventL (combQA_Tc X F))
            (combQA_endX X Xs) (combQA_endVac X Xs))) =
        (1 - (RatFunc.X : RatFunc ℚ) ^ r) * ρ := by
  classical
  obtain ⟨-, -, hint⟩ := combQA_ends_intertwine F hW.1 hW.2.1 hW.2.2.1 Xs
  obtain ⟨hGB, hGB', -, -⟩ := combQA_end_gr_ends F hW.1 hW.2.1 hW.2.2.1 hloc Xs
  have hM1 := combQA_ends_M_degree hX Xs hXs hF hW hloc _ (Or.inl rfl)
  have hM2 := combQA_ends_M_degree hX Xs hXs hF hW hloc _ (Or.inr rfl)
  have hXv := combQA_end_ne_vac (by omega) hX Xs hXs
  have hne : combQA_endVac X Xs ≠ combQA_endX X Xs :=
    fun h ↦ hXv (congrArg Subtype.val h).symm
  have hk : (Xs : Finset Site).card / 2 = r := by rw [hXs, hX]; omega
  have hT : combQA_end_ConstD (combQA_Tc X F) := (combQA_Tc_hyp 1 X F).1
  have hT1 := combQA_end_constD_conj hW.2.1 hW.2.2.1 hT
  -- the `(X, ∅)` entry of `B' M₁ = M₂ B`
  have hsum : ∀ f : {S // combQA_endsP X Xs S} → PowerSeries BondSeries,
      ∑ k, f k = f (combQA_endVac X Xs) + f (combQA_endX X Xs) := by
    intro f
    refine Finset.sum_eq_add _ _ hne (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)
    rcases k.2 with h | h
    · exact absurd (Subtype.ext h) hk.1
    · exact absurd (Subtype.ext h) hk.2
  have e := congrFun (congrFun hint (combQA_endX X Xs)) (combQA_endVac X Xs)
  rw [Matrix.mul_apply, Matrix.mul_apply, hsum, hsum] at e
  have e2 := congrArg (fun y ↦ MvPowerSeries.coeff μ (PowerSeries.constantCoeff y)) e
  simp only [map_add, map_mul] at e2
  -- orders and constant terms of the eight entries
  have v1 : ∀ ν : Bond →₀ ℕ, ν.degree < μ.degree → MvPowerSeries.coeff ν
      (PowerSeries.constantCoeff (combQA_schur (combQA_endsP X Xs) (combQA_conjL F A B)
        (combQA_endX X Xs) (combQA_endVac X Xs))) = 0 := by
    intro ν hν
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact combQA_end_gr_offdiag hX Xs hXs hF hGB' hne.symm 0 (by omega)
  have v2 : ∀ ν : Bond →₀ ℕ, ν.degree < μ.degree → MvPowerSeries.coeff ν
      (PowerSeries.constantCoeff (combQA_schurM1 (combQA_endsP X Xs) (A.map PowerSeries.C)
        (combQA_resolventL (combQA_Tc X F)) (combQA_endX X Xs) (combQA_endVac X Xs))) = 0 := by
    intro ν hν
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hM1.2.1 _ _ 0 ν hne.symm (by omega)
  have v3 : ∀ ν : Bond →₀ ℕ, ν.degree < μ.degree → MvPowerSeries.coeff ν
      (PowerSeries.constantCoeff (combQA_schurM2 (combQA_endsP X Xs) (A.map PowerSeries.C)
        (combQA_conjL F A B) (combQA_endX X Xs) (combQA_endVac X Xs))) = 0 := by
    intro ν hν
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hM2.2.1 _ _ 0 ν hne.symm (by omega)
  have v4 : ∀ ν : Bond →₀ ℕ, ν.degree < μ.degree → MvPowerSeries.coeff ν
      (PowerSeries.constantCoeff (combQA_schur (combQA_endsP X Xs)
        (combQA_resolventL (combQA_Tc X F)) (combQA_endX X Xs) (combQA_endVac X Xs))) = 0 := by
    intro ν hν
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact combQA_end_gr_offdiag hX Xs hXs hF hGB hne.symm 0 (by omega)
  have c1 : MvPowerSeries.constantCoeff (PowerSeries.constantCoeff
      (combQA_schurM1 (combQA_endsP X Xs) (A.map PowerSeries.C)
        (combQA_resolventL (combQA_Tc X F)) (combQA_endVac X Xs) (combQA_endVac X Xs))) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hM1.1]
    simp
  have c2 : MvPowerSeries.constantCoeff (PowerSeries.constantCoeff
      (combQA_schur (combQA_endsP X Xs) (combQA_conjL F A B) (combQA_endX X Xs)
        (combQA_endX X Xs))) = 1 - (RatFunc.X : RatFunc ℚ) ^ r := by
    have h := combQA_end_eta_schur hT1 Xs (combQA_endX X Xs) (combQA_endX X Xs)
    rw [← combQA_end_conjL_eq F hW.1] at h
    simp only [↓reduceIte] at h
    rw [← hk]
    exact h
  have c3 : MvPowerSeries.constantCoeff (PowerSeries.constantCoeff
      (combQA_schur (combQA_endsP X Xs) (combQA_resolventL (combQA_Tc X F))
        (combQA_endVac X Xs) (combQA_endVac X Xs))) = 0 := by
    have h := combQA_end_eta_schur hT Xs (combQA_endVac X Xs) (combQA_endVac X Xs)
    simp only [↓reduceIte] at h
    rw [show combQA_end_eta _ = MvPowerSeries.constantCoeff (PowerSeries.constantCoeff _)
      from rfl] at h
    rw [h]
    simp [combQA_endVac, combA_vac]
  have c4 : MvPowerSeries.constantCoeff (PowerSeries.constantCoeff
      (combQA_schurM2 (combQA_endsP X Xs) (A.map PowerSeries.C)
        (combQA_conjL F A B) (combQA_endX X Xs) (combQA_endX X Xs))) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hM2.1]
    simp
  rw [combQA_end_coeff_mul_of_lt_left v1, combQA_end_coeff_mul_of_lt v2,
    combQA_end_coeff_mul_of_lt_left v3, combQA_end_coeff_mul_of_lt v4, c1, c2, c3, c4] at e2
  refine ⟨-MvPowerSeries.coeff μ (PowerSeries.constantCoeff
    (combQA_schurM1 (combQA_endsP X Xs) (A.map PowerSeries.C)
      (combQA_resolventL (combQA_Tc X F)) (combQA_endX X Xs) (combQA_endVac X Xs))),
    Subring.neg_mem _ ?_, ?_⟩
  · have h := combQA_end_regS_M1 (F := F) hζ hX Xs hXs hW.2.2.2.1 (combQA_endX X Xs)
      (combQA_endVac X Xs) 0 μ
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  · linear_combination e2

/-- **ENp2** (l.701-704): the transition coefficient of the normal form at `ζ` is
`-[c^F] B_{X,∅}` at `(λ, q) = (1, ζ)`, where `B` is the Schur complement of `λ I - T`; since
squarefree coefficients coincide in the variables `w` and `c`, it is also `-[w^F] B_{X,∅}` for
the transfer matrix in the variables `w`. -/
theorem combQA_ends_transition (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ r) (hX : X.card = 2 * r)
    (Xs : combA_State X) (hXs : (Xs : Finset Site) = X) (hF : IsOddSpanTree F X)
    (hW : combA_IsNormalForm ζ r X F A B W) (hloc : combAN_Loc F A) :
    ratEval ζ (MvPowerSeries.coeff (bondExp F) (W Xs (combA_vac X))) =
        -ratEval ζ (MvPowerSeries.coeff (bondExp F) (PowerSeries.constantCoeff
          (combQA_schur (combQA_endsP X Xs) (combQA_resolventL (combQA_Tc X F))
            (combQA_endX X Xs) (combQA_endVac X Xs)))) ∧
      ratEval ζ (MvPowerSeries.coeff (bondExp F) (W Xs (combA_vac X))) =
        -ratEval ζ (MvPowerSeries.coeff (bondExp F) (PowerSeries.constantCoeff
          (combQA_schur (combQA_endsP X Xs) (combQA_resolventL (combQA_Tw X F))
            (combQA_endX X Xs) (combQA_endVac X Xs)))) := by
  have hdeg : (bondExp F).degree = 2 * r - 1 := by
    rw [degree_bondExp]
    have := hF.2.1
    omega
  have h3 := combQA_ends_normal_coeff hr hX Xs hXs hF hW (bondExp F) hdeg
  obtain ⟨ρ, hρ, h5⟩ := combQA_ends_schur_diff hr hζ hX Xs hXs hF hW hloc (bondExp F) hdeg
  rw [h3] at h5
  have hw : MvPowerSeries.coeff (bondExp F) (W Xs (combA_vac X)) ∈ regAt ζ :=
    hW.2.2.2.2.1.regular _ _ _
  have hb : MvPowerSeries.coeff (bondExp F) (PowerSeries.constantCoeff
      (combQA_schur (combQA_endsP X Xs) (combQA_resolventL (combQA_Tc X F))
        (combQA_endX X Xs) (combQA_endVac X Xs))) ∈ regAt ζ := by
    have h := combQA_schur_regular_Tc hζ hX Xs hXs F (combQA_endX X Xs) (combQA_endVac X Xs) 0
      (bondExp F)
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  have hXr : (RatFunc.X : RatFunc ℚ) ^ r ∈ regAt ζ := Subring.pow_mem _ (X_mem_regAt ζ) r
  have key : ratEval ζ (MvPowerSeries.coeff (bondExp F) (W Xs (combA_vac X))) =
      -ratEval ζ (MvPowerSeries.coeff (bondExp F) (PowerSeries.constantCoeff
        (combQA_schur (combQA_endsP X Xs) (combQA_resolventL (combQA_Tc X F))
          (combQA_endX X Xs) (combQA_endVac X Xs)))) := by
    have h6 := congrArg (ratEval ζ) h5
    rw [(one_sub_X_pow_mul_mem_regAt_and_ratEval_eq_zero hζ hρ).2,
      ratEval_sub (Subring.neg_mem _ (Subring.mul_mem _ hXr hw)) hb,
      ratEval_neg (Subring.mul_mem _ hXr hw), ratEval_mul hXr hw,
      ratEval_pow (X_mem_regAt ζ), ratEval_X, hζ.pow_eq_one, one_mul] at h6
    linear_combination -h6
  refine ⟨key, ?_⟩
  have hsq := combQA_schur_squarefree F Xs (combQA_endX X Xs) (combQA_endVac X Xs) 0 F
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] at hsq
  rw [key, hsq]

end Tree

end Ising3D
