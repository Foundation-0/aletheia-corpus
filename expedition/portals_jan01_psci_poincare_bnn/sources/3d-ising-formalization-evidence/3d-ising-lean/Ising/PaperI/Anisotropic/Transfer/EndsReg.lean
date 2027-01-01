import Ising.PaperI.Anisotropic.Transfer.Schur
import Ising.PaperI.Anisotropic.Transfer.TransferDefs
import Ising.PaperI.Anisotropic.Transfer.Transfer

/-!
# The Schur complement of `λ I - T` on the two end states (audit entry ENp1)

`manuscript/ising_obstructions_combined.tex`, l.678-685 (proof of Lemma `aniso:ends`). On the
isolated tree, i.e. for a cross-section `X` of `2r` sites, let `P` be the projection onto the two
states `∅, X` and `Q = I - P`. For `L = λ I - T` the Schur complement is
`B = L_PP - L_PQ L_QQ⁻¹ L_QP`; since every intermediate state has `1 ≤ k ≤ r - 1`, the inverse
is regular at `(λ, q) = (1, ζ)`.

Formalisation. The spectral parameter is `λ = 1 + s` with `s` a formal variable, so the matrices
have entries in `BondSeries⟦s⟧` (`combQA_MatS`, `combQA_resolventL`); "regular at
`(λ, q) = (1, ζ)`" means that all coefficients, in `s` and in the bond variables, are rational
functions of `q` regular at `ζ` (`combQA_RegS`): this is the expansion at `λ = 1` of a rational
function of `(λ, q)` regular at `(1, ζ)`, and the value at `(1, ζ)` is the value at `ζ` of the
coefficient of `s⁰`.

* `combQA_schur_regular` (ENp1): for every matrix `T` on the states of `X` with regular
  coefficients and `T = D` at zero activity, the block `L_QQ` is invertible, and `L_QQ⁻¹` and the
  Schur complement `B` are regular at `(1, ζ)`.
* `combQA_schur_regular_Tw`, `combQA_schur_regular_Tc`: the transfer matrix in the variables `w`
  and `c` satisfies the hypotheses.

Proof of ENp1. The series with regular coefficients are the image of the power series ring
`(regAt ζ)⟦w⟧⟦s⟧` under the coefficientwise inclusion `combQA_reg_incl`. The matrix `L` is the
image of a matrix `L̃` over that ring (`combQA_reg_liftL`); the constant coefficient of
`det L̃_QQ` is `∏_{S ∈ Q} (1 - q^{k(S)})`, a unit of `regAt ζ`, so `L̃_QQ` is invertible over
`(regAt ζ)⟦w⟧⟦s⟧`, and `L_QQ⁻¹` and `B` are the images of `L̃_QQ⁻¹` and of the Schur complement
of `L̃`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- Matrices on the states of `Ω` with entries in `BondSeries⟦s⟧`, `s = λ - 1`. -/
abbrev combQA_MatS (Ω : Finset Site) : Type :=
  Matrix (combA_State Ω) (combA_State Ω) (PowerSeries BondSeries)

/-- `L = λ I - T` with `λ = 1 + s`. -/
noncomputable def combQA_resolventL {Ω : Finset Site} (T : combA_Mat Ω) : combQA_MatS Ω :=
  ((1 : PowerSeries BondSeries) + PowerSeries.X) • (1 : combQA_MatS Ω) -
    T.map (PowerSeries.C : BondSeries →+* PowerSeries BondSeries)

/-- Regularity at `(λ, q) = (1, ζ)`: every coefficient, in `s = λ - 1` and in the bond variables,
is regular at `ζ`. -/
def combQA_RegS (ζ : ℂ) (x : PowerSeries BondSeries) : Prop :=
  ∀ n : ℕ, seriesRegAt ζ (PowerSeries.coeff n x)

/-- The two end states `∅` and `X` (the range of the projection `P`). -/
def combQA_endsP (Ω : Finset Site) (X : combA_State Ω) (S : combA_State Ω) : Prop :=
  S = combA_vac Ω ∨ S = X

/-- Membership in the end states is decidable. -/
instance combQA_endsP_decidable (Ω : Finset Site) (X : combA_State Ω) :
    DecidablePred (combQA_endsP Ω X) := fun S ↦ by
  unfold combQA_endsP
  infer_instance

/-! ### Series with regular coefficients as a power series ring -/

/-- The coefficientwise inclusion of `(regAt ζ)⟦w⟧⟦s⟧` into `ℚ(q)⟦w⟧⟦s⟧`; its image consists of
the series regular at `(λ, q) = (1, ζ)`. -/
noncomputable def combQA_reg_incl (ζ : ℂ) :
    PowerSeries (MvPowerSeries Bond (regAt ζ)) →+* PowerSeries BondSeries :=
  PowerSeries.map (MvPowerSeries.map (regAt ζ).subtype)

/-- Every series in the image of `combQA_reg_incl` is regular at `(1, ζ)`. -/
theorem combQA_reg_incl_regS (ζ : ℂ) (y : PowerSeries (MvPowerSeries Bond (regAt ζ))) :
    combQA_RegS ζ (combQA_reg_incl ζ y) := by
  intro n μ
  rw [combQA_reg_incl, PowerSeries.coeff_map, MvPowerSeries.coeff_map]
  exact (MvPowerSeries.coeff μ (PowerSeries.coeff n y)).2

/-- A matrix of series with regular coefficients, as a matrix over `(regAt ζ)⟦w⟧`. -/
noncomputable def combQA_reg_liftT {ζ : ℂ} {Ω : Finset Site} (T : combA_Mat Ω)
    (hT : ∀ S' S : combA_State Ω, seriesRegAt ζ (T S' S)) :
    Matrix (combA_State Ω) (combA_State Ω) (MvPowerSeries Bond (regAt ζ)) :=
  fun S' S μ ↦ ⟨MvPowerSeries.coeff μ (T S' S), hT S' S μ⟩

/-- The matrix `combQA_reg_liftT T` maps to `T` under the inclusion of the coefficients. -/
theorem combQA_reg_map_liftT {ζ : ℂ} {Ω : Finset Site} (T : combA_Mat Ω)
    (hT : ∀ S' S : combA_State Ω, seriesRegAt ζ (T S' S)) (S' S : combA_State Ω) :
    MvPowerSeries.map (regAt ζ).subtype (combQA_reg_liftT T hT S' S) = T S' S := by
  ext μ
  rw [MvPowerSeries.coeff_map]
  rfl

/-- The constant coefficient of an entry of `combQA_reg_liftT T` is that of the entry of `T`. -/
theorem combQA_reg_constantCoeff_liftT {ζ : ℂ} {Ω : Finset Site} (T : combA_Mat Ω)
    (hT : ∀ S' S : combA_State Ω, seriesRegAt ζ (T S' S)) (S' S : combA_State Ω) :
    ((MvPowerSeries.constantCoeff (combQA_reg_liftT T hT S' S) : regAt ζ) : RatFunc ℚ) =
      MvPowerSeries.constantCoeff (T S' S) :=
  rfl

/-- The matrix `L̃ = (1 + s) I - T̃` over `(regAt ζ)⟦w⟧⟦s⟧` lifting `L = λ I - T`. -/
noncomputable def combQA_reg_liftL {ζ : ℂ} {Ω : Finset Site} (T : combA_Mat Ω)
    (hT : ∀ S' S : combA_State Ω, seriesRegAt ζ (T S' S)) :
    Matrix (combA_State Ω) (combA_State Ω) (PowerSeries (MvPowerSeries Bond (regAt ζ))) :=
  ((1 : PowerSeries (MvPowerSeries Bond (regAt ζ))) + PowerSeries.X) •
      (1 : Matrix (combA_State Ω) (combA_State Ω) (PowerSeries (MvPowerSeries Bond (regAt ζ)))) -
    (combQA_reg_liftT T hT).map
      (PowerSeries.C : MvPowerSeries Bond (regAt ζ) →+* PowerSeries (MvPowerSeries Bond (regAt ζ)))

/-- The matrix `L = λ I - T` is the image of `combQA_reg_liftL T`. -/
theorem combQA_reg_map_liftL {ζ : ℂ} {Ω : Finset Site} (T : combA_Mat Ω)
    (hT : ∀ S' S : combA_State Ω, seriesRegAt ζ (T S' S)) :
    (combQA_reg_liftL T hT).map (combQA_reg_incl ζ) = combQA_resolventL T := by
  ext S' S : 1
  simp only [combQA_reg_liftL, combQA_resolventL, Matrix.map_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_sub, map_mul, map_add, map_one]
  rw [combQA_reg_incl, PowerSeries.map_X, PowerSeries.map_C, combQA_reg_map_liftT]
  split_ifs
  · rw [map_one]
  · rw [map_zero]

/-- The value at `(λ, w) = (1, 0)`: the constant coefficient in `s`, then in the bond
variables, as a ring homomorphism `(regAt ζ)⟦w⟧⟦s⟧ → regAt ζ`. -/
noncomputable def combQA_reg_eps (ζ : ℂ) :
    PowerSeries (MvPowerSeries Bond (regAt ζ)) →+* regAt ζ :=
  (MvPowerSeries.constantCoeff (σ := Bond) (R := regAt ζ)).comp PowerSeries.constantCoeff

/-- A series over `regAt ζ` whose value at `(λ, w) = (1, 0)` is a unit is a unit. -/
theorem combQA_reg_isUnit_of_eps {ζ : ℂ} (y : PowerSeries (MvPowerSeries Bond (regAt ζ)))
    (h : IsUnit (combQA_reg_eps ζ y)) : IsUnit y :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (MvPowerSeries.isUnit_iff_constantCoeff.mpr h)

/-- A function regular at `ζ` with non-zero value at `ζ` is a unit of `regAt ζ`. -/
theorem combQA_reg_isUnit_regAt {ζ : ℂ} (a : regAt ζ) (h : ratEval ζ a ≠ 0) : IsUnit a := by
  have h0 : (a : RatFunc ℚ) ≠ 0 := by
    intro h'
    rw [h'] at h
    exact h (ratEval_zero ζ)
  refine IsUnit.of_mul_eq_one ⟨(a : RatFunc ℚ)⁻¹, inv_mem_regAt h⟩ (Subtype.ext ?_)
  exact mul_inv_cancel₀ h0

/-- The entries of `L̃` at `(λ, w) = (1, 0)`: the matrix is `I - D`. -/
theorem combQA_reg_eps_liftL {ζ : ℂ} {Ω : Finset Site} (T : combA_Mat Ω)
    (hT0 : ∀ S' S : combA_State Ω, MvPowerSeries.constantCoeff (T S' S) =
      if S' = S then (RatFunc.X : RatFunc ℚ) ^ ((S : Finset Site).card / 2) else 0)
    (hT : ∀ S' S : combA_State Ω, seriesRegAt ζ (T S' S)) (S' S : combA_State Ω) :
    ((combQA_reg_eps ζ (combQA_reg_liftL T hT S' S) : regAt ζ) : RatFunc ℚ) =
      if S' = S then 1 - (RatFunc.X : RatFunc ℚ) ^ ((S : Finset Site).card / 2) else 0 := by
  simp only [combQA_reg_liftL, combQA_reg_eps, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.map_apply, smul_eq_mul, RingHom.comp_apply, map_sub, map_mul,
    map_add, map_one, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, map_zero,
    add_zero, one_mul]
  rw [AddSubgroupClass.coe_sub, combQA_reg_constantCoeff_liftT, hT0]
  split_ifs
  · simp
  · simp

/-- An intermediate state `S ≠ ∅, X` of a cross-section `X` of `2r` sites has
`1 ≤ k(S) ≤ r - 1`, so that `r ∤ k(S)`. -/
theorem combQA_reg_not_dvd {r : ℕ} {X : Finset Site} (hX : X.card = 2 * r)
    (Xs : combA_State X) (hXs : (Xs : Finset Site) = X) (S : combA_State X)
    (hS : ¬ combQA_endsP X Xs S) : ¬ r ∣ (S : Finset Site).card / 2 := by
  obtain ⟨hsub, heven⟩ := mem_evenStates.mp S.2
  have h1 : (S : Finset Site) ≠ ∅ := fun h ↦ hS (Or.inl (Subtype.ext h))
  have h2 : (S : Finset Site) ≠ X := fun h ↦ hS (Or.inr (Subtype.ext (h.trans hXs.symm)))
  have h3 : (S : Finset Site).card ≠ 0 := fun h ↦ h1 (Finset.card_eq_zero.mp h)
  have h4 : (S : Finset Site).card < X.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, h2⟩)
  obtain ⟨m, hm⟩ := heven
  intro hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **ENp1** (l.678-685). Let `X` be a cross-section of `2r` sites, `ζ` a primitive `r`-th root
of unity and `T` a matrix on the states of `X` with coefficients regular at `ζ` and equal to
`D = diag(q^{k(S)})` at zero activity. With `P` the two states `∅, X`, `Q` the others and
`L = λ I - T`: the block `L_QQ` is invertible, and its inverse and the Schur complement
`B = L_PP - L_PQ L_QQ⁻¹ L_QP` are regular at `(λ, q) = (1, ζ)` (every intermediate state has
`1 ≤ k ≤ r - 1`). -/
theorem combQA_schur_regular {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {X : Finset Site}
    (hX : X.card = 2 * r) (Xs : combA_State X) (hXs : (Xs : Finset Site) = X)
    (T : combA_Mat X)
    (hT0 : ∀ S' S : combA_State X, MvPowerSeries.constantCoeff (T S' S) =
      if S' = S then (RatFunc.X : RatFunc ℚ) ^ ((S : Finset Site).card / 2) else 0)
    (hTreg : ∀ S' S : combA_State X, seriesRegAt ζ (T S' S)) :
    IsUnit ((combQA_resolventL T).toBlock (fun S ↦ ¬ combQA_endsP X Xs S)
        fun S ↦ ¬ combQA_endsP X Xs S).det ∧
      (∀ i j, combQA_RegS ζ (((combQA_resolventL T).toBlock (fun S ↦ ¬ combQA_endsP X Xs S)
        fun S ↦ ¬ combQA_endsP X Xs S)⁻¹ i j)) ∧
      ∀ i j, combQA_RegS ζ (combQA_schur (combQA_endsP X Xs) (combQA_resolventL T) i j) := by
  classical
  set Lt := combQA_reg_liftL T hTreg with hLt
  set Q : combA_State X → Prop := fun S ↦ ¬ combQA_endsP X Xs S with hQ
  -- the blocks of `L` are the images of the blocks of `L̃`
  have hblk : ∀ p q : combA_State X → Prop,
      (combQA_resolventL T).toBlock p q = (Lt.toBlock p q).map (combQA_reg_incl ζ) := by
    intro p q
    rw [← combQA_reg_map_liftL T hTreg]
    rfl
  -- the determinant of `L̃_QQ` is a unit
  have hdet : IsUnit (Lt.toBlock Q Q).det := by
    refine combQA_reg_isUnit_of_eps _ ?_
    have hdiag : (combQA_reg_eps ζ).mapMatrix (Lt.toBlock Q Q) =
        Matrix.diagonal fun S : {S // Q S} ↦ combQA_reg_eps ζ (Lt S.1 S.1) := by
      ext S' S : 1
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.toBlock_apply, Matrix.diagonal_apply]
      split_ifs with h
      · rw [h]
      · refine Subtype.ext ?_
        rw [combQA_reg_eps_liftL T hT0 hTreg]
        have : (S' : combA_State X) ≠ S := fun h' ↦ h (Subtype.ext h')
        simp only [this, ↓reduceIte, ZeroMemClass.coe_zero]
    rw [RingHom.map_det, hdiag, Matrix.det_diagonal]
    refine IsUnit.prod_univ_iff.mpr fun S ↦ combQA_reg_isUnit_regAt _ ?_
    rw [combQA_reg_eps_liftL T hT0 hTreg]
    simp only [↓reduceIte]
    exact ratEval_one_sub_X_pow_ne_zero hζ (combQA_reg_not_dvd hX Xs hXs S.1 S.2)
  -- the inverse of `L_QQ` is the image of the inverse of `L̃_QQ`
  have hinv : ((combQA_resolventL T).toBlock Q Q)⁻¹ =
      ((Lt.toBlock Q Q)⁻¹).map (combQA_reg_incl ζ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hblk, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hdet,
      Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [hblk, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hdet.map _
  · rw [hinv]
    exact combQA_reg_incl_regS ζ _
  · unfold combQA_schur
    rw [hinv]
    simp only [hblk]
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_sub _ (map_sub (combQA_reg_incl ζ))]
    exact combQA_reg_incl_regS ζ _

/-! ### The transfer matrices satisfy the hypotheses -/

/-- The transfer matrix in the variables `w` has regular coefficients and equals `D` at zero
activity. -/
theorem combQA_Tw_hyp (ζ : ℂ) (Ω : Finset Site) (𝔅 : Finset Bond) :
    (∀ S' S : combA_State Ω, MvPowerSeries.constantCoeff (combQA_Tw Ω 𝔅 S' S) =
      if S' = S then (RatFunc.X : RatFunc ℚ) ^ ((S : Finset Site).card / 2) else 0) ∧
      ∀ S' S : combA_State Ω, seriesRegAt ζ (combQA_Tw Ω 𝔅 S' S) := by
  have hentry : ∀ S' S : combA_State Ω, combQA_Tw Ω 𝔅 S' S =
      MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((S' : Finset Site).card / 2)) *
        bondSource 𝔅 (symmDiff (S : Finset Site) S') := by
    intro S' S
    rw [combQA_Tw, combA_diagD, Matrix.diagonal_mul]
    rfl
  refine ⟨fun S' S ↦ ?_, fun S' S μ ↦ ?_⟩
  · rw [hentry, map_mul, MvPowerSeries.constantCoeff_C, constantCoeff_bondSource]
    by_cases h : S' = S
    · subst h
      simp
    · have hne : symmDiff (S : Finset Site) S' ≠ ∅ := by
        intro h'
        rw [← Finset.bot_eq_empty, symmDiff_eq_bot] at h'
        exact h (Subtype.ext h'.symm)
      simp only [hne, h, ↓reduceIte, mul_zero]
  · rw [hentry, MvPowerSeries.coeff_C_mul]
    exact Subring.mul_mem _ (Subring.pow_mem _ (X_mem_regAt ζ) _)
      (coeff_bondSource_mem_regAt ζ 𝔅 _ μ)

/-- The coefficients of `tanh x = sinh x / cosh x` are rational numbers, hence regular
everywhere. -/
theorem combQA_reg_coeff_tanhS (z : ℂ) (n : ℕ) :
    PowerSeries.coeff n combQA_tanhS ∈ regAt z := by
  have hs : combQA_sinhS = PowerSeries.map (algebraMap ℚ (RatFunc ℚ))
      (PowerSeries.mk fun n ↦ if Odd n then ((n.factorial : ℚ))⁻¹ else 0) := by
    ext n
    rw [combQA_sinhS, PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs <;> simp
  have hc : combQA_coshS = PowerSeries.map (algebraMap ℚ (RatFunc ℚ))
      (PowerSeries.mk fun n ↦ if Even n then ((n.factorial : ℚ))⁻¹ else 0) := by
    ext n
    rw [combQA_coshS, PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs <;> simp
  have hc0 : PowerSeries.constantCoeff
      (PowerSeries.mk fun n ↦ if Even n then ((n.factorial : ℚ))⁻¹ else 0) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp
  have hsech : combQA_sechS = PowerSeries.map (algebraMap ℚ (RatFunc ℚ))
      (PowerSeries.mk fun n ↦ if Even n then ((n.factorial : ℚ))⁻¹ else 0)⁻¹ := by
    rw [combQA_sechS, PowerSeries.inv_eq_iff_mul_eq_one
      (by rw [combQA_constantCoeff_coshS]; exact one_ne_zero), hc, ← map_mul,
      PowerSeries.inv_mul_cancel _ hc0, map_one]
  rw [combQA_tanhS, hs, hsech, ← map_mul, PowerSeries.coeff_map]
  exact algebraMap_rat_mem_regAt z _

/-- The series `tanh c_b` has regular coefficients. -/
theorem combQA_reg_tanh (z : ℂ) (b : Bond) : seriesRegAt z (combQA_tanh b) := by
  intro μ
  rw [combQA_tanh, combQA_coeff_subst_X]
  split_ifs
  · exact combQA_reg_coeff_tanhS z _
  · exact Subring.zero_mem _

/-- The transfer matrix in the variables `c` has regular coefficients and equals `D` at zero
activity. -/
theorem combQA_Tc_hyp (ζ : ℂ) (Ω : Finset Site) (𝔅 : Finset Bond) :
    (∀ S' S : combA_State Ω, MvPowerSeries.constantCoeff (combQA_Tc Ω 𝔅 S' S) =
      if S' = S then (RatFunc.X : RatFunc ℚ) ^ ((S : Finset Site).card / 2) else 0) ∧
      ∀ S' S : combA_State Ω, seriesRegAt ζ (combQA_Tc Ω 𝔅 S' S) := by
  classical
  have hentry : ∀ S' S : combA_State Ω, combQA_Tc Ω 𝔅 S' S =
      MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ ((S' : Finset Site).card / 2)) *
        ∑ B ∈ 𝔅.powerset.filter (fun B ↦ oddSites B = symmDiff (S : Finset Site) S'),
          ∏ b ∈ B, combQA_tanh b := by
    intro S' S
    rw [combQA_Tc, combA_diagD, Matrix.diagonal_mul]
    rfl
  refine ⟨fun S' S ↦ ?_, fun S' S μ ↦ ?_⟩
  · rw [hentry, map_mul, MvPowerSeries.constantCoeff_C, map_sum]
    simp only [map_prod, (combQA_coeff_tanh _).1, Finset.prod_const]
    by_cases h : S' = S
    · subst h
      rw [Finset.sum_eq_single ∅]
      · simp
      · intro B _ hB
        exact zero_pow fun h0 ↦ hB (Finset.card_eq_zero.mp h0)
      · intro h'
        exact absurd (Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset 𝔅, by
          rw [oddSites_empty, symmDiff_self, Finset.bot_eq_empty]⟩) h'
    · rw [Finset.sum_eq_zero, mul_zero]
      · simp only [h, ↓reduceIte]
      · intro B hB
        refine zero_pow fun h0 ↦ ?_
        rw [Finset.card_eq_zero] at h0
        subst h0
        have h' := (Finset.mem_filter.mp hB).2
        rw [oddSites_empty, eq_comm, ← Finset.bot_eq_empty, symmDiff_eq_bot] at h'
        exact h (Subtype.ext h'.symm)
  · rw [hentry, MvPowerSeries.coeff_C_mul]
    refine Subring.mul_mem _ (Subring.pow_mem _ (X_mem_regAt ζ) _) ?_
    exact seriesRegBelow_sum _ _ (fun B _ ↦ seriesRegBelow_prod _ _ fun b _ ν _ ↦
      combQA_reg_tanh ζ b ν) μ (Nat.lt_succ_self _)

/-- **ENp1** for the transfer matrix `T = D ∏ (I + w_b X_b)` of a set of bonds on `X`. -/
theorem combQA_schur_regular_Tw {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {X : Finset Site}
    (hX : X.card = 2 * r) (Xs : combA_State X) (hXs : (Xs : Finset Site) = X)
    (𝔅 : Finset Bond) :
    ∀ i j, combQA_RegS ζ
      (combQA_schur (combQA_endsP X Xs) (combQA_resolventL (combQA_Tw X 𝔅)) i j) :=
  (combQA_schur_regular hζ hX Xs hXs _ (combQA_Tw_hyp ζ X 𝔅).1 (combQA_Tw_hyp ζ X 𝔅).2).2.2

/-- **ENp1** for the transfer matrix in the variables `c_b = artanh w_b`. -/
theorem combQA_schur_regular_Tc {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {X : Finset Site}
    (hX : X.card = 2 * r) (Xs : combA_State X) (hXs : (Xs : Finset Site) = X)
    (𝔅 : Finset Bond) :
    ∀ i j, combQA_RegS ζ
      (combQA_schur (combQA_endsP X Xs) (combQA_resolventL (combQA_Tc X 𝔅)) i j) :=
  (combQA_schur_regular hζ hX Xs hXs _ (combQA_Tc_hyp ζ X 𝔅).1 (combQA_Tc_hyp ζ X 𝔅).2).2.2

end Ising3D
