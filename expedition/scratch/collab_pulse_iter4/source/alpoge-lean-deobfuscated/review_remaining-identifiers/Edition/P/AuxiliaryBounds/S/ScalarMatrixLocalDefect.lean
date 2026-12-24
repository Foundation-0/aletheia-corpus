/- Reading edition
Defines a local defect for scalar multiplication by a nonzero algebraic integer on
subspaces and proves additivity, integer values via p-adic valuation, finiteness,
monotonicity, and a Lipschitz bound in subspace distance.
-/

module
public import P.AuxiliaryBounds.E.EquivariantScalarExtensions
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.AuxiliaryBounds.I.InvariantDefectMonotonicity
public import P.AuxiliaryBounds.A.AlgebraicIntegerDividesItsNorm

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace ScalarDefect
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem det_regScalarMatrix_ne_zero (ω : Module.Basis D ℤ (𝓞 L)) (a : 𝓞 L) (ha : a ≠ 0) :
    (intMatrixCast ℚ (reg2 ω (a • (1 : Matrix κ κ (𝓞 L))))).det ≠ 0 := by
  have hinj : Function.Injective (reg2 ω (a • (1 : Matrix κ κ (𝓞 L)))).mulVec := by
    refine reg_mulVec_injective ω ?_
    intro x y h
    have e : ∀ z : κ → 𝓞 L, (a • (1 : Matrix κ κ (𝓞 L))).mulVec z = a • z := fun z => by
      rw [Matrix.smul_one_eq_diagonal]
      funext i
      simp [Matrix.mulVec_diagonal]
    have h' : a • x = a • y := by rw [← e, ← e]; exact h
    exact smul_right_injective _ ha h'
  have hScalarMatrixDetNeZero : (reg2 ω (a • (1 : Matrix κ κ (𝓞 L)))).det ≠ 0 := by
    intro h0
    obtain ⟨v, hWitness, hVNeZero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hWitness (hinj (by rw [hVNeZero, Matrix.mulVec_zero]))
  have hc : (intMatrixCast ℚ (reg2 ω (a • (1 : Matrix κ κ (𝓞 L))))).det =
      ((reg2 ω (a • (1 : Matrix κ κ (𝓞 L)))).det : ℚ) :=
    (RingHom.map_det (Int.castRingHom ℚ) _).symm
  rw [hc]
  exact_mod_cast hScalarMatrixDetNeZero

omit [NumberField L] [Fintype κ] in
theorem to_f_smul_one (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (algebraMap (𝓞 L) L a) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [toF]
  · simp [toF, h]

end ScalarDefect

namespace ScalarExtensionData2
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticModel} (DimensionMeasure : ScalarExtensionData2 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

def scalarDefect (ℓ : Nat.Primes) (a : 𝓞 L) (S : DimensionMeasure.W.M.Sub κ) : ℝ≥0∞ :=
  A.localMapDefect ℓ (reg2 ω (a • (1 : Matrix κ κ (𝓞 L)))) (DimensionMeasure.e κ S)

theorem map_scalar_smul_one_eq (c : L) (hc : c ≠ 0) (S : DimensionMeasure.W.M.Sub κ) : S.map (c • (1 : Matrix κ κ L)) = S := by
  apply SubmoduleModel.Sub.ext
  intro x
  simp only [SubmoduleModel.Sub.mem_map2, arithmeticAction_smul, arithmeticAction_one, LinearMap.smul_apply, LinearMap.id_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact S.1.smul_mem c hy
  · intro hx
    exact ⟨c⁻¹ • x, S.1.smul_mem _ hx, by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]⟩

theorem commutant_scalar_eq (hb : ∀ j, b j = (ω j : L)) (a : 𝓞 L) (ha : a ≠ 0) (S : DimensionMeasure.W.M.Sub κ) :
    ArithmeticModel.mapIntMatrix (reg2 ω (a • (1 : Matrix κ κ (𝓞 L)))) (DimensionMeasure.e κ S) = DimensionMeasure.e κ S := by
  have hc : intMatrixCast ℚ (reg2 ω (a • (1 : Matrix κ κ (𝓞 L)))) = reg2 b (toF (a • (1 : Matrix κ κ (𝓞 L)))) :=
    (reg_toF_eq_map_intCast ω b hb _).symm
  have ha' : algebraMap (𝓞 L) L a ≠ 0 := by simpa using ha
  show SubmoduleModel.Sub.map _ (DimensionMeasure.e κ S) = _
  rw [hc, ← DimensionMeasure.e_map, ScalarDefect.to_f_smul_one, DimensionMeasure.map_scalar_smul_one_eq _ ha']

theorem kernel_scalar_eq_bot (a : 𝓞 L) (ha : a ≠ 0) (S : DimensionMeasure.W.M.Sub κ) :
    ArithmeticModel.infKer (reg2 ω (a • (1 : Matrix κ κ (𝓞 L)))) (DimensionMeasure.e κ S) = ⊥ := by
  have hu : IsUnit (intMatrixCast ℚ (reg2 ω (a • (1 : Matrix κ κ (𝓞 L))))).det :=
    isUnit_iff_ne_zero.mpr (ScalarDefect.det_regScalarMatrix_ne_zero ω a ha)
  show DimensionMeasure.e κ S ⊓ SubmoduleModel.Sub.comap2 _ ⊥ = ⊥
  rw [← SubmoduleModel.Sub.map_eq_comap_of_inverse (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu), SubmoduleModel.Sub.map_bot2,
    inf_bot_eq]

theorem scalarDefect_mul (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a a' : 𝓞 L) (ha : a ≠ 0)
    (ha' : a' ≠ 0) (S : DimensionMeasure.W.M.Sub κ) :
    DimensionMeasure.scalarDefect ω ℓ (a * a') S = DimensionMeasure.scalarDefect ω ℓ a S + DimensionMeasure.scalarDefect ω ℓ a' S := by
  have hm : (a * a') • (1 : Matrix κ κ (𝓞 L)) = (a • (1 : Matrix κ κ (𝓞 L))) * (a' • 1) := by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have key := ArithmeticModel.extendedLocalDefect_mul_add_rel ℓ (reg2 ω (a • (1 : Matrix κ κ (𝓞 L)))) (reg2 ω (a' • (1 : Matrix κ κ (𝓞 L))))
    (DimensionMeasure.e κ S)
  rw [← reg_mul, ← hm, DimensionMeasure.commutant_scalar_eq ω hb a' ha' S, DimensionMeasure.kernel_scalar_eq_bot ω a ha S,
    DimensionMeasure.kernel_scalar_eq_bot ω (a * a') (mul_ne_zero ha ha') S] at key
  unfold scalarDefect
  simpa [ArithmeticModel.lift_bot, MeasuredSystem.rel_self] using key

theorem scalarDefect_intCast (ℓ : Nat.Primes) (q : ℤ) (hq : q ≠ 0) (S : DimensionMeasure.W.M.Sub κ) :
    DimensionMeasure.scalarDefect ω ℓ (q : 𝓞 L) S =
      ENNReal.ofReal (padicValInt ℓ q * (Fintype.card D * FiniteRankModel.size2 S)) := by
  have hr : reg2 ω ((q : 𝓞 L) • (1 : Matrix κ κ (𝓞 L))) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
    ext ⟨k, d⟩ ⟨i, c⟩
    by_cases hki : k = i
    · subst hki
      by_cases hdc : d = c
      · subst hdc
        simp [reg2, ← zsmul_eq_mul]
      · simp [reg2, ← zsmul_eq_mul, Finsupp.single_apply, Ne.symm hdc, hdc]
    · simp [reg2, Matrix.one_apply, hki]
  have h1 : ArithmeticModel.mapIntMatrix (1 : Matrix (κ × D) (κ × D) ℤ) (DimensionMeasure.e κ S) = DimensionMeasure.e κ S := by
    show SubmoduleModel.Sub.map (intMatrixCast ℚ 1) _ = _
    rw [intMatrixCast, Matrix.map_one _ Int.cast_zero Int.cast_one, SubmoduleModel.Sub.map_one2]
  unfold scalarDefect
  rw [hr, ArithmeticModel.extendedLocalDefect_smul ℓ hq, ArithmeticModel.extendedLocalDefect_of_left_inverse ℓ (s := 1) (Matrix.one_mul 1), h1, DimensionMeasure.eqMap, zero_add]

theorem exists_mul_eq_norm2 (a : 𝓞 L) (ha : a ≠ 0) : ∃ a' : 𝓞 L, a * a' = (Algebra.norm ℤ a : 𝓞 L) :=
  NormDivisibility.exists_mul_eq_norm2 a

theorem cofactor_ne_zero {a a' : 𝓞 L} (ha : a ≠ 0) (h : a * a' = (Algebra.norm ℤ a : 𝓞 L)) : a' ≠ 0 := by
  rintro rfl
  rw [mul_zero] at h
  exact ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha) (by exact_mod_cast h.symm)

theorem scalarDefect_ne_top (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S : DimensionMeasure.W.M.Sub κ) : DimensionMeasure.scalarDefect ω ℓ a S ≠ ⊤ := by
  obtain ⟨a', ha'⟩ := exists_mul_eq_norm2 a ha
  have e := DimensionMeasure.scalarDefect_mul ω hb ℓ a a' ha (cofactor_ne_zero ha ha') S
  rw [ha', DimensionMeasure.scalarDefect_intCast ω ℓ _ ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha) S] at e
  intro htop
  rw [htop, top_add] at e
  exact ENNReal.ofReal_ne_top e

theorem scalarDefect_mono (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : DimensionMeasure.W.M.Sub κ} (h : S ≤ S') : DimensionMeasure.scalarDefect ω ℓ a S ≤ DimensionMeasure.scalarDefect ω ℓ a S' :=
  DefectMonotone.local_defect_mono_of_invariant ℓ (ScalarDefect.det_regScalarMatrix_ne_zero ω a ha)
    (OrderHomClass.mono (DimensionMeasure.e κ) h) (DimensionMeasure.commutant_scalar_eq ω hb a ha S) (DimensionMeasure.commutant_scalar_eq ω hb a ha S')

theorem dim_nonneg3 (S : DimensionMeasure.W.M.Sub κ) : 0 ≤ FiniteRankModel.size2 S := by
  simpa [FiniteRankModel.dim_bot] using FiniteRankModel.dim_strictMono.monotone (bot_le : (⊥ : DimensionMeasure.W.M.Sub κ) ≤ S)

theorem scalarDefect_le_add_dim_diff (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : DimensionMeasure.W.M.Sub κ} (h : S ≤ S') :
    DimensionMeasure.scalarDefect ω ℓ a S' ≤ DimensionMeasure.scalarDefect ω ℓ a S +
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (FiniteRankModel.size2 S' - FiniteRankModel.size2 S)) := by
  obtain ⟨a', ha'⟩ := exists_mul_eq_norm2 a ha
  have hScalarAux := cofactor_ne_zero ha ha'
  have hN := (Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha
  have e1 := DimensionMeasure.scalarDefect_mul ω hb ℓ a a' ha hScalarAux S
  have e2 := DimensionMeasure.scalarDefect_mul ω hb ℓ a a' ha hScalarAux S'
  rw [ha', DimensionMeasure.scalarDefect_intCast ω ℓ _ hN] at e1 e2
  have hm := ENNReal.toReal_mono (DimensionMeasure.scalarDefect_ne_top ω hb ℓ a' hScalarAux S')
    (DimensionMeasure.scalarDefect_mono ω hb ℓ a' hScalarAux h)
  have hl := FiniteRankModel.dim_strictMono.monotone h
  have hWitness : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have h0 := DimensionMeasure.dim_nonneg3 S
  have hMeasureEqRight := DimensionMeasure.dim_nonneg3 S'
  have r1 := congrArg ENNReal.toReal e1
  have r2 := congrArg ENNReal.toReal e2
  rw [ENNReal.toReal_ofReal (mul_nonneg hWitness (mul_nonneg hd h0)),
    ENNReal.toReal_add (DimensionMeasure.scalarDefect_ne_top ω hb ℓ a ha S) (DimensionMeasure.scalarDefect_ne_top ω hb ℓ a' hScalarAux S)] at r1
  rw [ENNReal.toReal_ofReal (mul_nonneg hWitness (mul_nonneg hd hMeasureEqRight)),
    ENNReal.toReal_add (DimensionMeasure.scalarDefect_ne_top ω hb ℓ a ha S') (DimensionMeasure.scalarDefect_ne_top ω hb ℓ a' hScalarAux S')] at r2
  rw [← ENNReal.ofReal_toReal (DimensionMeasure.scalarDefect_ne_top ω hb ℓ a ha S'),
    ← ENNReal.ofReal_toReal (DimensionMeasure.scalarDefect_ne_top ω hb ℓ a ha S),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg (mul_nonneg hWitness hd) (sub_nonneg.mpr hl))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

theorem scalarDefect_toReal_bounds (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : DimensionMeasure.W.M.Sub κ} (h : S ≤ S') :
    (DimensionMeasure.scalarDefect ω ℓ a S).toReal ≤ (DimensionMeasure.scalarDefect ω ℓ a S').toReal ∧
      (DimensionMeasure.scalarDefect ω ℓ a S').toReal ≤ (DimensionMeasure.scalarDefect ω ℓ a S).toReal +
        padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (FiniteRankModel.size2 S' - FiniteRankModel.size2 S) := by
  have hWitness : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have hl := FiniteRankModel.dim_strictMono.monotone h
  refine ⟨ENNReal.toReal_mono (DimensionMeasure.scalarDefect_ne_top ω hb ℓ a ha S') (DimensionMeasure.scalarDefect_mono ω hb ℓ a ha h), ?_⟩
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨DimensionMeasure.scalarDefect_ne_top ω hb ℓ a ha S,
    ENNReal.ofReal_ne_top⟩) (DimensionMeasure.scalarDefect_le_add_dim_diff ω hb ℓ a ha h)
  rwa [ENNReal.toReal_add (DimensionMeasure.scalarDefect_ne_top ω hb ℓ a ha S) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hWitness hd) (sub_nonneg.mpr hl))] at this

theorem scalarDefect_lipschitz_dist (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S S' : DimensionMeasure.W.M.Sub κ) :
    |(DimensionMeasure.scalarDefect ω ℓ a S).toReal - (DimensionMeasure.scalarDefect ω ℓ a S').toReal| ≤
      padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * ValuedLattice.dist2 S S' := by
  obtain ⟨h1, h2⟩ := DimensionMeasure.scalarDefect_toReal_bounds ω hb ℓ a ha (inf_le_left : S ⊓ S' ≤ S)
  obtain ⟨h3, h4⟩ := DimensionMeasure.scalarDefect_toReal_bounds ω hb ℓ a ha (inf_le_right : S ⊓ S' ≤ S')
  have hDimPairIdentity := FiniteRankModel.dim_sup_add_dim_inf S S'
  have hDistEqDimSupSubInf : ValuedLattice.dist2 S S' = FiniteRankModel.size2 (S ⊔ S') - FiniteRankModel.size2 (S ⊓ S') := by
    simp [ValuedLattice.dist2, FiniteRankModel.val_eq_dim]
  have hWitness : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have hDimInfLeLeft := FiniteRankModel.dim_strictMono.monotone (inf_le_left : S ⊓ S' ≤ S)
  have hDimInfLeRight := FiniteRankModel.dim_strictMono.monotone (inf_le_right : S ⊓ S' ≤ S')
  have hProdNonneg := mul_nonneg hWitness hd
  rw [hDistEqDimSupSubInf, abs_sub_le_iff]
  constructor <;> nlinarith [mul_nonneg hProdNonneg (sub_nonneg.mpr hDimInfLeLeft), mul_nonneg hProdNonneg (sub_nonneg.mpr hDimInfLeRight)]

end ScalarExtensionData2

end ZeroEstimates.Field
