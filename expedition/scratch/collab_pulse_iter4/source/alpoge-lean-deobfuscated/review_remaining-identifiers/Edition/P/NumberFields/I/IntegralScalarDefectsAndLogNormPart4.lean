/- Reading edition
Proves additivity and finiteness results for local scalar defects and derives the global
scalar cost formula from the logarithmic norm characterization.
-/

import P.NumberFields.I.IntegralScalarMatrixHeightsPart3
import P.Auxiliary.D.DegreeTheoryExistencePart2

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

variable {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

theorem map_integral_scalar_eq_self {a : 𝓞 𝔽} (ha : a ≠ 0) : ArithmeticModel.mapIntMatrix (integralScalarMatrix ω ι a) (E.st.e ι S) = E.st.e ι S := by
  have ha' : (a : 𝔽) ≠ 0 := by exact_mod_cast ha
  rw [ArithmeticModel.mapIntMatrix, cast_integral_scalar_matrix ω E.b E.b_eq (ι := ι), ← E.st.map, SubmoduleModel.Sub.map_smul_of_isUnit (IsUnit.mk0 _ ha'),
    SubmoduleModel.Sub.map_one2]

private theorem comap_integral_scalar_bot {a : 𝓞 𝔽} (ha : a ≠ 0) :
    SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (integralScalarMatrix ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽))) = ⊥ := by
  obtain ⟨b, hb⟩ : a ∣ ((Algebra.norm ℤ a : ℤ) : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hN : ((Algebra.norm ℤ a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.2 ha
  have hinv : intMatrixCast ℚ (integralScalarMatrix ω ι b) * intMatrixCast ℚ (integralScalarMatrix ω ι a) =
      ((Algebra.norm ℤ a : ℤ) : ℚ) • (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℚ) := by
    have hm : intMatrixCast ℚ (integralScalarMatrix ω ι b * integralScalarMatrix ω ι a) =
        intMatrixCast ℚ (integralScalarMatrix ω ι b) * intMatrixCast ℚ (integralScalarMatrix ω ι a) := Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [← hm, ← integral_scalar_matrix_mul, mul_comm, ← hb, integral_scalar_matrix_int_cast]
    ext i j
    simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  refine le_bot_iff.1 ?_
  calc SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (integralScalarMatrix ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽)))
      ≤ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (integralScalarMatrix ω ι a)) (SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (integralScalarMatrix ω ι b)) ⊥) :=
        SubmoduleModel.Sub.comap_mono2 _ bot_le
    _ = ⊥ := by
        rw [SubmoduleModel.Sub.comap_comap2, hinv, SubmoduleModel.Sub.comap_smul_of_isUnit (IsUnit.mk0 _ hN), SubmoduleModel.Sub.comap_one]

theorem local_defect_integral_scalar_mul (ℓ : Nat.Primes) {a b : 𝓞 𝔽} (ha : a ≠ 0) (hb : b ≠ 0) :
    A.localMapDefect ℓ (integralScalarMatrix ω ι (a * b)) (E.st.e ι S) =
      A.localMapDefect ℓ (integralScalarMatrix ω ι a) (E.st.e ι S) + A.localMapDefect ℓ (integralScalarMatrix ω ι b) (E.st.e ι S) := by
  have h := ArithmeticModel.extendedLocalDefect_mul_add_rel ℓ (integralScalarMatrix ω ι a) (integralScalarMatrix ω ι b) (E.st.e ι S)
  rw [map_integral_scalar_eq_self E S hb, ArithmeticModel.infKer, comap_integral_scalar_bot ha, inf_bot_eq, ArithmeticModel.lift_bot,
    (A.pl ℓ).T.rel_eq_zero_of_le bot_le, add_zero, ← integral_scalar_matrix_mul] at h
  exact h

theorem local_defect_scalar_int_cast (ℓ : Nat.Primes) {q : ℤ} (hq : q ≠ 0) :
    A.localMapDefect ℓ (integralScalarMatrix ω ι (q : 𝓞 𝔽)) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * (finrank ℚ 𝔽 * FiniteRankModel.size2 S)) := by
  have h1 : intMatrixCast ℚ (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ) = 1 := by
    ext i j
    simp [intMatrixCast, Matrix.one_apply]
  rw [integral_scalar_matrix_int_cast, ArithmeticModel.extendedLocalDefect_smul ℓ hq, ArithmeticModel.extendedLocalDefect_of_left_inverse ℓ (Matrix.one_mul 1), zero_add, ArithmeticModel.mapIntMatrix, h1,
    SubmoduleModel.Sub.map_one2, E.st.size2, Fintype.card_fin]

theorem local_defect_integral_scalar_ne_top (hS : A.Generated (E.st.e ι S)) (ℓ : Nat.Primes) (a : 𝓞 𝔽) :
    A.localMapDefect ℓ (integralScalarMatrix ω ι a) (E.st.e ι S) ≠ ⊤ := by
  obtain ⟨d⟩ := degreeTheory_nonempty A
  exact ArithmeticModel.extendedLocalDefect_ne_top ℓ (d.summable _ _ hS)

theorem tau_integral_scalar_eq_log_norm_mul (char : LogNormCharacterization) (hS : A.Generated (E.st.e ι S)) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    A.tau2 (integralScalarMatrix ω ι a) (E.st.e ι S) = finrank ℚ 𝔽 * FiniteRankModel.size2 S * logNorm2 a := by
  obtain ⟨d⟩ := degreeTheory_nonempty A
  have hlg : FiniteRankModel.size2 (E.st.e ι S) = finrank ℚ 𝔽 * FiniteRankModel.size2 S := by rw [E.st.size2, Fintype.card_fin]
  obtain ⟨C₁, hC₁⟩ := log_scalar_matrix_height_le ω (ι := ι)
  set κ := ι × Fin (finrank ℚ 𝔽)
  set C : ℝ := FiniteRankModel.size2 (E.st.e ι S) * C₁ + Fintype.card κ * Real.log (1 + Fintype.card κ)
  rw [← hlg]
  refine char 𝔽 (fun x => A.tau2 (integralScalarMatrix ω ι x) (E.st.e ι S)) (FiniteRankModel.size2 (E.st.e ι S)) C (FiniteRankModel.dim_nonneg _) ?_ ?_ ?_ a ha
  · intro x y hx hy
    simp only [ArithmeticModel.tau2]
    rw [← (ArithmeticModel.summable_log_mul_localDefect (d.summable _ _ hS)).tsum_add (ArithmeticModel.summable_log_mul_localDefect (d.summable _ _ hS))]
    refine tsum_congr fun p => ?_
    rw [ArithmeticModel.localDefect_eq_toReal, ArithmeticModel.localDefect_eq_toReal, ArithmeticModel.localDefect_eq_toReal, local_defect_integral_scalar_mul E S p hx hy,
      ENNReal.toReal_add (local_defect_integral_scalar_ne_top E S hS p x) (local_defect_integral_scalar_ne_top E S hS p y), mul_add]
  · intro x hx
    refine ⟨tsum_nonneg fun p => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg, ?_⟩
    have hCompare := d.commutant_bound_of_pow_sub (integralScalarMatrix ω ι x) (E.st.e ι S) hS (scalar_matrix_mul_vec_injective ω hx)
    rw [map_integral_scalar_eq_self E S hx] at hCompare
    have h1 := hC₁ x hx
    have h2 := rowLogCost_le_sizeLogCost (integralScalarMatrix ω ι x)
    have h3 : FiniteRankModel.size2 (E.st.e ι S) * Real.log (matrixHeight (integralScalarMatrix ω ι x)) ≤ FiniteRankModel.size2 (E.st.e ι S) * (logHouse x + C₁) :=
      mul_le_mul_of_nonneg_left h1 (FiniteRankModel.dim_nonneg _)
    simp only [C]
    nlinarith
  · intro q hq
    have h1 : intMatrixCast ℚ (1 : Matrix κ κ ℤ) = 1 := by
      ext i j
      simp [intMatrixCast, Matrix.one_apply]
    have h0 : A.globalMapDefect (1 : Matrix κ κ ℤ) (E.st.e ι S) = 0 := by
      simp [ArithmeticModel.globalMapDefect, ArithmeticModel.extendedLocalDefect_of_left_inverse _ (Matrix.one_mul (1 : Matrix κ κ ℤ))]
    have hAbsOneLe : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    show A.tau2 (integralScalarMatrix ω ι (q : 𝓞 𝔽)) (E.st.e ι S) = _
    rw [ArithmeticModel.tau_eq_toReal_extendedTau (d.summable _ _ hS), integral_scalar_matrix_int_cast, ArithmeticModel.extendedTau_smul hq, h0, zero_add, ArithmeticModel.mapIntMatrix, h1,
      SubmoduleModel.Sub.map_one2, ENNReal.toReal_ofReal (mul_nonneg (FiniteRankModel.dim_nonneg _) (Real.log_nonneg hAbsOneLe)), integerLogHeight,
      max_eq_right hAbsOneLe]

end ArithmeticCore.NumberFields
