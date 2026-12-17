/- Reading edition
Compute the archimedean square norm in dimension zero. Combine the
cases to obtain good reduction outside finitely many primes and
regular top-form models of abelian varieties, unique up to scalars.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open NumberField Module Neron2 MeasureTheory
open scoped NNReal ENNReal

namespace PointedCurveExistence

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

theorem arch_sq_norm_dim_zero (hs : Function.Surjective (algebraMap K F)) (m : ImportedTopFormModel K F 0) {b : K}
    (hb : (m.coeff : F) = algebraMap K F b) (s : K →+* ℂ) : m.archSqNorm2 s = (‖s b‖₊ : ℝ≥0∞) ^ 2 := by
  have hbij : Function.Bijective (algebraMap K m.ring) := by
    refine ⟨(algebraMap K m.ring).injective, fun r => ?_⟩
    obtain ⟨c, hc⟩ := hs r
    exact ⟨c, Subtype.ext hc⟩
  let e := RingEquiv.ofBijective (algebraMap K m.ring) hbij
  have he : e.symm m.coeff = b := by
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    simp [e, hb]
  let φ₀ : m.ring →+* ℂ := s.comp e.symm.toRingHom
  have hφ₀ : φ₀.comp (algebraMap K m.ring) = s := by
    ext c
    have : e.symm (algebraMap K m.ring c) = c := e.symm_apply_apply c
    simp [φ₀, this]
  have huniq : ∀ φ : m.ring →+* ℂ, φ.comp (algebraMap K m.ring) = s → φ = φ₀ := by
    intro φ hφ
    ext r
    obtain ⟨c, rfl⟩ := hbij.2 r
    rw [← RingHom.comp_apply, hφ, ← RingHom.comp_apply, hφ₀]
  have hSumZero : ∀ z : Fin 0 → ℂ, (∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap K m.ring) = s ∧
      ∀ j, φ (m.coord j) = z j}, (‖φ.1 m.coeff‖₊ : ℝ≥0∞) ^ 2) = (‖s b‖₊ : ℝ≥0∞) ^ 2 := by
    intro z
    rw [tsum_eq_single ⟨φ₀, hφ₀, fun j => j.elim0⟩]
    · simp [φ₀, he]
    · intro φ hφ
      exact absurd (Subtype.ext (huniq φ.1 φ.2.1)) hφ
  unfold ImportedTopFormModel.archSqNorm2
  simp only [hSumZero]
  rw [lintegral_const, volume_pi, Measure.pi_univ]
  simp

theorem exists_regular_model_unique_up_to_scalar (hL : ModelNormCompat) (hs : Function.Surjective (algebraMap K F)) :
    ∃ m : ImportedTopFormModel K F 0, m.Regular2 ∧ ∀ m' : ImportedTopFormModel K F 0,
      m'.Regular2 ↔ ∃ a : K, m'.formIn2 K F = algebraMap K F a • m.formIn2 K F := by
  have hbasis : IsFiniteTranscendenceBasis2 K (Fin.elim0 : Fin 0 → F) := by
    refine ⟨algebraicIndependent_empty_type, ⟨⟨{1}, eq_top_iff.2 fun y _ => ?_⟩⟩⟩
    obtain ⟨c, rfl⟩ := hs y
    have hy : algebraMap K F c ∈ IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → F)) :=
      IntermediateField.algebraMap_mem _ c
    have : algebraMap K F c =
        (⟨_, hy⟩ : IntermediateField.adjoin K (Set.range (Fin.elim0 : Fin 0 → F))) • (1 : F) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  obtain ⟨⟨m, hMSpec, -⟩, -⟩ := (hL K F 0).2 1 Fin.elim0 hbasis one_ne_zero
  have hm1 : (m.coeff : F) = algebraMap K F 1 := by rw [hMSpec, map_one]
  have hCoeffEq : ∀ n : ImportedTopFormModel K F 0,
      n.formIn2 K F = (n.coeff : F) • exteriorPower.ιMulti F 0 (Fin.elim0 : Fin 0 → Ω[F⁄K]) := by
    intro n
    simp only [ImportedTopFormModel.formIn2, Algebra.algebraMap_self, RingHom.id_apply]
    congr 2 <;> funext j <;> exact j.elim0
  have hreg : ∀ n : ImportedTopFormModel K F 0, n.Regular2 := by
    intro n s
    obtain ⟨b, hb⟩ := hs n.coeff
    have hBNeZero : b ≠ 0 := by
      rintro rfl
      exact n.coeff_ne_zero (by simpa using hb.symm)
    rw [arch_sq_norm_dim_zero hs n hb.symm]
    exact ⟨ENNReal.pow_pos (ENNReal.coe_pos.2 (nnnorm_pos.2 ((map_ne_zero s).2 hBNeZero))) 2,
      ENNReal.pow_lt_top ENNReal.coe_lt_top⟩
  refine ⟨m, hreg m, fun m' => ⟨fun _ => ?_, fun _ => hreg m'⟩⟩
  obtain ⟨b, hb⟩ := hs m'.coeff
  refine ⟨b, ?_⟩
  rw [hCoeffEq, hCoeffEq, hm1, ← hb, map_one, one_smul]

end PointedCurveExistence

public theorem families_step_of_theta_height_bound : familiesStep := by
  intro hAL hRefinement hN hS R C fibreInterp K _ A
  refine ⟨(hS K A).2, ?_⟩
  rcases Nat.eq_zero_or_pos A.dim with h0 | hg
  · have hs := ((hS K A).1 h0).2
    rw [h0]
    exact PointedCurveExistence.exists_regular_model_unique_up_to_scalar hAL hs
  · obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, -⟩ := fibreInterp 0 K A
    obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, hX0Aux, hPsiSpec, hBaseProp, _c, hψ, hPsiAux, -⟩ :=
      hN A.dim μ 2 two_pos K A (algebraMap K AlgebraicNumbers3) τ u W T hg hμ even_two hτ hW hu hzar
    exact hRefinement K A.functionField2 F (algebraMap K AlgebraicNumbers3) ψ hψ A.dim φ₀ x₀ hPsiAux

end ArithmeticCore.AbelianHeights2.Dual
