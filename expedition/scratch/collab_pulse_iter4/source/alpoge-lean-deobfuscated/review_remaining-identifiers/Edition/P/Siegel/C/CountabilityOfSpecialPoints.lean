/- Reading edition
Covers the special points by countably many centralizer loci indexed by rational
symplectic matrices, each lying in a compatible locus, to show special points are
countable and have vanishing degeneracy.
-/

import Mathlib
import P.Siegel.S.SiegelDomainLieStructureInputs
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.R.RealSpanUniformizationLemmas
import P.Siegel.S.SubalgebraGradientModelAssembly
import P.Siegel.L.LocalStructureOfWeaklySpecialLoci
import P.Siegel.R.RealSpanAndSliceStructureOfLieDomains
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def centralizerFixedLocus (t : MatrixFamily g ℚ) : Set (CoordinateFamily g) :=
  {τ | τ ∈ siegelProof g ∧ ∀ A : MatrixFamily g ℚ, IsInfinitesimallySymplectic A → A * t = t * A → hcLe2 τ * toR A = toR A * hcLe2 τ}

private lemma exists_lie_of_infinitesimally_symplectic (t : MatrixFamily g ℚ) (ht : IsInfinitesimallySymplectic t) : ∃ 𝔠 : Lie g, ∀ τ ∈ centralizerFixedLocus t,
    TorsionMatrixCompatibility 𝔠 τ ∧ hcLe2 τ ∈ project2 𝔠 ∧ project2 𝔠 ⊓ anticommutingSubmodule τ = ⊥ := by
  obtain ⟨hinf, ⟨𝔰, hLieCriterion, hSubalgSpec⟩, -, hz, -⟩ := local_uniformization g
  obtain ⟨tAlg, hTAlgMem, hTCentral⟩ := hz {t}
  obtain ⟨centAlg, -, hCentralizer⟩ := hz {B | IsInfinitesimallySymplectic B ∧ B * t = t * B}
  refine ⟨sInf {tAlg, centAlg, 𝔰}, fun τ hτ => ?_⟩
  have hmem : ∀ A, A ∈ sInf ({tAlg, centAlg, 𝔰} : Set (Lie g)) → IsInfinitesimallySymplectic A ∧ A * t = t * A := by
    intro A hA
    rw [← SetLike.mem_coe, LieSubalgebra.coe_sInf] at hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.iInter_iInter_eq_or_left,
      Set.iInter_iInter_eq_left, Set.mem_inter_iff, SetLike.mem_coe] at hA
    exact ⟨(hLieCriterion A).1 hA.2.2, (hTAlgMem A).1 hA.1 t rfl⟩
  have hcomm : ∀ Y ∈ project2 (sInf ({tAlg, centAlg, 𝔰} : Set (Lie g))), hcLe2 τ * Y = Y * hcLe2 τ := by
    intro Y hY
    have hle : project2 (sInf ({tAlg, centAlg, 𝔰} : Set (Lie g))) ≤
        LinearMap.ker (LinearMap.mulLeft ℝ (hcLe2 τ) - LinearMap.mulRight ℝ (hcLe2 τ)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨A, hA, rfl⟩
      obtain ⟨hAs, hAKer⟩ := hmem A hA
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_eq_zero]
      exact hτ.2 A hAs hAKer
    have := hle hY
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, sub_eq_zero] using this
  have hTauProp := ((complex_structure_properties g).1 τ hτ.1)
  refine ⟨⟨hτ.1, fun A hA => (hmem A hA).1, fun A hA => ?_⟩, ?_, ?_⟩
  · have h := hcomm (toR A) (Submodule.subset_span ⟨A, hA, rfl⟩)
    rw [h, sub_self]
    exact Submodule.zero_mem _
  · rw [hinf, Submodule.mem_iInf]
    intro 𝔥
    rw [Submodule.mem_iInf]
    intro hCases
    rcases hCases with h | h | h
    · rw [h, hTCentral]
      intro B hB
      rw [Set.mem_singleton_iff.mp hB]
      exact hτ.2 t ht rfl
    · rw [h, hCentralizer]
      exact fun B hB => hτ.2 B hB.1 hB.2
    · rw [Set.mem_singleton_iff.mp h, hSubalgSpec]
      exact hTauProp.2.1
  · refine eq_bot_iff.mpr fun Y hY => ?_
    obtain ⟨hYLeft, hYRight⟩ := Submodule.mem_inf.mp hY
    have hsum : hcLe2 τ * Y + Y * hcLe2 τ = 0 := by
      simpa only [anticommutingSubmodule, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply] using hYRight
    rw [← hcomm Y hYLeft, ← two_smul ℝ] at hsum
    have h0 : hcLe2 τ * Y = 0 := (smul_eq_zero.mp hsum).resolve_left two_ne_zero
    have : Y = 0 := calc
      Y = -(hcLe2 τ * hcLe2 τ) * Y := by rw [hTauProp.1, neg_neg, Matrix.one_mul]
      _ = -(hcLe2 τ * (hcLe2 τ * Y)) := by rw [neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, neg_zero]
    rw [this]
    exact Submodule.zero_mem _

theorem special_points_countable_and_degenerate : SpecialPointsCountableRigid := by
  intro g
  refine ⟨?_, ?_⟩
  · have hsub : {τ : CoordinateFamily g | IsSpecialPoint τ} ⊆ ⋃ t : MatrixFamily g ℚ, {τ | IsInfinitesimallySymplectic t ∧ τ ∈ centralizerFixedLocus t} := by
      rintro τ ⟨hs, t, ht, hτ⟩
      exact Set.mem_iUnion.mpr ⟨t, ht, hs, hτ⟩
    have : Countable (MatrixFamily g ℚ) :=
      inferInstanceAs (Countable (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℚ))
    refine Set.Countable.mono hsub (Set.countable_iUnion fun t => Set.Subsingleton.countable ?_)
    rintro τ ⟨ht, hτ⟩ τ' ⟨-, hτ'⟩
    obtain ⟨𝔠, hCenter3⟩ := exists_lie_of_infinitesimally_symplectic t ht
    obtain ⟨hTauMem, hcx, hbot⟩ := hCenter3 τ hτ
    obtain ⟨hCompatibility, hTauAux, -⟩ := (block_lie_products_holds g τ).2.2.2 hτ.1
    obtain ⟨-, -, -, h4, -⟩ := locus_structure_properties g 𝔠 τ hTauMem
    have hSubsetBot : lieLocus 𝔠 τ ⊆ lieLocus ⊥ τ := (h4 ⊥ hCompatibility).1.mpr (by rw [hbot]; exact bot_le)
    have hmem : τ' ∈ lieLocus 𝔠 τ := ⟨hτ'.1, Submodule.sub_mem _ (hCenter3 τ' hτ').2.1 hcx⟩
    have := hSubsetBot hmem
    rw [hTauAux, Set.mem_singleton_iff] at this
    exact this.symm
  · rintro τ ⟨hs, t, ht, hτ⟩
    obtain ⟨𝔠, hCenter3⟩ := exists_lie_of_infinitesimally_symplectic t ht
    obtain ⟨-, hcx, hbot⟩ := hCenter3 τ ⟨hs, hτ⟩
    have hmt : partner τ ≤ 𝔠 := ((local_uniformization g).2.2.2.2 τ hs).2 𝔠 hcx
    have hrs : project2 (partner τ) ≤ project2 𝔠 :=
      Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr hmt))
    have heq : project2 (partner τ) ⊓ anticommutingSubmodule τ = ⊥ := eq_bot_iff.mpr (hbot ▸ inf_le_inf_right _ hrs)
    unfold sd hFinMod
    rw [Submodule.finrank_eq_zero.mpr heq, Nat.zero_div]

end Siegel2
