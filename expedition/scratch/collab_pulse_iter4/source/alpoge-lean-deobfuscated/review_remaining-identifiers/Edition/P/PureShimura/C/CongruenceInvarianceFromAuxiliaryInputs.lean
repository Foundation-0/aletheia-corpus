/- Reading edition
Combines base existence, algebraicity, filtration, height, finiteness and diagonalization
inputs to prove that subspaces invariant under principal congruence subgroups are stable
under the adjoint action.
-/

import P.PureShimura.C.ChevalleyGroupStructureStatements
import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.PureShimura.R.RationalSubspaceRealSpans
import P.PureShimura.S.StructureConstantAdjointAlgebra
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
open Matrix PureShimura2.L
theorem congruence_invariant_ideal_of_inputs (base : ThetaBaseExistence) (alg : ThetaAlgebraicityFromTorsion) (hInput30 : PrimeFiltrationFamily) (lv : F.CanonicalHeights2) (localFiniteness : F.LocalFinitenessAndTranslateLifting) (minimalLie : F.MinimalLieDomainProperties) (exists_iterated_contraction : LinearGroup.BoundedSymplecticDiagonalization) : invariantSubspaceClosed := by
  intro D M K _ _ M0 hKSpec W hW b a ha
  have hThreeMulMPos : 0 < 3 * M := by omega
  have hThreeDvdThreeMulM := dvd_mul_right 3 M
  obtain ⟨r, θ, 𝒯, hb⟩ := base D (3 * M) hThreeMulMPos hThreeDvdThreeMulM
  obtain ⟨⟨U₀, c1, c2, hUSpec⟩, -⟩ := exists_iterated_contraction D
  obtain rfl : U₀ = ⊤ := by
    rw [show D.lieCenter U₀ = ⊥ from (Submodule.eq_bot_iff _).2 fun a h => hKSpec a ((c2 a).1 h)] at c1
    exact eq_top_of_isCompl_bot c1
  have t0 := (hUSpec _ (mem_connectedComponentIn D.mem)).1
  have A := fun U y h => (alg D _ _ θ 𝒯 hThreeMulMPos hThreeDvdThreeMulM hb U y h).1
  have X := A ⊤ _ t0.1
  obtain ⟨B, h, U, -, hUSubset, ⟨y, hyMem, y2⟩, hLiftExists, -, hFirstBound, hSecondBound⟩ := hInput30 D _ _ θ 𝒯 hThreeMulMPos hThreeDvdThreeMulM hb _ X
  obtain ⟨_, -, z, hzMem, -⟩ := hLiftExists y hyMem y2
  obtain ⟨t1, t2⟩ := hFirstBound z hzMem
  have sub := (X.2.2 _ _ ⟨{h}, Set.singleton_subset_iff.2 hUSubset, rfl⟩ (A U z t1.1).1 fun x hx => by
    by_cases e : h x = 0
    · obtain ⟨T, -, f⟩ := X.1
      exact Or.inl ⟨(f.le hx).1, by rintro _ rfl; exact e⟩
    · obtain ⟨γ, g, x', p, q⟩ := hLiftExists x hx e
      exact Or.inr ⟨γ, g, x', t2 p, q⟩).resolve_left fun s => y2 ((s hyMem).2 h rfl)
  obtain ⟨γ, g1, g2⟩ := (localFiniteness D U z t1.1).2 (3 * M) ⊤ _ t0.1 fun x hx => sub ⟨1, one_mem _, x, hx, by
    rw [show act2 1 x = hgZero2 ℝ 1 *ᵥ x from rfl, cast_integral_matrix_one, one_mulVec]⟩
  have top := ((minimalLie D ⊤ _).2 t0).2.2 U z t1.1 fun x hx => by
    obtain ⟨x', p, q⟩ := g2 (show act2 γ x ∈ D.subspaceSlice ⊤ D.y₀ from ⟨(((lv D _).1 γ).1 g1).1.2.le ⟨x, hx.1, rfl⟩, mem_realSpan_top⟩)
    have q : hgZero2 ℝ γ⁻¹ *ᵥ hgZero2 ℝ γ *ᵥ x' = hgZero2 ℝ γ⁻¹ *ᵥ hgZero2 ℝ γ *ᵥ x := congrArg (hgZero2 ℝ γ⁻¹ *ᵥ ·) q
    rw [mulVec_mulVec, mulVec_mulVec, (cast_integral_matrix_inv_products γ).2, one_mulVec, one_mulVec] at q
    rwa [← q]
  rw [ad, sum_mulVec]
  refine sum_mem fun i _ => ?_
  obtain ⟨m, c, β, p, e⟩ := hSecondBound (Pi.single i 1) (top trivial)
  have : (D.L.c i).map (Int.cast : ℤ → K) = ∑ j, (c j : K) • ((β j).1.map (Int.cast : ℤ → K) - 1) := by
    ext s t
    rw [show ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) by simp [ad, Pi.single_apply]] at e
    have := congrArg (fun A : SquareMatrix D.n ℚ => (A s t : K)) e
    by_cases f : s = t <;> simpa [Matrix.sum_apply, f] using this
  rw [smul_mulVec, this, sum_mulVec]
  refine W.smul_mem _ (sum_mem fun j _ => ?_)
  rw [smul_mulVec, sub_mulVec, one_mulVec]
  obtain ⟨hLevelCondition, hLevelDvd⟩ := ((lv D _).1 _).1 (p j).1
  exact W.smul_mem _ (sub_mem (hW _ (((lv D M).1 _).2 ⟨hLevelCondition, fun s t => (Int.natCast_dvd_natCast.2 (dvd_mul_left M 3)).trans (hLevelDvd s t)⟩) a ha) ha)

end PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
