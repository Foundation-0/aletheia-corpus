/- Reading edition
Deduces that level-saturated slices are closed from optimal subvariety inputs by
monotonicity of Frobenius data combined with the Zariski-closure covering theorem.
-/

import P.MixedShimura.R.ResidualJacobianChartAnalysis
import P.Shimura.L.LocalFinitenessOfArithmeticTranslates
import P.Shimura.Z.ZariskiClosureAndTranscendenceDegree

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.LevelSaturatedSlices
open Siegel2 MixedShimura2.C Filter Topology MvPolynomial Matrix
open Siegel2.F (coordForm embed2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MixedShimura3.LevelStructure4 (exists_countable_subfield_rank_le subvariety_and_dimension_of_analytic_image weightLevelSet domainActionMatrix closure_mem_of_proportional)
theorem level_saturated_slices_proof (a : MixedShimura3.OptimalSubvarietyInputs) : MixedShimura3.LevelSaturatedSlicesClosed := fun g => EventuallyOnPositiveMultiples.mono (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (a.b.frobBase g) (cast_val_of_dvd a.l a.b g)) fun M _ ⟨⟨c, 𝒯, hg⟩, intCast_mulVec_eq⟩ r 𝔩 T n => by
  have b := a.b.hMLeB2 g r M c 𝒯 hg
  obtain ⟨⟨hModelCond, hModel⟩, -⟩ := a.b.hDefMatrix g r M c 𝒯 hg
  obtain ⟨s, intCast_mulVec_eq⟩ := intCast_mulVec_eq r 𝔩 T n
  have hW : lieLocus 𝔩 T ⊆ siegelBlockMatrices g r := fun _ h => h.1
  have : Countable (SubFamily (g + r)) := have : Countable (MatrixFamily (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Subtype.countable
  obtain ⟨K, hK, r1⟩ := exists_countable_subfield_rank_le a.G a.k hModel hW (m := hFinMod 𝔩 T) (fun δ : {δ : SubFamily (g + r) // TorsionMatrixCompatibility 𝔩 (act2 δ.1 s) ∧ hFinMod 𝔩 (act2 δ.1 s) = hFinMod 𝔩 T} =>
    lieLocus 𝔩 (act2 δ.1.1 s)) (fun δ => let ⟨D, Φ, _, h⟩ := a.l.dataExists g r 𝔩 _ δ.2.1; ⟨_, δ.2.2.le, D, Φ, h.op.2.2.2.2.ge, analyticOnNhd_of_differentiableOn a.b h⟩)
      fun z h => let ⟨δ, d, γ, u, e⟩ := intCast_mulVec_eq z h.1 h.2; ⟨⟨δ, d⟩, _, e, projectively_equivalent_symm (((b.mem γ).1 u).2 z h.1)⟩
  obtain ⟨D, Φ, _, h⟩ := a.l.dataExists g r 𝔩 T n
  obtain ⟨v, f, -⟩ := subvariety_and_dimension_of_analytic_image a.G a.k hModel hW h.op.1 h.op.2.1 h.op.2.2.1 h.op.2.2.2.2 (analyticOnNhd_of_differentiableOn a.b h) (theta_tangent_eq_zero_of_proportional a.b b h) (fun x m c h0 cl => by
    obtain ⟨K, K1, K2, ev⟩ := hCompact2 a.G a.l b n (fun s k => MixedShimura3.LocalUniformization.finite_translates_meeting a s k n) m h0
    obtain ⟨q, hq, q0, e⟩ := weightLevelSet K2 (fun x u => co_ne_zero b (K1 u).1) (fun c => (continuousOn_coordinate a.b.hB1 M c).mono fun x u => (K1 u).1) ev cl
    obtain ⟨γ, u, y, hy, rfl⟩ := (K1 hq).2
    have p := ((b.mem γ).1 u).2 y hy.1
    exact ⟨y, hy, MixedShimura3.LevelStructure4.proportional_of_chart_eq (MixedShimura3.LevelStructure4.ne_zero_of_proportional_right p q0) h0 ((funext fun i => (C.ratio_eq_of_proportional p c i).symm).trans e)⟩) K hK r1
  refine (congrArg (F.Closed2 (siegelBlockMatrices g r) (coordForm (co M))) (Set.Subset.antisymm (fun x m => ?_) ?_)).mp v.1
  · obtain ⟨y, hy, p⟩ := f x m
    obtain ⟨γ, u, e⟩ := b.sep y hy.1 x m.1 p
    exact ⟨γ, u, y, hy, e⟩
  rintro _ ⟨γ, u, y, hy, rfl⟩
  exact closure_mem_of_proportional ⟨hy.1, fun _ _ e => e y hy⟩ (arithmeticAction_mem_of_terms a.G a.l (fixes_low_of_mem_level_group a.l u) hy.1) (((b.mem γ).1 u).2 y hy.1)
end MixedShimura2.LevelSaturatedSlices
