/- Reading edition
Transfers the Zariski-closure covering result to mixed coordinate models with extended
labels and deduces that level-saturated slices are closed from optimal subvariety inputs.
-/

import P.Shimura.M.MixedDomainCoordinateModelObligations
import P.MixedShimura.L.LevelSaturatedSlicesClosure

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura2.LevelSaturatedSlices
open Siegel2 MixedShimura2.C Filter Topology MvPolynomial Matrix
open Siegel2.F (coordForm embed2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (f : factorization3) {𝒯 : Finset (Finset (LayeredIndex g M))} (b : ThetaFamilyStructure g r M 𝒯) {𝔩 : Lie (g + r)} {T : CoordinateFamily (g + r)}
include l f in
theorem _root_.MixedCoordinateModels.cast_val_of_dvd {level8 : ℕ} (lb : MixedCoordinateModels.OptimalSubvarietyHypotheses2 level8) (g : ℕ) : ZilberPink3.holdsAtLevel level8 g fun M => ∀ r (𝔩 : Lie (g + r)) T, TorsionMatrixCompatibility 𝔩 T → ∃ s, ∀ z ∈ siegelBlockMatrices g r,
    (∀ f ∈ coordForm (co M), (∀ y ∈ lieLocus 𝔩 T, f y = 0) → f z = 0) → ∃ δ : SubFamily (g + r), (TorsionMatrixCompatibility 𝔩 (act2 δ.1 s) ∧ hFinMod 𝔩 (act2 δ.1 s) = hFinMod 𝔩 T) ∧
      ∃ γ ∈ degree_closure_realization g r M, act2 γ.1 z ∈ lieLocus 𝔩 (act2 δ.1 s) := ZilberPink3.holdsAtLevel.mono (lb.pair g) fun M _ pr r 𝔩 T n => by
  obtain ⟨𝔭, p, q⟩ := (l.hMatrixInput g r).2.1
  have m := (q T n.1).1.admissible_inf_normalizer l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  have ub : modular_uniform_below_budget g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 u]
    simp)
  obtain ⟨𝔮, 𝔲, -, sl, -⟩ := l.minimalSubvarieties g r _ 𝔩 ⊥ T m le inf_le_right ub
  obtain ⟨s, s1, s2, -⟩ := sl.ex T m
  obtain ⟨𝒬, hFamilySpec, hFamilyProperty⟩ := (pr r _ 𝔩 𝔮 𝔲 T s sl m s1 s2).2
  refine ⟨s, fun z hz h => ?_⟩
  obtain ⟨γ, u, δ, -, c1, c2, hDeltaSpec⟩ := (hFamilyProperty z hz s s2.1).1 fun P hP => (hFamilySpec P hP).2.elim fun k hk =>
    h _ (eval2 (co M) (co M s) hk) fun y hy => (hFamilyProperty y hy.1 s s2.1).2 ⟨1, one_mem _, 1, one_mem _, by
      rw [arithmeticAction_one_apply, arithmeticAction_one_apply]
      exact ⟨m.mem_lie_domain_iff_admissible.1 (locus_mono le T hy), s2, ((l.hPartitionInput g r 𝔩 T n).2.1 y hy).2.1.ge s1⟩⟩ P hP
  have t := (l.hPartitionInput g r 𝔩 _ ((((l.hMatrixInput g r).2.2 _ c1.1).2.2.2.1 𝔩 n.2.1).2 ((c1.partner_le l).trans inf_le_right))).2.1 _ hDeltaSpec
  have e := (l.indepBound g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub c1 hDeltaSpec c2).2.1
  rw [s2.mixed_dim_eq_kernel_add_projected l c2, m.mixed_dim_eq_kernel_add_projected l c1, ← (l.indepBound g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub m s1 s2).2.1] at e
  exact ⟨δ, ⟨t.1, t.2.2.trans (add_left_cancel e)⟩, γ, u, t.2.1.ge (mem_own_lie_domain 𝔩 c1.1)⟩
end MixedShimura2.LevelSaturatedSlices
end
noncomputable section
namespace MixedShimura2.LevelSaturatedSlices
open Siegel2 MixedShimura2.C Filter Topology MvPolynomial Matrix
open Siegel2.F (coordForm embed2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MixedShimura3.LevelStructure4 (exists_countable_subfield_rank_le subvariety_and_dimension_of_analytic_image weightLevelSet domainActionMatrix closure_mem_of_proportional)
theorem _root_.MixedCoordinateModels.level_saturated_slices_proof {level8 : ℕ} (lb : MixedCoordinateModels.OptimalSubvarietyHypotheses2 level8) (a : MixedShimura3.OptimalSubvarietyInputs) : MixedCoordinateModels.LevelSaturatedSlicesClosed level8 := fun g => ZilberPink3.holdsAtLevel.mono (ZilberPink3.holdsAtLevel.conj2 (lb.good g) (MixedCoordinateModels.cast_val_of_dvd a.l a.b lb g)) fun M _ ⟨⟨c, 𝒯, hg⟩, intCast_mulVec_eq⟩ r 𝔩 T n => by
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
end
