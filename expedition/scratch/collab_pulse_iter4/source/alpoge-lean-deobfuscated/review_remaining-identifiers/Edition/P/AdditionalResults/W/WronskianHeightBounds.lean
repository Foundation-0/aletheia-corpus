/- Reading edition
Shows finitely generated fields over the algebraic closure of ℚ are regular and that
homogeneous derivation coordinates yield frame matrices, then assembles a height statement
from integrality hypotheses.
-/

import P.AdditionalResults.C.CartierReductionChains
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.R.ResidueReductionModPrimes
import P.AdditionalResults.R.ResidueBasisTraceCompatibility
import P.AdditionalResults.F.FrameReductionAssembly

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.WronskianHeightBounds
open IntermediateField GT BoundContext Submodule Set Filter
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis reductionAxioms_holds residue_degree_trace_compat)
open DerivationHeights.ModPReduction.Preliminaries12 (reduce_mul4 reduce_algebraMap2)
open Coordinates4 (Qbar)

theorem boundedStrip_of_finiteType {K : Type} [Field K] [Algebra Qbar K] (h : FinitelyGeneratedExtension Qbar K) : boundedStrip Qbar K :=
  { charZero_of_algebra Qbar K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }

theorem survives {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}
    (h : TranscendenceBasisWithDualDerivations z D) : Frame2 z D := ⟨h.dual, h.tb.1, h.fin, h.sector_and_auxiliary_inputs⟩

theorem wronskian_height_bounds_of_inputs (fix : UniformBounds2.integralFunctionsAlgebraic) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) : UniformBounds2.FrobeniusChainConstruction := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D hOmegaPos ht hD _ _ W hW m hm N ρ E V K D' h' hApproxFormula lt hExponents ch hGroupLaw ld
  have := boundedStrip_of_finiteType hOmegaPos
  have := boundedStrip_of_finiteType h'.fg
  obtain ⟨D₀, h₀⟩ := (hDualDerivations Qbar Ω hOmegaPos τ t ht).1.exists
  have := Module.Finite.iff_fg.2 hApproxFormula
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  unfold CartierCompatible consistentBlockSum at ld
  unfold FrobeniusFiltrationStable consistentBlockSum at hGroupLaw
  unfold consistentBlockSum
  filter_upwards [hGroupLaw, ld, (reductionAxioms_holds W hW Qbar Ω).1, (reductionAxioms_holds W hW Qbar R).1, DerivationHeights.ModPReduction.GradedModuleValuations.eventually_prime2, (residue_degree_trace_compat W hW Ω R).2 τ t D₀ (survives h₀),
    (residue_degree_trace_compat W hW R R).2 _ _ D' (survives h'), (eventually_gt_atTop (m * (N + ρ) + 1)).filter_mono (inf_le_left : primesAtTop ≤ atTop),
    (reductionAxioms_holds W hW Ω R).2.2.1 _ (finite_range g)] with p c1 c2 one_mem_pow2 hIntegral80 pp hExtension27 hFactor37 hundred_le_lam htPos2 _ C j J hC hp hIndexJ
  replace c1 := c1 C j J hC hp hIndexJ
  replace c2 := c2 C j J hC hp hIndexJ
  obtain ⟨⟨_⟩, _, _⟩ := one_mem_pow2
  obtain ⟨⟨_⟩, -⟩ := hIntegral80
  obtain ⟨E₀, f₀, -⟩ := hExtension27
  obtain ⟨Δ, f, hΔ⟩ := hFactor37
  have : IsScalarTower (upperThreshold (W Qbar p)) (upperThreshold (W Ω p)) (upperThreshold (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := DerivationHeights.ModPReduction.GradedModuleValuations.reduce_surjective2 _ c
    rw [← reduce_algebraMap2, ← reduce_algebraMap2, ← reduce_algebraMap2, ← IsScalarTower.algebraMap_apply]
  have hReduce : residueImage2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y =
      Sum.elim (algebraMap (upperThreshold (W Ω p)) (upperThreshold (W R p)) ∘ residueImage2 (W Ω p) ∘ t) (residueImage2 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact reduce_algebraMap2 _
    · rfl
  rw [hReduce] at f hC
  have hSpanEq : residueImageSpan (W Ω p) (W R p) V = span _ (range (residueImage2 (W R p) ∘ g)) :=
    (congrArg (residueImageSpan (W Ω p) (W R p)) hg.symm).trans (htPos2.1.trans (congrArg (span _) (range_comp _ _).symm))
  have hj : N + ρ < j := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have h1 : j ≤ (m - 1) * j := Nat.le_mul_of_pos_left j (by omega)
  have hMulMem : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → residueImage2 _ a * residueImage2 _ b ∈ residueImageSpan (W Ω p) (W R p) U :=
    fun p q h => subset_span ⟨_, h, reduce_mul4 p q⟩
  refine fix p (upperThreshold (W Qbar p)) (upperThreshold (W Ω p)) (upperThreshold (W R p)) τ κ _ _ E₀ Δ C pp f₀ f hC (residueImageSpan _ _ E) (residueImageSpan _ _ V) (fun i => residueImageSpan _ _ (K i)) ρ J
    ?_ ?_ (by omega) (span_mono (image_mono hExponents)) (fun i hi v hvMem η hη => ?_) c1 c2
  · rw [hSpanEq]
    exact fg_span (finite_range _)
  · rw [hSpanEq]
    exact ((finrank_range_le_card (residueImage2 (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt
  · obtain ⟨v, v1, v2, rfl⟩ := ((reductionAxioms_holds W hW Ω R).2.1 p _ _).1 hvMem
    obtain ⟨η, e1, e2, rfl⟩ := ((reductionAxioms_holds W hW Ω R).2.1 p _ _).1 hη
    obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
    refine ⟨hMulMem v2 e2 a1, fun a => ?_⟩
    beta_reduce
    rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
    exact ⟨hMulMem (hΔ _ v v2).1 e2 (a2 a).1, hMulMem v2 (hΔ _ η e2).1 (a2 a).2⟩

end UniformBounds2.WronskianHeightBounds
