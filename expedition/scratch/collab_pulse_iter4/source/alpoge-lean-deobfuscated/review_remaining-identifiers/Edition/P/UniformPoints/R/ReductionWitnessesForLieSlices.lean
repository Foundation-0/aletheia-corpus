/- Reading edition
Defines witnesses involving compatible reductions, Frobenius lifts and a submodule
containing scaled coordinates, then assembles hypotheses for Lie slices and action
compatibility.
-/

import P.UniformPoints.L.LieDomainReductionStatements
import P.UniformPoints.F.FrobeniusApproximateClosure
import P.UniformPoints.H.HeightComparisonAndGrowthTransfer
import P.AdditionalResults.R.ReductionFiltrationAndTensorSpans

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ReductionAndGaloisComparison.V
open BoundContext Submodule Set Filter UniformBounds2 UniformBounds2.FiberPowerReductionProof
open Fintype (card)
open UniformPoints2.V (subst_computed_inputs ResidueIndependenceConditions)
open DerivationHeights.Frame2 (IsCartierOperator2 primesAtTop residueImage2 Corresponds residueImageSpan exists_cartier_operator)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis reductionAxioms_holds residue_degree_trace_compat)
open DerivationHeights.ModPReduction.Preliminaries12 (mem_reduceSpan_iff)
open DerivationHeights.ModPReduction.GradedModuleValuations (eventually_prime2)
open Coordinates4 (Qbar)
def HasReductionWitness {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra Qbar Ω] [Algebra Ω R] [Algebra Qbar R] [Fintype τ] [Fintype κ] [DecidableEq τ] [DecidableEq κ]
    (W : ValuationFamily Qbar) (t : τ → Ω) (y : κ → R) (z : Option κ → R) (s a N n : ℕ) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) (F₀ : ℕ → Set R) (p : ℕ) (G : Set R) : Prop :=
  ∃ (_ : Corresponds (W Ω p) (W R p)) (C : _) (j : ℕ) (i : Fin (n + 1)) (F : Submodule (DerivationHeights.Frame2.upperThreshold (W Ω p)) (DerivationHeights.Frame2.upperThreshold (W R p))), IsCartierOperator2 p (residueImage2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C ∧
    p = s * j + (s * (N + i) + 1) ∧ F ≤ residueImageSpan (W Ω p) (W R p) V ∧ UniformBounds2.IsRightInvertible p (residueImage2 _ ∘ y) C (span _ (residueImage2 (W R p) '' F₀ p) ^ (a * j) * residueImageSpan _ _ (K i)) F ∧
      (∃ h ≠ 0, ∀ x ∈ insert 1 (range (residueImage2 (W R p) ∘ z)), h * x ∈ F) ∧ G = UniformBounds2.exists_finite_orbit_representatives2 W V p F
theorem lie_slices_of_reduction_inputs (uniform_points_of_section_bounds : UniformPoints2.V.boundedTermModelOfMultiplier) (main_statement_of_component_inputs : UniformPoints2.V.TermModelDominance) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (polynomial_independence_lift_of_ratios : UniformBounds2.BoundedSeminormKernelGenerators) (pow : UniformBounds2.GenericCompositumExists) (level2 : UniformBounds2.uniformGeneralTypeBound) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (cert : UniformBounds2.CertificateBoundsSubFamily) (init : UniformBounds2.SubFamilyProductsHaveGrowth) (cartier_span_product_statement : UniformBounds2.CartierProductCompatibility)
    (lim : UniformBounds2.ExistsGrowthSubmodule) : UniformPoints2.V.ReductionModPSections := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D hBaseInput tb finFamily interp gt W hW z l relativeMass g hRegularOfDiff hTendstoLine hg
  have := charZero_of_algebra Qbar Ω
  have hTransBase := FinitelyGeneratedExtension.trans hBaseInput finFamily.fg
  have := hFlatRep hBaseInput
  have := hFlatRep hTransBase
  obtain ⟨D₀, f₀, -⟩ := (hDualDerivations Qbar Ω hBaseInput τ t tb).1
  obtain ⟨D₁, f₁, -⟩ := (hDualDerivations Qbar R hTransBase _ _ (isTranscendenceBasis_sum_elim tb finFamily.tb)).1
  obtain ⟨D₃, f₃, -⟩ := (hDualDerivations Qbar R hTransBase _ _ hTendstoLine).1
  have rel := (polynomial_independence_lift_of_ratios Qbar Ω R (τ ⊕ κ) κ _ D₁ D Function.Embedding.inr f₁ finFamily (Sum.forall.2 ⟨fun i _ => ⟨t i, rfl⟩, fun i h => absurd ⟨i, rfl⟩ h⟩)).2
  have hRangeEq : range (subst_computed_inputs t) = range t := (Fintype.equivFin τ).symm.surjective.range_comp t
  have al : Algebra.IsAlgebraic (IntermediateField.adjoin Qbar (range (subst_computed_inputs t))) Ω := hRangeEq ▸ tb.isAlgebraic_field
  obtain ⟨e, h⟩ := uniform_points_of_section_bounds Ω R finFamily.fg κ y D finFamily (Option κ) z l relativeMass g hRegularOfDiff gt hg
  obtain ⟨M, x, θ, N₀, hMSpec, hBound⟩ := h (e + 1)
  have hCoordSupport := mul_add_le_mul_sq_succ (card κ) e l
  generalize (card κ + 2) ^ 2 * (l + 1) = a at hCoordSupport ⊢
  generalize e + l * (e + 1) = e' at hCoordSupport hMSpec
  obtain ⟨s, hs, F₀, ⟨hDominance, hExponent⟩, hF⟩ : ∃ s, s = e' * (card κ + 2) + 1 ∧ ∃ F, ResidueIndependenceConditions W t y D s s F ∧ ∀ p, ∀ g ∈ span Ω {θ ^ (card κ + 2)} * toFamily2 Ω x, g ∈ W R p → g ∈ F p :=
    ⟨_, rfl, main_statement_of_component_inputs Ω R τ κ t y D hBaseInput tb finFamily interp gt W hW M x θ e' N₀ hMSpec⟩
  rw [← hs] at hCoordSupport
  have s1 : 1 < s := hs ▸ Nat.succ_lt_succ (Nat.mul_pos hMSpec.pos (Nat.succ_pos _))
  have s0 := zero_lt_one.trans s1
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.succ_pos _) s0).trans_le hCoordSupport)
  have fU := (derivation_space_properties_proof Ω R finFamily.fg κ y D finFamily s).1
  have hFamilyFwd := (derivation_space_properties_proof Ω R finFamily.fg κ y D finFamily (a + 1)).1
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank Ω (inWidth D (a + 1)) < n := ⟨_, Nat.lt_add_one _⟩
  obtain ⟨l', K, ch, hK⟩ := translate_zero_set_propagation2 finFamily hMSpec (fun a => (D₁ (.inl a)).restrictScalars ℤ) (fun a c => ⟨_, ((f₀.base_proof f₁ c).1 a).symm⟩) (fU.pow a) (Nat.mul_pos s0 a0) n (a + 1)
  have wt : ∀ i, e' * (s * a * l') + (i * (s * a) + (a + 1)) = (s * (e' * l' + i) + 1) * a + 1 := fun i => by ring
  have hKFG : ∀ i : Fin (n + 1), (K i).FG := fun i => (subFamily_fg _ x θ _ _).of_le (hK i i.is_le).2.2
  have cl : ∀ i : Fin (n + 1), approxClosure W t y s (s * (e' * l' + i)) a (inWidth D s) (K i) (inWidth D (a + 1)) := fun i => power_bound_of_integral_basis_change lim hW f₀ f₁ rel s0 fU (hKFG i) le_rfl fun g q => by
    rw [← wt]
    exact mem_in_width_iff_height_conductor_bound.2 ((cert Ω R finFamily.fg κ y D finFamily M x θ e' N₀ hMSpec).2 _ _ (hK i i.is_le).2.1 g ((hK i i.is_le).2.2 q))
  choose rankSeq gens6 hNormProd3 profileSeq hRankEq2 _ hK' using fun i : Fin (n + 1) => init Qbar Ω R τ κ t y D hBaseInput tb finFamily interp gt M x θ e' N₀ hMSpec _ _ (hK i i.is_le).2.1 _ (hK i i.is_le).2.2
  have ev := submodule_comparison_of_integral_basis_change hW f₀ f₁ f₃ fU hFamilyFwd hn (fun i l => (hK i l).1) ch (pow_ne_zero (card κ + 2) hMSpec.ne) s0 hCoordSupport cl
  generalize e' * l' = N at wt cl ev
  have key : ∀ p, ∃ G : Set R, (∀ g ∈ G, g ∈ inWidth D (a + 1) ∧ g ∈ W R p) ∧ ((∃ G, HasReductionWitness W t y z s a N n (inWidth D (a + 1)) K F₀ p G) → HasReductionWitness W t y z s a N n (inWidth D (a + 1)) K F₀ p G) := fun p => by
    by_cases q : ∃ G, HasReductionWitness W t y z s a N n (inWidth D (a + 1)) K F₀ p G
    · obtain ⟨G, q⟩ := q
      refine ⟨G, ?_, fun _ => q⟩
      obtain ⟨_, C, j, i, F, -, -, -, -, -, rfl⟩ := q
      exact fun g a => ⟨a.1, a.2.1⟩
    · exact ⟨∅, fun g a => a.elim, fun a => (q a).elim⟩
  choose G hG tg using key
  have ex : ∀ᶠ p in primesAtTop, p % s = 1 → HasReductionWitness W t y z s a N n (inWidth D (a + 1)) K F₀ p (G p) := by
    unfold ExponentVector at ev
    filter_upwards [ev, (reductionAxioms_holds W hW Ω R).1, (reductionAxioms_holds W hW Qbar R).1, (residue_degree_trace_compat W hW R R).2 _ _ D₁ (survives f₁), eventually_prime2] with p u ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp q
    obtain ⟨E, f, -⟩ := c
    obtain ⟨C, hC⟩ := exists_cartier_operator p (DerivationHeights.Frame2.upperThreshold (W Qbar p)) _ _ _ E pp f
    have e1 : p = s * (p / s) + 1 := q ▸ (Nat.div_add_mod p s).symm
    obtain ⟨i, j, u0, F, u1, hTransBound, hSpan37⟩ := u C _ hC e1 (span _ (residueImage2 (W R p) '' F₀ p)) (span_mono (image_mono fun g m => (hDominance p g m).1)) fun b m => by
      obtain ⟨g, g1, g2, rfl⟩ := mem_reduceSpan_iff.1 m
      exact subset_span ⟨g, hF p g (((mul_comm _ _).trans_le (mul_le_mul' le_rfl hBound)) g1) g2, rfl⟩
    exact tg p ⟨_, _, C, j, i, F, hC, u0, u1, hTransBound, hSpan37, rfl⟩
  refine ⟨s, s1, G, ⟨hG, fun I _ _ L _ _ _ _ ι tensorPow => ?_⟩, ex.mono fun p q pm => ?_⟩
  swap
  · obtain ⟨_, C, j, i, F, -, -, l, -, ⟨u, u0, hu⟩, e⟩ := q pm
    have hSurj : ∀ x ∈ F, ∃ g ∈ G p, residueImage2 (W R p) g = x := fun x hx => by
      obtain ⟨g, g1, g2, rfl⟩ := mem_reduceSpan_iff.1 (l hx)
      exact ⟨g, e.ge ⟨g1, g2, hx⟩, rfl⟩
    obtain ⟨g, g1, g2⟩ := hSurj _ (hu 1 (.inl rfl))
    rw [mul_one] at g2
    subst g2
    exact ⟨g, g1, u0, fun i => hSurj _ (hu _ (.inr ⟨i, rfl⟩))⟩
  obtain ⟨fL, -, -, hfLSpec, -⟩ := pow.2 Ω R finFamily.fg interp L I ι tensorPow
  replace fL := FinitelyGeneratedExtension.trans hBaseInput fL
  have := hFlatRep fL
  obtain ⟨⟨D₂, f₂, un⟩, -⟩ := hDualDerivations Qbar L fL _ (Z t y ι) (isTranscendenceBasis_sum_elim tb (hfLSpec κ y finFamily.tb))
  obtain ⟨M₀, hM0Spec, hM, hM0Bound⟩ := hExponent I L ι tensorPow
  have : ∀ i : Fin (n + 1), ∃ (U : Submodule Qbar L) (c : ℕ), U.FG ∧ span Ω (U : Set L) = pm ι (K i) ∧ ∀ g ∈ U, Good Qbar t y ι ((s * (N + i) + 1) * a + 1) c (subst_computed_inputs t) g := fun i => by
    obtain ⟨c, q⟩ := hK' i I
    obtain ⟨U, c', u1, hTransBound, hSpan37⟩ := UniformPoints2.ValuationDerivation.V.exists_fg_growth_submodule level2 (subst_computed_inputs t) al (q L ι tensorPow)
    rw [wt] at hSpan37
    exact ⟨U, c', u1, by rw [hTransBound, span_range_prod_eq_prod_map, hRankEq2], hSpan37⟩
  choose 𝒦 c k1_2 hShiftedCoeffMem hCoeffMem40 using this
  choose M' a1 a2 a3 using fun i => one2 cartier_span_product_statement lim hW f₀ f₁ f₂ un fU (hKFG i) hFamilyFwd hM0Spec (k1_2 i) s0 hRangeEq.ge (cl i) (hShiftedCoeffMem i) (hCoeffMem40 i) hM
  refine ⟨⨆ i, M' i, fg_iSup _ a1, fun g hg => ?_, ?_⟩
  · have : ⨆ i, M' i ≤ growthSpace Qbar (a + 1) t y ι ((card τ + 1) * (a + 1)) (subst_computed_inputs t) ⊓ (pm ι (inWidth D (a + 1))).restrictScalars Qbar :=
      iSup_le fun i g x => ⟨mem_growthSpace_iff.2 (a2 i g x).1, (a2 i g x).2⟩
    exact ⟨mem_growthSpace_iff.1 (this hg).1, (this hg).2⟩
  · unfold ExponentVector at a3
    filter_upwards [eventually_all.2 a3, ex, hM0Bound] with p u q hM0Bound pm _ T hT
    obtain ⟨_, C, j, i, F, c1, c2, hSlotSpec, slotLabels, -, e⟩ := q pm
    rw [e] at hT
    exact (u i C j c1 c2 (F₀ p) (fun g m => (hDominance p g m).2) F hSlotSpec slotLabels (hM0Bound pm) T hT).trans (span_mono fun a u => ⟨u.1, u.2.imp fun _ v => ⟨mem_iSup_of_mem _ v.1, v.2⟩⟩)
end UniformPoints2.ReductionAndGaloisComparison.V
