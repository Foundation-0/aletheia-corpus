/- Reading edition
Combines ten imported framework components, among them certificate, initial and final
stages, translate zero-set propagation and principal congruence inputs, into a single
downstream main statement.
-/

import P.UniformPoints.L.LieDomainReductionStatements
import P.AdditionalResults.R.ReductionFiltrationAndTensorSpans
import P.UniformPoints.H.HeightComparisonAndGrowthTransfer
set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ValuationDerivation.V
open IntermediateField GT BoundContext Submodule Set Filter UniformBounds2
open UniformPoints2.V (subst_computed_inputs ResidueIndependenceConditions)
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop residueImage2 Corresponds residueImageSpan)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open Coordinates4 (Qbar)
theorem main_statement_of_component_inputs (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (level2 : UniformBounds2.uniformGeneralTypeBound) (cert : UniformBounds2.CertificateBoundsSubFamily) (init : UniformBounds2.SubFamilyProductsHaveGrowth) (fin : UniformBounds2.TaggedSpanBound) (translate_zero_set_propagation2 : UniformBounds2.DimensionGrowthBound) (hCertificate6 : UniformBounds2.CertificateSameWeightHeight) (connected_family_arithmetic_of_inputs : UniformBounds2.ConstancyOfGeneralTypeSubfields) (hFrobChain : UniformBounds2.FrobeniusChainConstruction) (hSpanProp3 : UniformBounds2.ReductionSpanPropagation) : UniformPoints2.V.TermModelDominance := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D hBaseInput tb finFamily interp gt W hW M x θ e N hPeriodModel m
  have := charZero_of_algebra Qbar Ω
  have hm : m = e * (Fintype.card κ + 2) + 1 := rfl
  clear_value m
  have hRangeEq : range (subst_computed_inputs t) = range t := (Fintype.equivFin τ).symm.surjective.range_comp t
  have al : Algebra.IsAlgebraic (adjoin Qbar (range (subst_computed_inputs t))) Ω := hRangeEq ▸ tb.isAlgebraic_field
  have m1 : 1 < m := hm ▸ Nat.succ_lt_succ (Nat.mul_pos hPeriodModel.pos (Nat.succ_pos _))
  have hCert := (cert Ω R finFamily.fg κ y D finFamily M x θ e N hPeriodModel).2
  obtain ⟨V, hVEq, hV⟩ : ∃ V : Submodule Ω R, inWidth D m = V ∧ ∀ g, g ∈ V ↔ TaggedIndex D m (fun _ => 1) g := ⟨_, rfl, fun _ => mem_weightedDerivationSpace_iff⟩
  have hVFG : V.FG := by
    obtain ⟨δ, d0, c, n, μ, h⟩ := fin Ω R finFamily.fg κ y D finFamily Empty Empty.elim
    refine ((((fg_span ((finite_range y).insert 1)).pow (c * (m + 0 + 1))).mul (span_range_fg μ)).map (LinearMap.mulLeft Ω (δ ^ (m + 0 + 1))⁻¹)).of_le fun g p =>
      ⟨_, h m 0 g (by simpa only [pow_zero] using (hV g).1 p), inv_mul_cancel_left₀ (pow_ne_zero _ d0) g⟩
  have hFG := hBaseInput.trans finFamily.fg
  obtain ⟨D₀, f₀, -⟩ := (hDualDerivations Qbar Ω hBaseInput τ t tb).1
  obtain ⟨D', f', -⟩ := (hDualDerivations Qbar R hFG _ _ (isTranscendenceBasis_sum_elim tb finFamily.tb)).1
  obtain ⟨l, K, hl, ch, hK, d, hdSpec, d0, hLattice⟩ := translate_zero_set_propagation2 Ω R finFamily.fg κ y D finFamily M x θ e N hPeriodModel τ (fun a => (D' (.inl a)).restrictScalars ℤ) V m (Module.finrank Ω V + 1)
    (fun a c => ⟨_, ((f₀.base_proof f' c).1 a).symm⟩) hVFG (zero_lt_one.trans m1)
  have ρV := Nat.lt_add_one (Module.finrank Ω V)
  generalize Module.finrank Ω V + 1 = ρ at hl ch hK ρV
  have wt : ∀ i, e * (m * l) + i * m = m * (e * l + i) := fun i => by ring
  have sd : ∀ i ≤ ρ, i * m * (Fintype.card κ + 1) ≤ m * l := fun i h => by
    rw [mul_comm i, mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h).trans hl)
  have hKFG : ∀ i ≤ ρ, (K i).FG := fun i h => (subFamily_fg _ x θ _ _).of_le (hK i h)
  have hConnected := connected_family_arithmetic_of_inputs Ω R τ κ t y D hBaseInput tb finFamily interp gt W hW m m1 (e * l) ρ V K hVFG hV fun i h => ⟨hKFG i h, fun g p => wt i ▸ hCert _ _ (sd i h) g (hK i h p)⟩
  have ld := hCertificate6 Ω R τ κ t y D hBaseInput tb finFamily interp gt W hW M x θ e N l (K 0) hPeriodModel m hm d hdSpec d0 hLattice
  obtain ⟨l₀, b₀, n₀, g₀, s₀, t₀, h₀⟩ := init Qbar Ω R τ κ t y D hBaseInput tb finFamily interp gt M x θ e N hPeriodModel (Fintype.card κ + 2) 1 (by omega) _ le_rfl
  choose rankSeq gens6 hNormProd3 profileSeq hRankEq2 _ hK' using fun i : Fin (ρ + 1) =>
    init Qbar Ω R τ κ t y D hBaseInput tb finFamily interp gt M x θ e N hPeriodModel _ _ (sd i i.is_le) _ (hK i i.is_le)
  have hSubLeV : SubFamily Ω (D ·) x θ (Fintype.card κ + 2) 1 ≤ V := fun g p => (hV g).2 (hm ▸ hCert _ 1 (by omega) g p)
  have hScaledMem : ∀ a ∈ range x, θ ^ (Fintype.card κ + 2) * a ∈ SubFamily Ω (D ·) x θ (Fintype.card κ + 2) 1 := fun a h => by
    choose J hIndexJ using fun o : Option κ => hPeriodModel.mem (show o.elim 1 y ∈ insert 1 (range y) by
      cases o
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    rw [SubFamily, show Fintype.card κ + 2 - 1 * (Fintype.card κ + 1) = 1 by omega, pow_one, pow_one]
    have w : (1 : R) ∈ HasUniformBound Ω (D ·) x := Submodule.subset_span ⟨J, (congrArg _ (funext hIndexJ)).trans (dual_deriv_option_one_eq_one finFamily)⟩
    simpa only [mul_one] using Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self (θ ^ (Fintype.card κ + 2))) w) (show a ∈ toFamily2 Ω x from Submodule.subset_span h)
  rw [← hm] at h₀
  generalize SubFamily Ω (D ·) x θ (Fintype.card κ + 2) 1 = E at ld s₀ hSubLeV hScaledMem
  have ev := hFrobChain Ω R τ κ t y D hBaseInput tb finFamily interp gt W hW m m1 (e * l) ρ E V K D' f' hVFG ρV hSubLeV ch hConnected ld
  have := hBaseInput.hFlatRep
  have := hFG.hFlatRep
  have key : ∀ p, ∃ G : Set R, (∀ g, (g ∈ E → g ∈ W R p → g ∈ G) ∧ (g ∈ G → g ∈ V ∧ g ∈ W R p)) ∧
      ((∃ G, AuxiliaryBounds W t y m (e * l) ρ E V K p G) → AuxiliaryBounds W t y m (e * l) ρ E V K p G) := fun p => by
    by_cases h : ∃ G, AuxiliaryBounds W t y m (e * l) ρ E V K p G
    · obtain ⟨G, h⟩ := h
      refine ⟨G, ?_, fun _ => h⟩
      obtain ⟨_, C, j, J, F, n, -, -, -, q, rfl⟩ := h
      exact fun g => ⟨fun a c => ⟨hSubLeV a, c, (q.2 ρ).2.1 (Submodule.subset_span ⟨g, a, rfl⟩)⟩, fun a => ⟨a.1, a.2.1⟩⟩
    · exact ⟨{g | g ∈ E ∧ g ∈ W R p}, fun g => ⟨And.intro, fun a => ⟨hSubLeV a.1, a.2⟩⟩, fun a => (h a).elim⟩
  choose G hG slotDegree using key
  have ex : ∀ᶠ p in primesAtTop, p % m = 1 → AuxiliaryBounds W t y m (e * l) ρ E V K p (G p) := by
    filter_upwards [ev, (DerivationHeights.ModPReduction.reductionAxioms_holds W hW Ω R).1, (DerivationHeights.ModPReduction.reductionAxioms_holds W hW Qbar R).1, (DerivationHeights.ModPReduction.residue_degree_trace_compat W hW R R).2 _ _ D' f'.survives, DerivationHeights.ModPReduction.GradedModuleValuations.eventually_prime2,
      (eventually_ge_atTop (m * (e * l) + 1)).filter_mono (inf_le_left : primesAtTop ≤ atTop)] with p a ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp size2 h
    obtain ⟨D₁, fr, -⟩ := c
    obtain ⟨C, hC⟩ := DerivationHeights.Frame2.exists_cartier_operator p (DerivationHeights.Frame2.upperThreshold (W Qbar p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : e * l ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (size2.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact slotDegree p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨G, ?_, fun p g q => (hG p g).1 ((span_mul_span Ω _ _).trans_le (span_le.2 ?_) q)⟩
  swap
  · rintro _ ⟨_, rfl, a, h, rfl⟩
    exact hScaledMem a h
  rw [ResidueIndependenceConditions, hVEq]
  refine ⟨fun p g => (hG p g).2, fun I _ _ L _ _ _ _ ι hIota => ?_⟩
  have hAssembled := hSpanProp3 Ω R τ κ t y D hBaseInput tb finFamily interp gt W hW I L ι hIota V
  obtain ⟨c₁, h₀⟩ := h₀ I
  obtain ⟨M₀, c₀, a1, a2, a3⟩ := exists_fg_growth_submodule level2 (subst_computed_inputs t) al (h₀ L ι hIota)
  rw [span_range_prod_eq_prod_map, s₀] at a2
  have : ∀ i, ∃ U : Submodule Qbar L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, Good Qbar t y ι (m * (e * l + i)) c' (subst_computed_inputs t) g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, c', u1, hTransBound, hSpan37⟩ := exists_fg_growth_submodule level2 (subst_computed_inputs t) al (q L ι hIota)
      exact ⟨U, fun _ => ⟨hKFG i h, u1, by rw [hTransBound, span_range_prod_eq_prod_map, hRankEq2], c', wt i ▸ hSpan37⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 hClosed16 using this
  have it : ∀ a, ∃ M : Submodule Qbar L, M.FG ∧ (∀ g ∈ M, Good Qbar t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) (subst_computed_inputs t) g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      UniformBounds2.consistentBlockSum W t y m (e * l) fun p _ C J => ∀ F n, SubmoduleSequence W y ρ E V K p C J F n → ReductionSpanGenerated W ι p (exists_finite_orbit_representatives2 W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨(a3 g q).mono (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono hSubLeV) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(hAssembled M₀ hVFG a1).1 E hSubLeV a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, hTransBound, hSpan37⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (hAssembled M hVFG u1).2 m m1 (e * l) ρ _ _ (subst_computed_inputs t) K 𝒦 hRangeEq.ge hConnected hClosed16 hTransBound
      refine ⟨M', v1, fun g q => ⟨(v2 g q).1.mono (by omega) subset_rfl, (v2 g q).2⟩, ?_⟩
      filter_upwards [hSpan37, v3] with p h h' _ C j J c1 c2 finiteness_branch_of_auxiliary_results F n q
      exact h' C j J c1 c2 finiteness_branch_of_auxiliary_results _ (q.2 a).1 _ (q.2 a).2.2.1 _ (q.2 (a + 1)).2.2.1 (q.2 a).2.2.2.1 (h C j J c1 c2 finiteness_branch_of_auxiliary_results F n q)
  obtain ⟨M, u1, hTransBound, hSpan37⟩ := it (c₀ + ρ)
  refine ⟨M, u1, fun g q => ⟨(hTransBound g q).1.mono (by omega) subset_rfl, (hTransBound g q).2⟩, ?_⟩
  filter_upwards [hSpan37, ex] with p h h' pm
  obtain ⟨_, C, j, J, F, n, c1, c2, finiteness_branch_of_auxiliary_results, q, hSpec⟩ := h' pm
  change ReductionSpanGenerated W ι p (G p) M
  rw [hSpec, ← (q.2 _).2.2.2.2 (Nat.le_add_left ρ c₀)]
  exact h C j J c1 c2 finiteness_branch_of_auxiliary_results F n q
end UniformPoints2.ValuationDerivation.V
