/- Reading edition
Packages controlled growth elements as a submodule, shows they transport along compatible
embeddings, and proves the controlled window criterion, window valuation step and fiber
power target step.
-/

import P.AdditionalResults.M.ModPReductionAndFiberPowerSteps
import P.AdditionalResults.R.ReductionOfIntegralCombinations
import P.AdditionalResults.P.ProductSpanCoefficientExpansion

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.TowerTransitivityReduction
open IntermediateField Set Filter
open DerivationHeights.Frame2 (primesAtTop upperThreshold residueImage2 Corresponds)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open Coordinates4 (Qbar)

section
open DerivationHeights.Frame2.J
variable {k Ω R L L' τ κ I I' : Type} [Field k] [Field Ω] [Field R] [Field L] [Field L'] [Algebra Ω R] [Algebra Ω L] [Algebra k L]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] {μ : MultiplicityFunction Ω R} {t : τ → Ω} {y : κ → R}
  {ι : I → R →ₐ[Ω] L} {m c l : ℕ} {b : Fin l → Ω} {g : L}

variable (k μ t y ι m c b) in
def controlledGrowthSubmodule : Submodule k L where
  carrier := {g | IsControlledGrowthFunction k μ t y ι m c b g}
  add_mem' p q D hD O hO π hπ := by
    rw [add_mul]
    exact (p D hD O hO π hπ).add (q D hD O hO π hπ)
  zero_mem' D _ O hO π _ := by
    rw [zero_mul]
    exact (boundedSubmodule2 D m _ k hO.2).zero_mem
  smul_mem' a g p D hD O hO π hπ := by
    rw [smul_mul_assoc]
    exact (boundedSubmodule2 D m _ k hO.2).smul_mem a (p D hD O hO π hπ)
theorem mem_controlledGrowthSubmodule : g ∈ controlledGrowthSubmodule k μ t y ι m c b ↔ IsControlledGrowthFunction k μ t y ι m c b g := Iff.rfl

theorem controlled_growth_map_of_compatible (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) [CharZero k] [Algebra k Ω] [Algebra Ω L'] [Algebra k L'] [IsScalarTower k Ω L] [IsScalarTower k Ω L']
    [Fintype I'] [DecidableEq I'] {D₀ : κ → Derivation Ω R R} (hDeriv32 : Scheme2 k μ t y D₀) {ι' : I' → R →ₐ[Ω] L'} (e : I ≃ I') (α : L →ₐ[Ω] L')
    (hα : ∀ i a, α (ι i a) = ι' (e i) a) (scale2 : IsIndependentCompositum ι) (hActs : IsIndependentCompositum ι') (fg : FinitelyGeneratedExtension k L) (tb : IsTranscendenceBasis k (Z t y ι))
    (h : IsControlledGrowthFunction k μ t y ι m c b g) : IsControlledGrowthFunction k μ t y ι' m c b (α g) := by
  intro D' hD' O hO π' hπ
  have le : ⨆ i, (ι' i).fieldRange ≤ α.fieldRange := iSup_le fun i => by
    rintro _ ⟨a, rfl⟩
    exact ⟨ι (e.symm i) a, (hα _ a).trans (congrArg (fun j => ι' j a) (e.apply_symm_apply i))⟩
  have sj : Function.Surjective α := fun x => le (hActs.1.ge mem_top)
  have em := hDeriv32.inv I I' L L' ι e.symm (AlgEquiv.ofBijective α ⟨α.toRingHom.injective, sj⟩) O scale2
  have hCompEq : (fun i => ((AlgEquiv.ofBijective α ⟨α.toRingHom.injective, sj⟩ : L ≃ₐ[Ω] L') : L →ₐ[Ω] L').comp (ι (e.symm i))) = ι' :=
    funext fun i => AlgHom.ext fun a => (hα _ a).trans (congrArg (fun j => ι' j a) (e.apply_symm_apply i))
  rw [hCompEq] at em
  replace em : μ I' L' ι' O = μ I L ι (O.comap (α : L →+* L')) := em
  obtain ⟨π, rfl⟩ := sj π'
  have eqv : (O.valuation.comap (α : L →+* L')).IsEquiv (O.comap (α : L →+* L')).valuation :=
    Valuation.isEquiv_iff_val_le_one.2 fun {a} => (O.valuation_le_one_iff _).trans ((O.comap (α : L →+* L')).valuation_le_one_iff a).symm
  have un : IsValuationUniformizer (O.comap (α : L →+* L')) π := ⟨fun z => hπ.1 (by rw [z, map_zero]), eqv.lt_one_iff_lt_one.1 hπ.2.1,
    fun a p => (eqv a π).1 (hπ.2.2 _ (eqv.lt_one_iff_lt_one.2 p))⟩
  have o := (integral_or_comap_isDVR O hO.1 (α : L →+* L')).resolve_left fun a => by
    have p : O.valuation (α π⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (a π⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 hπ.1)] at p
    exact p.not_gt hπ.2.1
  obtain ⟨D, hD, -⟩ := (hDualDerivations k L fg _ _ tb).1
  have := hD.sector_and_auxiliary_inputs
  obtain ⟨ε, hz⟩ : ∃ ε : τ ⊕ I × κ ≃ τ ⊕ I' × κ, ∀ a, α (Z t y ι a) = Z t y ι' (ε a) :=
    ⟨Equiv.sumCongr (Equiv.refl τ) (e.prodCongr (Equiv.refl κ)), fun a => by
      rcases a with a | ⟨i, a⟩
      · exact α.commutes _
      · exact hα i _⟩
  have key : ∀ u : τ ⊕ I × κ → L, map_log_jacobian_det D' (fun a => α (u (ε.symm a))) = α (map_log_jacobian_det D u) := by
    intro u
    have e1 : map_log_jacobian_det (D' ∘ ε) (α.restrictScalars k ∘ u) = map_log_jacobian_det D' (fun a => α (u (ε.symm a))) := by
      refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self ε _)
      ext a b
      exact congrArg (fun x => D' (ε a) (α (u x))) (ε.symm_apply_apply b).symm
    have e2 : map_log_jacobian_det (D' ∘ ε) (α.restrictScalars k ∘ Z t y ι) = 1 := jacobianDet_eq_one2 fun a b =>
      ((congrArg (D' (ε a)) (hz b)).trans (hD'.dual _ _)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)
    rw [← e1, jacobian_comp_eq_mul (du := hD.dual) (j := α.restrictScalars k) (D' ∘ ε) u, e2, one_mul]
    rfl
  obtain ⟨u, hu, l⟩ := h D hD _ ⟨o, fun a => by
    show α.restrictScalars k (algebraMap k L a) ∈ O
    rw [AlgHom.commutes]
    exact hO.2 a⟩ π un
  obtain ⟨β, hβ, -, eβ⟩ := exists_mem_valuation_eq_height (algebraMap Ω L ∘ b) (O.comap (α : L →+* L'))
  beta_reduce at l
  rw [← eβ, ← map_pow, ← map_pow, ← map_mul] at l
  obtain ⟨⟨a, ha⟩, hValEq⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 l
  replace hValEq : a * (β ^ c * map_log_jacobian_det D u ^ m) = g * π ^ (m - m ⌈/⌉ μ I L ι (O.comap (α : L →+* L'))) := hValEq
  rw [em, ← map_pow α, ← map_mul α, ← hValEq]
  refine ⟨fun a => α (u (ε.symm a)), fun _ => hu _, ?_⟩
  have l : O.valuation (α β) ≤ ht (algebraMap Ω L' ∘ b) O := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [map_one, map_one]
      exact one_le_height7 _ _
    · exact (congrArg O.valuation (α.commutes (b i))).trans_le (valuation_le_inv_height (algebraMap Ω L' ∘ b) O i)
  rw [key, map_mul α, map_mul α, map_pow α, map_pow α, map_mul, map_mul, map_pow, map_pow]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (mul_le_mul' (pow_le_pow_left' l c) le_rfl)

end

open Submodule UniformBounds2.WeightedSpecialization.blockSubmodule in
theorem controlled_window_criterion_proof (pow : UniformBounds2.GenericCompositumExists) (of_mem_span : UniformBounds2.FrobeniusStableSpanExists) : UniformBounds2.ControlledWindowCriterion := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ hTrdeg5 tb coordForm interp gt
  obtain ⟨W, hW⟩ := DerivationHeights.ModPReduction.definingMatrixHeightBound_holds (k := Qbar)
  obtain ⟨m, m1, c, l, b, E, V, F, hDeg22, hExtField, hCoeffs6, -, hSpanTop13, hF, h⟩ := of_mem_span Ω R τ κ t y D μ hTrdeg5 tb coordForm interp gt W hW
  obtain ⟨r, ψ, li, rfl⟩ := right_independent_of_basis_change hDeg22
  refine ⟨m, by omega, c, l, r, b, ψ, fun i => hSpanTop13 _ (subset_span ⟨i, rfl⟩), fun n L _ _ _ _ ι hι => ?_⟩
  obtain ⟨M, hFinM, hM, ev⟩ := h (Fin n) L ι hι
  have r1 := boundedStrip_of_finiteType2 hTrdeg5
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R coordForm.fg interp L (Fin n) ι hι
  have r2 : boundedStrip Qbar R := boundedStrip_of_finiteType2 (hTrdeg5.trans coordForm.fg)
  have hQBarL : boundedStrip Qbar L := boundedStrip_of_finiteType2 (hTrdeg5.trans fL)
  obtain ⟨e, hEMem, e0⟩ := (Submodule.ne_bot_iff E).1 hExtField
  have mem : ∏ i, ι i e ∈ span Ω (M : Set L) := by
    obtain ⟨hAdjointPairs, -, hLower, hSlopeBound⟩ := DerivationHeights.ModPReduction.reductionAxioms_holds W hW Ω L
    have fr : ∃ᶠ p in primesAtTop, p % m = 1 := primeDivisors m1
    obtain ⟨p, p1, ⟨⟨o⟩, -⟩, hTwoPowLe, hFourSmulMem, hQuinticRel, hQuinticImage⟩ := (fr.and_eventually (hAdjointPairs.and ((hLower _ (finite_singleton (∏ i, ι i e))).and
      ((hSlopeBound _ _ (fg_span (finite_singleton (∏ i, ι i e))) (fg_span_of_fg2 hFinM)).1.and ((hW.mem R e).and ev))))).exists
    refine hFourSmulMem.2.2 ?_ (mem_span_singleton_self _)
    rw [hTwoPowLe.1, image_singleton, span_singleton_le_iff_mem]
    have := hQuinticImage p1 _ rfl (subset_span ⟨fun _ => e, fun _ => (hF p e).1 hEMem hQuinticRel, rfl⟩)
    refine span_mono ?_ this
    rintro a ⟨-, g, hgMem11, rfl⟩
    exact ⟨g, subset_span hgMem11, rfl⟩
  obtain ⟨a, hAMem, a0⟩ := change_support_weight_bound ψ ι (ind _ ψ li) (hCoeffs6 hEMem) e0 M (fun g hg => (hM g hg).2) mem
  exact ⟨a, (hM _ hAMem).1, a0⟩


open DerivationHeights.ModPReduction.Preliminaries12 in
theorem window_valuation_step_proof (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (pow : UniformBounds2.GenericCompositumExists) (componentBoundsAssembly_holds : UniformBounds2.UltralimitVanishing) (of_mem_span : UniformBounds2.FrobeniusStableSpanExists) : UniformBounds2.WindowValuationStep := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ hTrdeg5 tb hD interp gt
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := DerivationHeights.ModPReduction.definingMatrixHeightBound_holds (k := Qbar)
  obtain ⟨m, m1, c, l, b, E, V, F, hDeg22, e0, hCoeffs6, top, hSpanTop13, hF, hM⟩ := of_mem_span Ω R τ κ t y D μ hTrdeg5 tb hD interp gt W hW
  have := charZero_of_algebra Qbar Ω
  have : boundedStrip Qbar Qbar := boundedStrip_of_finiteType2 (fg_top_iff.2 inferInstance)
  have := boundedStrip_of_finiteType2 hTrdeg5
  have := boundedStrip_of_finiteType2 (hTrdeg5.trans hD.fg)
  obtain ⟨ν, ψ, li, rfl⟩ := weightedColumnBlocks hDeg22
  obtain ⟨U, hU, hm⟩ := exists_ultrafilter m m1
  replace hU : (U : Filter ℕ) ≤ primesAtTop := hU
  obtain ⟨r, B, hB⟩ := exists_eventual_spanning_basis U (fun p => upperThreshold (W Ω p)) fun p => reduce2 (limitForm (W Ω p)) ψ (F p)
  have hF' : ∀ᶠ p in U, ∀ g ∈ F p, ∃ a : Fin ν → W Ω p, ∑ j, (a j : Ω) • ψ j = g := by
    filter_upwards [hU (eventually_nonempty_corresponds2 hW Ω R), hU (eventually_mem_ring hW ψ), hU (hW.ind Ω R _ _ li)] with p o m1 l1 g hg
    obtain ⟨o⟩ := o
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 ((hF p g).2 hg).1
    exact ⟨fun j => ⟨a j, (co m1 l1 ((hF p _).2 hg).2).1 j⟩, rfl⟩
  have all : ∀ N : ℕ, ∃ (n : ℕ) (w : Fin n → (Fin N × Fin r → Fin ν) → Ω) (T : ℕ → Fin n → Qbar), LinearIndependent Qbar w ∧
      (∀ (s : Fin n → Qbar) (I : Type) [Fintype I] [DecidableEq I] (e : Fin N × Fin r ≃ I), ForAllIndependentEmbeddings Qbar Ω R I fun _ _ _ _ _ ι =>
        IsControlledGrowthFunction Qbar μ t y ι m c b (ev Ω (fun i j => ι (e i) (ψ j)) (∑ i, s i • w i))) ∧ ∀ᶠ p in U, BoundContext.maxValuation2 (W Qbar p) (T p) = 1 ∧
        ∃ (a : (Fin N × Fin r → Fin ν) → W Ω p) (c : upperThreshold (W Ω p)), ∑ i, T p i • w i = (W Ω p).subtype ∘ a ∧
          limitForm (W Ω p) ∘ a = fun J => c * blockDetProduct (B p) J := by
    intro N
    obtain ⟨L, _, _, ι, scale2⟩ := pow.1 Ω R hD.fg (Fin N × Fin r)
    let _ : Algebra Qbar L := ((algebraMap Ω L).comp (algebraMap Qbar Ω)).toAlgebra
    have : IsScalarTower Qbar Ω L := .of_algebraMap_eq fun _ => rfl
    obtain ⟨fL, -, -, hPowPart, lL, -, mp⟩ := pow.2 Ω R hD.fg interp L _ ι scale2
    have := boundedStrip_of_finiteType2 (hTrdeg5.trans fL)
    obtain ⟨M, hFinM, hgMem11, sM⟩ := hM _ L ι scale2
    obtain ⟨n, w, T, lw, hw, hT⟩ := exists_antisymmetrized_blockDetProduct_reduction hW hU ψ ι (lL _ ψ li) hF' hB hFinM (fun g hg => exists_coeffs_of_mem_prod_map_span ψ ι (hgMem11 g hg).2)
      (by
        filter_upwards [hU sM, hm] with p h1 h2
        intro _ T e
        exact h1 h2 T e)
    refine ⟨n, w, T, lw, fun s I _ _ e L' _ _ _ _ ι' hActs => mem_controlledGrowthSubmodule.1 ?_, hT⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smul_of_tower]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha, e1⟩ := hw i
    rw [← e1, ev_antisymmetrize]
    refine sum_mem fun π _ => zsmul_mem ?_ _
    obtain ⟨α, hα⟩ := mp L' I ι' ((Equiv.prodCongrRight π).trans e).toEmbedding hActs
    have g1 := controlled_growth_map_of_compatible hDualDerivations gt ((Equiv.prodCongrRight π).trans e) α hα scale2 hActs (hTrdeg5.trans fL) (isTranscendenceBasis_sum_elim tb (hPowPart κ y hD.tb)) (hgMem11 _ ha).1
    rw [algHom_ev] at g1
    simp only [hα] at g1
    exact mem_controlledGrowthSubmodule.2 g1
  choose n w T lw multivariateWronskian hT using all
  obtain ⟨T', n0, H⟩ := componentBoundsAssembly_holds W hW U hU n (fun p v => T v.1 p v.2) fun N => (hT N).mono fun p h => h.1
  have s0 : ∀ N, ∑ i, T' ⟨N, i⟩ • w N i ≠ 0 := fun N z =>
    (n0 N).elim fun i h => h (Fintype.linearIndependent_iff.1 (lw N) (fun i => T' ⟨N, i⟩) z i)
  obtain ⟨J₁, hJNe⟩ := Function.ne_iff.1 (s0 1)
  obtain ⟨J₀, rfl⟩ : ∃ J₀ : Fin r → Fin ν, J₁ = J₀ ∘ Prod.snd :=
    ⟨fun x => J₁ (0, x), funext fun p => congrArg J₁ (Prod.ext (Subsingleton.elim _ _) rfl)⟩
  obtain ⟨r1, r2⟩ := pass (κ := fun p => upperThreshold (W Ω p)) (O := fun p => W Ω p) (fun p => limitForm (W Ω p))
    (fun p a z => (reduce_eq_zero_iff_val_lt_one a.2).1 ((reduce_coe2 a).trans z)) B w (fun p v => T v.1 p v.2) T'
    (H Ω) (fun N => (hT N).mono fun p h => h.2) J₀
  obtain ⟨u, hUEq⟩ : ∃ u : (Fin r → Fin ν) → Ω, (fun J : Fin r → Fin ν => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) = u := ⟨_, rfl⟩
  have u0 : u J₀ ≠ 0 := fun z => hJNe ((congrFun hUEq J₀).trans z)
  rw [hUEq] at r1 r2
  have pr := fun N => exists_smul_blockDetProduct u0 (s0 N) (r1 N)
  have hLinAd := linear_independent_of_cover li (A := ad u J₀) (J := J₀) fun z => by
    obtain ⟨g, -, e⟩ := pr 1
    refine hJNe ((congrFun e _).trans ?_)
    rw [Pi.smul_apply, blockDetProduct, Fin.prod_univ_one]
    exact (congrArg (g • ·) z).trans (smul_zero g)
  obtain ⟨hSpanFirst, top'⟩ := controlledRatioField hLinAd e0 (fun g hg => by
    obtain ⟨e, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hCoeffs6 hg)
    refine mem_span_of_spanDefect_eq_zero ψ u0 (r2 e ?_)
    filter_upwards [hB, hU (eventually_mem_ring hW e), hU (hW.mem R (∑ j, e j • ψ j))] with p hB m1 hgMem10
    exact ⟨fun j => ⟨e j, m1 j⟩, rfl, hB.2.1 ⟨fun j => ⟨e j, m1 j⟩, (hF p _).1 hg hgMem10, rfl⟩⟩) top
  refine ⟨m, by omega, c, l, r, b, _, ⟨hSpanFirst, hLinAd, top'⟩, fun i => hSpanTop13 _ (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)),
    fun Λ _ _ => ?_⟩
  obtain ⟨g, hG, e⟩ := pr (Fintype.card Λ)
  refine ⟨g, hG, fun L _ _ _ _ ι scale2 => ?_⟩
  have g1 := multivariateWronskian _ (fun i => T' ⟨_, i⟩) _ ((Fintype.equivFin Λ).symm.prodCongr (Equiv.refl _)) L ι scale2
  beta_reduce at g1
  rw [e, map_smul, ev_blockDetProduct] at g1
  have e2 : commutator3 (fun b => ∑ j, ad u J₀ b j • ψ j) ι = ∏ l : Λ, (Matrix.of fun a b => ∑ j, ad u J₀ b j • ι (l, a) (ψ j)).det := by
    simp only [commutator3, map_sum, map_smul]
  show IsControlledGrowthFunction Qbar μ t y ι m c b (g • commutator3 (fun b => ∑ j, ad u J₀ b j • ψ j) ι)
  rw [e2, ← (Fintype.equivFin Λ).symm.prod_comp]
  exact g1


theorem fiber_power_target_step_proof : UniformBounds2.FiberPowerTargetStep := fun left_supplement_of_base _ pow _ componentBoundsAssembly_holds of_mem_span => ⟨window_valuation_step_proof left_supplement_of_base pow componentBoundsAssembly_holds of_mem_span, controlled_window_criterion_proof pow of_mem_span⟩

end UniformBounds2.TowerTransitivityReduction
