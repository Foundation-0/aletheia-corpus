/- Reading edition
Provides monotonicity of height conductor bounds, an inequality on exponents, and eventual
identities for reduced powers of submodules, then combines frame, power, cartier and
ultralimit inputs into a reduction statement.
-/

import P.AdditionalResults.R.ReducedProductSubmodules

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.FiberPowerReductionProof
open Submodule Set Filter
open DerivationHeights.Frame2 (Frame2 IsCartierOperator2 primesAtTop upperThreshold residueImage2 Corresponds residueImageSpan CompatibleReduction exists_cartier_operator)
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis reductionAxioms_holds residue_degree_trace_compat)
open DerivationHeights.ModPReduction.Preliminaries12 (mem_reduceSpan_iff reduce_prod2)
open DerivationHeights.ModPReduction.GradedModuleValuations (algebraMap_reduce reduce_surjective2 eventually_reduceSpan_prod eventually_prime2 fg_finset_prod reduce_one3)
open Coordinates4 (Qbar)
theorem splitting_map {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {O : ValuationSubring K} {m m' : ℕ} {g : K}
    {γ γ' : O.ValueGroup} (a : HasLogJacobianValuationBound D O m g γ) (e : m = m') (l : γ ≤ γ') : HasLogJacobianValuationBound D O m' g γ' := e ▸ a.mono l
theorem mul_add_mul_lt_mul {c c' q m : ℕ} (a : c ≤ c' + 1) (b : (q + 1) * (m + 2) ≤ c') : c * (m + 1) + q * (m + 2) < c' * (m + 2) := by
  nlinarith [Nat.mul_le_mul_right (m + 1) a]
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra Qbar Ω] [Algebra Ω R] [Algebra Qbar R] [Algebra Ω L] [Algebra Qbar L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I] {W : ValuationFamily Qbar} {ι : I → R →ₐ[Ω] L} [IsScalarTower Qbar Ω R] [IsScalarTower Qbar Ω L] [boundedStrip Qbar Ω] [boundedStrip Qbar R] [boundedStrip Qbar L]
theorem change_support_weight_bound (hW : IntegralChangeOfBasis W) (t : τ → Ω) {M 𝒦 B : Submodule Qbar L} (hMFG2 : M.FG) (hKFG2 : 𝒦.FG) (hB : B = span Qbar (insert 1 (range (algebraMap Ω L ∘ t)))) (m q N i : ℕ) :
    ∀ᶠ p in primesAtTop, ∀ [Corresponds (W Qbar p) (W L p)] [Corresponds (W Ω p) (W L p)] j J, p = (m + 2) * j + (1 + (m + 2) * (N + i)) → J + N = (m + 1) * (j + (N + i)) + 1 →
      residueImageSpan (W Qbar p) (W L p) (M ^ (m + 1) * B ^ (q * (m + 2))) ^ j * residueImageSpan _ _ (M ^ (1 + (N + i) * m) * 𝒦 * B ^ (q * (m + 2) * (N + i))) =
      span (upperThreshold (W Qbar p)) (insert 1 (range (algebraMap (upperThreshold (W Ω p)) (upperThreshold (W L p)) ∘ residueImage2 _ ∘ t))) ^ (q * (p - 1)) * (residueImageSpan _ _ M ^ (J - i) * residueImageSpan _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have hBFG : B.FG := hB ▸ fg_span f
  have mu := fun U U' a b => ((reductionAxioms_holds W hW Qbar L).2.2.2 U U' a b).1
  filter_upwards [mu _ _ (hMFG2.pow (m + 1)) (hBFG.pow (q * (m + 2))), mu _ _ ((hMFG2.pow (1 + (N + i) * m)).mul hKFG2) (hBFG.pow (q * (m + 2) * (N + i))), mu _ _ (hMFG2.pow (1 + (N + i) * m)) hKFG2,
    eventually_reduce_pow hW hMFG2 (m + 1), eventually_reduce_pow hW hMFG2 (1 + (N + i) * m), eventually_reduce_pow hW hBFG (q * (m + 2)), eventually_reduce_pow hW hBFG (q * (m + 2) * (N + i)), (reductionAxioms_holds W hW Qbar L).2.2.1 _ f]
    with p a1 a2 a3 b1 b2 first_index_card_le_two_pow_T first_construction_cost_le_size c _ _ j J hp hIndexJ
  have e1 : p - 1 = (m + 2) * (j + (N + i)) := Nat.sub_eq_of_eq_add (hp.trans (by ring))
  have e2 : J - i = (m + 1) * j + (1 + (N + i) * m) := Nat.sub_eq_of_eq_add (Nat.add_right_cancel (hIndexJ.trans (by ring : _ = (m + 1) * j + (1 + (N + i) * m) + i + N)))
  have hSpanEq : residueImageSpan (W Qbar p) (W L p) B = span (upperThreshold (W Qbar p)) (insert 1 (range (algebraMap (upperThreshold (W Ω p)) (upperThreshold (W L p)) ∘ residueImage2 _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, reduce_one3, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (algebraMap_reduce _ _).symm)
  rw [e1, e2, a1.1, a2.1, a3.1, b1, b2, first_index_card_le_two_pow_T, first_construction_cost_le_size, hSpanEq]
  exact curve_valuation_ratio_cases _ _ _ _ _ _ _
theorem one2 (cartier_span_product_statement : CartierProductCompatibility) (lim : ExistsGrowthSubmodule) (hW : IntegralChangeOfBasis W) {t : τ → Ω} {y : κ → R} {D₀ D₁ D₂} (f₀ : TranscendenceBasisWithDualDerivations (k := Qbar) t D₀) (f₁ : TranscendenceBasisWithDualDerivations (k := Qbar) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : TranscendenceBasisWithDualDerivations (k := Qbar) (Z t y ι) D₂) (un : ∀ D, TranscendenceBasisWithDualDerivations (k := Qbar) (Z t y ι) D → D = D₂) {V K : Submodule Ω R} {M 𝒦 : Submodule Qbar L} (hSpanLe17 : V.FG) (hKFG3 : K.FG) (hMFG2 : M.FG)
    (hKFG2 : 𝒦.FG) {m N i c c' l : ℕ} {b : Fin l → Ω} (hb : range t ⊆ range b)
    (hBlockSum2 : consistentBlockSum W t y (m + 2) N fun p _ C J => ∀ g ∈ residueImageSpan (W Ω p) (W R p) V ^ (J - i) * residueImageSpan _ _ K, C g ∈ residueImageSpan (W Ω p) (W R p) V) (hSpanK : span Ω (𝒦 : Set L) = pm ι K)
    (hGrowthK : ∀ g ∈ 𝒦, Good Qbar t y ι ((m + 2) * (N + i)) c' b g) (hM : ∀ g ∈ M, Good Qbar t y ι (m + 2) c b g ∧ g ∈ pm ι V) : ∃ M' : Submodule Qbar L, M'.FG ∧
      (∀ g ∈ M', Good Qbar t y ι (m + 2) (max (c - 1) ((Fintype.card τ + 1) * (m + 2))) b g ∧ g ∈ pm ι V) ∧
      consistentBlockSum W t y (m + 2) N fun p _ C J => ∀ F ≤ residueImageSpan (W Ω p) (W R p) V, ∀ F' ≤ residueImageSpan (W Ω p) (W R p) V, IsRightInvertible p (residueImage2 _ ∘ y) C (F ^ (J - i) * residueImageSpan _ _ K) F' →
        ReductionSpanGenerated W ι p (exists_finite_orbit_representatives2 W V p F) M → ReductionSpanGenerated W ι p (exists_finite_orbit_representatives2 W V p F') M' := by
  obtain ⟨B, hB⟩ : ∃ B, B = span Qbar (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  have hBFG : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have hAux := change_support_weight_bound hW t hMFG2 hKFG2 hB m (Fintype.card τ) N i
  have cr := exists_nonzero_common_multiplier cartier_span_product_statement hW f₀ f₁ f₂
  obtain ⟨M', hFG, hMPrimeSpec, combinedGenSystem, val⟩ := lim W hW L _ (Z t y ι) (m + 2) (1 + (m + 2) * (N + i)) _ _ (Nat.succ_pos _) ((hMFG2.pow (m + 1)).mul (hBFG.pow (Fintype.card τ * (m + 2))))
    (((hMFG2.pow (1 + (N + i) * m)).mul hKFG2).mul (hBFG.pow (Fintype.card τ * (m + 2) * (N + i)))) D₂ f₂
  unfold consistentBlockSum at hBlockSum2 ⊢
  have hGenSys := combinedGenSystem Ω (pm ι V) (fg_finset_prod Finset.univ fun i => hSpanLe17.map (ι i).toLinearMap) (by
    unfold DerivationHeights.ModPReduction.Good
    filter_upwards [eventually_corresponds_all_pairs Ω R L hW, hom ι hW, cr, hAux, hBlockSum2, eventually_reduce_prodMap ι hW hSpanLe17, eventually_reduce_prodMap ι hW hKFG3, eventually_span_reduce_comm Ω hW hKFG2] with p o hm cr hAux hBlockSum2 bV hBaseEq10 hSpanEq36 _ C' hC' j r hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    obtain rfl := Finset.mem_singleton.1 hr
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := slotDegree (W Qbar p) (W Ω p) (W L p)
    have hIndexJ : (m + 1) * j + (1 + (N + i) * m) + i + N = (m + 1) * (j + (N + i)) + 1 := by ring
    have a := (sec ι' h C C' hC hC' _ _ (hBlockSum2 C (j + (N + i)) _ hC (hp.trans (by ring)) hIndexJ)).1 g (mem_pm_pow_mul_of_mem_span_pow_mul ι' (residueImage2 _ ∘ t) (M := residueImageSpan (W Qbar p) (W L p) M)
      ((span_le.2 fun a x => by
        obtain ⟨g, a1, a2, a3⟩ := mem_reduceSpan_iff.1 x
        exact mem_reduceSpan_iff.2 ⟨g, (hM g a1).2, a2, a3⟩).trans (bV ι' h).le) (Eq.trans hSpanEq36 (by rw [hSpanK]; exact hBaseEq10 ι' h)) ((hAux j _ hp hIndexJ).le hg))
    obtain ⟨g', a1, -, a2⟩ := mem_reduceSpan_iff.1 ((bV ι' h).ge a)
    exact ⟨g', a1, a2⟩)
  refine ⟨M', hFG, fun g hg => ⟨fun D hD O relativeDimGain => ?_, hGenSys hg⟩, ?_⟩
  · rw [un D hD]
    obtain ⟨β, -, hBetaInt, hβ⟩ := exists_mem_valuation_eq_height (algebraMap Ω L ∘ b) O
    have h1 := one_le_height7 (algebraMap Ω L ∘ b) O
    have hMLe : M ≤ boundedSubmodule2 D₂ (m + 2) (ht (algebraMap Ω L ∘ b) O ^ c) Qbar relativeDimGain.2 := fun g x => (hM g x).1 D₂ f₂ O relativeDimGain
    have hKLe : 𝒦 ≤ boundedSubmodule2 D₂ ((m + 2) * (N + i)) (ht (algebraMap Ω L ∘ b) O ^ c') Qbar relativeDimGain.2 := fun g x => hGrowthK g x D₂ f₂ O relativeDimGain
    have hBLe : B ≤ boundedSubmodule2 D₂ 0 (ht (algebraMap Ω L ∘ b) O) Qbar relativeDimGain.2 := hB.le.trans (span_le.2 (by
      rintro _ (rfl | ⟨a, rfl⟩)
      · exact heightConductorBound_zero_iff.2 ((map_one _).trans_le h1)
      · obtain ⟨x, e⟩ := hb ⟨a, rfl⟩
        have := valuation_le_inv_height (algebraMap Ω L ∘ b) O x
        rw [Function.comp_apply, e] at this
        exact heightConductorBound_zero_iff.2 this))
    have aG := mul_le_boundedSubmodule (pow_le_boundedSubmodule hMLe (m + 1)) (pow_le_boundedSubmodule hBLe (Fintype.card τ * (m + 2)))
    have aH := mul_le_boundedSubmodule (mul_le_boundedSubmodule (pow_le_boundedSubmodule hMLe (1 + (N + i) * m)) hKLe) (pow_le_boundedSubmodule hBLe (Fintype.card τ * (m + 2) * (N + i)))
    have nm := mul_add_mul_lt_mul (c := c) (q := Fintype.card τ) (m := m) (c' := max (c - 1) ((Fintype.card τ + 1) * (m + 2))) (Nat.le_add_of_sub_le (le_max_left _ _)) (le_max_right _ _)
    show HasLogJacobianValuationBound D₂ O (m + 2) g (ht (algebraMap Ω L ∘ b) O ^ max (c - 1) ((Fintype.card τ + 1) * (m + 2)))
    generalize max (c - 1) ((Fintype.card τ + 1) * (m + 2)) = e at nm ⊢
    generalize ht (algebraMap Ω L ∘ b) O = h at aG aH h1 hβ ⊢
    have hValPow : O.valuation (β ^ e) = h ^ e := by rw [map_pow, hβ]
    refine splitting_map (val O relativeDimGain (m + 1) (β ^ e) (pow_ne_zero _ hBetaInt) ?_ g hg) rfl hValPow.le
    rw [hValPow]
    rcases h1.eq_or_lt with rfl | u
    · exact .inr ⟨fun g x => splitting_map (aG x) (by ring) (by simp), fun g x => splitting_map (aH x) (by ring) (by simp)⟩
    · refine .inl ⟨_, ?_, fun g x => splitting_map (aG x) (by ring) le_rfl⟩
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact pow_lt_pow_right₀ u nm
  · unfold DerivationHeights.ModPReduction.Good at hMPrimeSpec
    filter_upwards [eventually_corresponds_all_pairs Ω R L hW, hom ι hW, cr, hAux, eventually_reduce_prodMap ι hW hKFG3, eventually_span_reduce_comm Ω hW hKFG2, hMPrimeSpec, (eventually_ge_atTop (1 + (m + 2) * (N + i))).filter_mono (inf_le_left : primesAtTop ≤ atTop)]
      with p o hm cr hAux hBaseEq10 hSpanEq36 hgMem8 ge _ C j J hC hp hIndexJ F lF F' hFPrime on sp _ T hT
    obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show N + i ≤ j from Nat.le_of_mul_le_mul_left (show (m + 2) * (N + i) ≤ (m + 2) * j by omega) (Nat.succ_pos _))
    obtain ⟨ι', h, h'⟩ := hm
    obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
    have := slotDegree (W Qbar p) (W Ω p) (W L p)
    obtain rfl : T = pm ι' F' := hT.trans (span_reduced_prod_eq_prodMap h h' hFPrime)
    have hp' : p = (m + 2) * j + (1 + (m + 2) * (N + i)) := hp.trans (by ring)
    obtain ⟨M₀, l₀, e₀⟩ : ∃ M₀ ≤ residueImageSpan (W Qbar p) (W L p) M, span (upperThreshold (W Ω p)) (M₀ : Set (upperThreshold (W L p))) = pm ι' F :=
      ⟨(pm ι' F).restrictScalars _ ⊓ residueImageSpan _ _ M, inf_le_right, le_antisymm (span_le.2 fun _ a => a.1)
        ((sp (pm ι' F) (span_reduced_prod_eq_prodMap h h' lF).symm).trans (span_mono fun a x => ⟨x.1, subset_span x.2⟩))⟩
    have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (M₀ ^ (J - i) * residueImageSpan _ _ 𝒦) on.2 (by rw [span_pow_mul_of_tower, e₀, hSpanEq36, hSpanK, hBaseEq10 ι' h, prodMap_pow_mul])
    refine e1.ge.trans (span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), hgMem8 C' hC' j _ (Finset.mem_singleton_self _) hp' g
      ((hAux j J hp' hIndexJ).ge (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' l₀ _) le_rfl) hg))⟩
end
theorem assemble_reduction_bound (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (pow : UniformBounds2.GenericCompositumExists) (cartier_span_product_statement : UniformBounds2.CartierProductCompatibility) (lim : UniformBounds2.ExistsGrowthSubmodule) : UniformBounds2.ReductionSpanPropagation := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D hBaseInput tb coordForm interp _ W hW I _ _ L _ _ _ _ ι tensorPow V M hSpanLe17 hMFG2
  have := charZero_of_algebra Qbar Ω
  obtain ⟨fL, -, -, hFinite, -⟩ := pow.2 Ω R coordForm.fg interp L I ι tensorPow
  have hFinGen := FinitelyGeneratedExtension.trans hBaseInput coordForm.fg
  replace fL := FinitelyGeneratedExtension.trans hBaseInput fL
  have := hFlatRep hBaseInput
  have := hFlatRep hFinGen
  have := hFlatRep fL
  obtain ⟨⟨D₀, f₀, -⟩, -⟩ := hDualDerivations Qbar Ω hBaseInput τ t tb
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := hDualDerivations Qbar R hFinGen _ _ (isTranscendenceBasis_sum_elim tb coordForm.tb)
  obtain ⟨⟨D₂, f₂, un⟩, -⟩ := hDualDerivations Qbar L fL _ (Z t y ι) (isTranscendenceBasis_sum_elim tb (hFinite κ y coordForm.tb))
  refine ⟨fun E lE hE => ?_, fun m hm N ρ c l b K 𝒦 hb hBlockSum2 hK hM => ?_⟩
  · obtain ⟨s, rfl⟩ := hMFG2
    rw [span_span_of_tower] at hE
    filter_upwards [hom ι hW, eventually_reduce_prodMap ι hW (hSpanLe17.of_le lE), (reductionAxioms_holds W hW Ω L).2.2.1 s s.finite_toSet] with p hm hReduceEq5 bs _ _ T hT
    obtain ⟨ι', h, h'⟩ := hm
    obtain rfl : T = span _ (residueImage2 (W L p) '' s) := hT.trans ((span_reduced_prod_eq_prodMap h h' (show residueImageSpan _ _ E ≤ residueImageSpan _ _ V from span_mono (image_mono lE))).trans
      ((hReduceEq5 ι' h).symm.trans ((congrArg _ hE.symm).trans bs.1)))
    exact span_mono fun a x => ⟨subset_span x, image_mono subset_span x⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m from hm)
    have le := fun i : Fin (ρ + 1) => Nat.lt_succ_iff.1 i.2
    choose c' hc using fun i : Fin (ρ + 1) => (hK i (le i)).2.2.2
    unfold FrobeniusFiltrationStable consistentBlockSum at hBlockSum2
    choose M' a1 a2 a3 using fun i : Fin (ρ + 1) => one2 cartier_span_product_statement lim hW f₀ f₁ f₂ un hSpanLe17 (hK i (le i)).1 hMFG2 (hK i (le i)).2.1 (m := m) (N := N) (i := i) hb
      (by
        unfold consistentBlockSum
        filter_upwards [hBlockSum2] with p h _ C j J x y z using h C j J x y z i (le i)) (hK i (le i)).2.2.1 (hc i) hM
    refine ⟨⨆ i, M' i, fg_iSup _ a1, fun g hg => ?_, ?_⟩
    · have : ⨆ i, M' i ≤ growthSpace Qbar (m + 2) t y ι (max (c - 1) ((Fintype.card τ + 1) * (m + 2))) b ⊓ (pm ι V).restrictScalars Qbar :=
        iSup_le fun i g x => ⟨mem_growthSpace_iff.2 (a2 i g x).1, (a2 i g x).2⟩
      exact ⟨mem_growthSpace_iff.1 (this hg).1, (this hg).2⟩
    · unfold consistentBlockSum at a3 ⊢
      filter_upwards [eventually_all.2 a3] with p h _ C j J x y z i hi F lF F' hFPrime on sp _ T hT
      exact (h ⟨i, Nat.lt_succ_of_le hi⟩ C j J x y z F lF F' hFPrime on sp T hT).trans (span_mono fun a u => ⟨u.1, u.2.imp fun _ v => ⟨mem_iSup_of_mem _ v.1, v.2⟩⟩)
end UniformBounds2.FiberPowerReductionProof
