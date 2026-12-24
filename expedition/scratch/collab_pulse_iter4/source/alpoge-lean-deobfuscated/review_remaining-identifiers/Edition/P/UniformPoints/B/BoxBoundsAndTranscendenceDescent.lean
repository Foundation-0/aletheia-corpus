/- Reading edition
Uses box estimates to decrease transcendence degree while controlling the derivation
bound, then derives a computable uniform bound by induction.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.AdditionalResults.P.PowerSeriesBoxBoundAssembly
import P.AdditionalResults.U.UniformGenerationByDimensionInduction
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.BoxDescent
open UniformBounds2
section
open IntermediateField Submodule Set Filter Module MvPowerSeries UniformBounds2.GeneralTypeDescentAndProducts
def IntermediateFieldBoxBound (n₀ c : ℕ) : Prop := ForAllFieldExtensions fun k K _ _ _ => FinitelyGeneratedExtension k K → FinitenessOverClosure k K → ∀ n ≤ n₀, Algebra.trdeg k K = (n : ℕ) → ∀ (U B : Submodule k K) b i, U.FG → B.FG → B ≠ ⊥ → RatiosGenerate k (B : Set K) →
  0 < b → 0 < i → b ^ n < finrank k U → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ FinitenessOverClosure F K ∧ ∃ j > 0, ∃ N, Box k F (((U ^ i * B) ^ j :) : Set K) N ∧ b * i * j ≤ c * N
theorem box_descent_bound (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hTaylorExpansion : UniformBounds2.TaylorExpansionProperties) (polynomialGrowth_proof : UniformBounds2.PowerDimensionGrowth) (zeta_zeros_proof : UniformBounds2.ZetaTheory) (ord : UniformBounds2.VanishingOrderBounds) (hVanishingDescent : UniformBounds2.HighOrderVanishingDescent) (vanishing_series_generate_ideal_proof : UniformBounds2.VanishingSeriesGenerateIdeal) (cn : UniformBounds2.FilteredOrderCountingBound) (n₀ : ℕ) : IntermediateFieldBoxBound n₀ (2 ^ n₀ * (3 * n₀ * (2 * growthConstant n₀))) := by
  intro k K _ _ _ _ f interp n hn hTotalDegLe U B b i fU overlapChart hLogHouseBound gridBound base_specialization i0 hb
  obtain ⟨n', t, ht, e⟩ := exists_transcendenceBasis_fin2 f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans hTotalDegLe)
  obtain ⟨D, hD, -⟩ := (hDualDerivations k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (hTaylorExpansion.1 k K f _ t D hD).1
  obtain ⟨s, ms, s0, hsProp⟩ := (ord k K interp _ t D τ U ty fU).1 b hb
  obtain ⟨β, hBetaMem, hBetaNeZero⟩ := B.exists_mem_ne_zero_of_ne_bot hLogHouseBound
  have hUPowNeBot : U ^ i ≠ ⊥ := pow_ne_zero i fun z : U = ⊥ => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  have hUPowMulNeBot : U ^ i * B ≠ ⊥ := mul_ne_zero hUPowNeBot hLogHouseBound
  have hFg := (fU.pow i).mul overlapChart
  obtain ⟨j, hcNe7, a, ha, cp, hs⟩ := (ord k K interp _ t D τ _ ty hFg).2.2 (b * i) (Nat.mul_pos base_specialization i0) (2 ^ n') (by positivity) ⟨s ^ i * C β, mul_mem_coefficientSpace4 (pow_mem_coefficientSpace ms i) (C_mem_coefficientSpace hBetaMem),
    mul_ne_zero (pow_ne_zero i s0) fun z => hBetaNeZero (by simpa using congrArg constantCoeff z), by
      refine le_trans ?_ (((le_order_pow i).trans le_self_add).trans le_order_mul)
      rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul]
      exact nsmul_le_nsmul_right hsProp i⟩
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.mul_pos base_specialization i0) hcNe7).trans_le ha)
  obtain ⟨F, hFProp, hFSpec, hF⟩ := hVanishingDescent k K interp _ t D τ _ ty (hFg.pow j) a a0 hs
  have hFinType : FinitelyGeneratedExtension k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.IntermediateFieldTheory.fg_of_le_of_fg le_top f))
  obtain ⟨q, t', ht', e'⟩ := exists_transcendenceBasis_fin2 hFinType
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact hFProp (bot_unique fun x m => interp x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (hDualDerivations k F hFinType _ t' ht').1
  obtain ⟨τ', ty'⟩ := (hTaylorExpansion.1 k F hFinType _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n₀ := ((trdeg_add_eq k F).trans hTotalDegLe).le.trans (Nat.cast_le.2 hn)
  obtain ⟨j', p', N, box_descent_bound, l⟩ := low polynomialGrowth_proof zeta_zeros_proof vanishing_series_generate_ideal_proof cn f interp ty' hn (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (hFg.pow j) (pow_ne_zero j hUPowMulNeBot)
    (ratios_generate_pow hUPowMulNeBot (ratios_generate_mul hUPowNeBot gridBound) hcNe7) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, hFProp, hFSpec, j * j', Nat.mul_pos hcNe7 p', N, by rwa [pow_mul], ?_⟩
  calc b * i * (j * j') = b * i * j * j' := by ring
    _ ≤ 2 ^ n' * a * j' := Nat.mul_le_mul_right _ ha
    _ = 2 ^ n' * (a * j') := by ring
    _ ≤ 2 ^ n₀ * (3 * n₀ * (2 * growthConstant n₀) * N) := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hn) l
    _ = _ := by ring
end
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set Filter Module UniformBounds2.BoxDimensionInduction
open Fintype (card)
open Coordinates4 (Qbar)
theorem exists_lower_trdeg_of_box_bound (sum_option_split : UniformBounds2.BoxStabilityProperties) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) {n c : ℕ} (hc : IntermediateFieldBoxBound n c) : ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), TranscendenceBasisWithDualDerivations z D → GeneralType2 k K → FinitenessOverClosure F K → ∀ d μ : ℕ, d ≤ n →
    Algebra.trdeg F K = d → HasBoxAtLevel F D μ → HasLargeGrowth F D d μ →
      ∃ E : IntermediateField F K, FinitenessOverClosure E K ∧ (∃ d' < d, Algebra.trdeg E K = (d' : ℕ)) ∧ HasBoxAtLevel E D (μ + (μ + 1) * c) := by
  rintro k F K σ _ _ _ _ _ _ _ _ _ _ z D f gt g d μ down2 e ⟨w, baseIndicator, N, hNormBounds, hNVal, B⟩ ⟨m, b, base_specialization, hMinWeight, L⟩
  have := charZero_of_algebra k F
  have R := derivation_space_properties_proof k K f.fg σ z D f
  obtain ⟨i, i0, ne, ge⟩ := (R 0).2.2.2.2.2 gt
  have fg : ∀ m, (span F (inWidth D m : Set K)).FG := fun m => by
    obtain ⟨S, h⟩ := (R m).1
    exact ⟨S, by rw [← h, span_span_of_tower]⟩
  obtain ⟨E, hESpec, hEmbed8, j, hcNe7, M, B', l⟩ := hc F K (FinitelyGeneratedExtension.top F f.fg) g d down2 e _ _ b i (fg m) (fg i)
    (fun h => ne (eq_bot_iff.2 fun x hx => (span_eq_bot.1 h x hx :))) (ratio_generation_mono ge subset_span) base_specialization i0 L
  have M0 : 0 < M := Nat.pos_of_ne_zero (by
    rintro rfl
    have := Nat.mul_pos (Nat.mul_pos base_specialization i0) hcNe7
    omega)
  refine ⟨E, hEmbed8, drop g E hESpec e, M * w + N * (j * (i * m + i)), by positivity, M * N, by positivity, ?_, ?_⟩
  · have a : m + 1 ≤ (μ + 1) * b := by nlinarith
    calc _ = M * w + N * (i * j * (m + 1)) := by ring
      _ ≤ M * (μ * N) + N * (i * j * ((μ + 1) * b)) := by gcongr
      _ = M * (μ * N) + N * ((μ + 1) * (b * i * j)) := by ring
      _ ≤ M * (μ * N) + N * ((μ + 1) * (c * M)) := by gcongr
      _ = _ := by ring
  · have p := ((sum_option_split k F K (inWidth D w) N).2 B).1 M (M * N) le_rfl
    have q := ((sum_option_split F E K _ M).2 B').1 N (M * N) (mul_comm _ _).le
    have r := ((sum_option_split k F K (inWidth D (M * w)) (M * N)).2 (box_mono p (graded_piece_pow_le _ _))).2.2 E (inWidth D (N * (j * (i * m + i))))
      (box_mono q (pow_le_span_cubicResidual (pow_le_span_cubicResidual ((mul_le_mul' (pow_le_span_cubicResidual le_rfl i) le_rfl).trans (span_cubicResidual_mul_le _ _)) j) N))
    exact box_mono r ((R _).2.1 _)
theorem exists_bounded_level_of_trdeg_lt (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (sum_option_split : UniformBounds2.BoxStabilityProperties) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (tow : UniformBounds2.box_gives_logT_and_growth) {n m c a : ℕ} (hc : IntermediateFieldBoxBound n c) (ha : a = 1 + 2 * c) (m0 : 0 < m) (h : ∀ d < n, H d m) (s : ℕ) :
    ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Algebra Qbar k] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), FinitelyGeneratedExtension Qbar k → TranscendenceBasisWithDualDerivations z D → FinitenessOverClosure k K → GeneralType2 k K →
    FinitenessOverClosure F K → ∀ d < s, d ≤ n → Algebra.trdeg F K = (d : ℕ) → ∀ μ > 0, HasBoxAtLevel F D μ → HasLargeGrowth F D d μ →
      ∃ l > 0, l ≤ (2 * a + 2 + ((2 * a + 2) * m * n + 1 + a)) ^ s * μ ∧ HasNonzeroTaggedElement k K l := by
  induction s with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d p => absurd p d.not_lt_zero
  | succ s hC =>
    intro k F K σ _ _ _ _ _ _ _ _ _ _ _ z D q f hfSpec gt g d hdPos down2 e μ hMuPos2 B L
    obtain ⟨E, hEmbed8, ⟨d', hdPrime, e'⟩, B'⟩ := exists_lower_trdeg_of_box_bound sum_option_split derivation_space_properties_proof hc k F K σ z D f gt g d μ down2 e B L
    haveI : IsScalarTower k E K := .of_algebraMap_eq fun _ => rfl
    replace B' : HasBoxAtLevel E D (a * μ) := B'.mono (by subst ha; nlinarith)
    have p : 2 * (a * μ) + 2 ≤ (2 * a + 2) * μ := by nlinarith
    rcases tagged_or_growth_step sub sum_option_split tow q f hfSpec gt hEmbed8 m0 (h d' (by omega)) e' B' with r | r
    · exact ⟨_, by positivity, p.trans (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (Nat.le_self_pow s.succ_ne_zero _))), r⟩
    · obtain ⟨l, hlSpec, t, r⟩ := hC k E K σ z D q f hfSpec gt hEmbed8 d' (by omega) (by omega) e' (((2 * a + 2) * m * n + 1 + a) * μ) (by positivity)
        (B'.mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) (r.mono (by
          have : d' ≤ n := by omega
          have y : 1 ≤ μ + a * μ := lt_of_lt_of_le hMuPos2 (Nat.le_add_right _ _)
          exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right m p) this) y).trans_eq (by ring)))
      exact ⟨l, hlSpec, t.trans (by rw [← mul_assoc, Nat.pow_succ]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))), r⟩
theorem exists_primrec_box_bound (cp : SmoothHypersurfaces2.Vojta.ArithmeticComputability2) : ∃ a : ℕ → ℕ, Primrec a ∧ ∀ n, a n = 1 + 2 * (2 ^ n * (3 * n * (2 * GeneralTypeDescentAndProducts.growthConstant n))) := by
  have ad := fun f g a b => ((cp f g).1 a b).1
  have mu := fun f g a b => ((cp f g).1 a b).2.1
  have hCompPrimrec := fun f g a b => ((cp f g).1 a b).2.2.1
  have k : Primrec GeneralTypeDescentAndProducts.growthConstant := mu _ _ (mu _ _ ((cp id id).1 .id .id).2.2.2 (mu _ _ (.const 2) (hCompPrimrec _ _ (.const 3) .id)))
    (hCompPrimrec _ _ (ad _ _ (mu _ _ (mu _ _ (.const 2) (hCompPrimrec _ _ (.const 2) .id)) (.const 3)) (.const 1)) .id)
  exact ⟨_, ad _ _ (.const 1) (mu _ _ (.const 2) (mu _ _ (hCompPrimrec _ _ (.const 2) .id) (mu _ _ (mu _ _ (.const 3) .id) (mu _ _ (.const 2) k)))), fun _ => rfl⟩
theorem computable_bound_of_box_estimates (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hTaylorExpansion : UniformBounds2.TaylorExpansionProperties) (polynomialGrowth_proof : UniformBounds2.PowerDimensionGrowth) (zeta_zeros_proof : UniformBounds2.ZetaTheory) (ord : UniformBounds2.VanishingOrderBounds) (hVanishingDescent : UniformBounds2.HighOrderVanishingDescent) (vanishing_series_generate_ideal_proof : UniformBounds2.VanishingSeriesGenerateIdeal) (cn : UniformBounds2.FilteredOrderCountingBound) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (sum_option_split : UniformBounds2.BoxStabilityProperties) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties)
    (tow : UniformBounds2.box_gives_logT_and_growth) (cp : SmoothHypersurfaces2.Vojta.ArithmeticComputability2) : UniformPoints2.computableLevelFromGrowth := by
  obtain ⟨a, pa, ha⟩ := exists_primrec_box_bound cp
  have q : Primrec fun p : ℕ × ℕ => a p.1 := pa.comp .fst
  have x : Primrec fun p : ℕ × ℕ => 2 * a p.1 + 2 := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) q) (.const 2)
  refine ⟨fun n m => (2 * a n + 2 + ((2 * a n + 2) * m * n + 1 + a n)) ^ (n + 1), ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.nat_add.comp x (Primrec.nat_add.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp x .snd) .fst)) q)) (Primrec.succ.comp .fst)).to_comp, ?_⟩
  intro n m m0 h k K _ _ _ _ fg σ _ _ z D f _ hfSpec2 g gt cd μ hMuPos2 w b base_specialization l r
  obtain ⟨i, i0, ne, -⟩ := (derivation_space_properties_proof k K fg σ z D f 0).2.2.2.2.2 gt
  exact exists_bounded_level_of_trdeg_lt sub sum_option_split derivation_space_properties_proof tow (box_descent_bound hDualDerivations hTaylorExpansion polynomialGrowth_proof zeta_zeros_proof ord hVanishingDescent vanishing_series_generate_ideal_proof cn n) (ha n) m0 h (n + 1) k k K σ z D hfSpec2 f g gt g n n.lt_succ_self le_rfl
    (f.tb.cardinalMk_eq_trdeg.symm.trans ((Cardinal.mk_fintype σ).trans (congrArg _ cd))) μ hMuPos2 ⟨i, i0, i, i0, Nat.le_mul_of_pos_left _ hMuPos2, (sum_option_split k k K _ i).1 ne⟩
    ⟨w, b, base_specialization, l, by rwa [growthRate, span_eq]⟩
end UniformPoints2.BoxDescent
