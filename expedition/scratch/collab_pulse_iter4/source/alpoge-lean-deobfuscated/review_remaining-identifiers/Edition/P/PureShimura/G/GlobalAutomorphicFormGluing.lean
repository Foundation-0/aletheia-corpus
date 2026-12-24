/- Reading edition
Combines root-bound division for automorphic forms with graded restriction submodules of
compatible local families to prove global gluing of weight-k forms from involution loci.
-/

import P.PureShimura.G.GradedAutomorphicFunctionAlgebra
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.GradedRelations
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModularFunctionBounds.GaloisTransferData Siegel2.FrobeniusProjectiveFiltration MvPolynomial
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily IsTrivialOn norm2 FrameworkConditions domainComplexDimension Int IsNondegenerate2 HasBoundedRepresentative IsBoundedAlgebraic)
open EntrywiseAnalyticAt (domainActionMatrix blockMinGram ProjectiveThetaImageInvariance)
variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} {k : ℕ}

theorem mem_roots_map_of_eval_eq_zero {κ : Type} {R : Polynomial (MvPolynomial κ ℂ)} (m : R.Monic) {w : ℕ} (w0 : 0 < w) {x : κ → ℂ} {P : MvPolynomial κ ℂ} {t : ℂ}
    (h : (R.scaleRoots (P ^ w)).eval₂ (eval x) (t ^ w) = 0) :
    ‖t‖ ≤ (R.natDegree + 1) * (1 + ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖) * ‖eval x P‖ := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ_comm,
    Polynomial.coeff_scaleRoots_natDegree, m.leadingCoeff, map_one, one_mul] at h
  have s0 : 0 ≤ ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖ := by positivity
  have := W.estimates6.exists_root_of_pow_eq _ id _ _ ((1 + ∑ i ∈ Finset.range R.natDegree, ‖eval x (R.coeff i)‖) * ‖eval x P‖ ^ w) _ (by positivity)
    (fun i => Finset.mem_range.1) (fun i hi => by
      rw [Polynomial.coeff_scaleRoots, map_mul, map_pow, map_pow, norm_mul, norm_pow, norm_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (((Finset.single_le_sum (f := fun i => ‖eval x (R.coeff i)‖) (fun _ _ => norm_nonneg _) hi).trans
        (le_add_of_nonneg_left zero_le_one)).trans (le_self_pow₀ (by linarith) (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi))))
        (by positivity)) h
  rw [norm_pow, Finset.card_range, ← mul_assoc] at this
  refine le_of_pow_le_pow_left₀ w0.ne' (by positivity) (this.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) (by linarith)) w0.ne') (by positivity)
theorem inducedMap {ι : Type} (s : Finset ι) {a : ι → Vec2 D.n ℝ → ℂ} (h : ∀ i, a i ∈ D.polynomialGrowthFunctions) :
    ∃ (C : ℝ) (j : ℕ), ∀ y ∈ D.X, 1 + ∑ i ∈ s, ‖a i y‖ ≤ C * (1 + ‖y‖) ^ j := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, 0, by simp⟩
  | cons i s n ih =>
    obtain ⟨⟨C, j, p⟩, -, C', j', q⟩ := ih, h i
    have k : ∀ (C : ℝ) (y : Vec2 D.n ℝ) {i}, i ≤ j + j' → C * (1 + ‖y‖) ^ i ≤ |C| * (1 + ‖y‖) ^ (j + j') := fun C y i l =>
      mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (one_le_one_add_norm3 y) l) (by positivity) (abs_nonneg C)
    exact ⟨|C| + |C'|, j + j', fun y m => by
      rw [Finset.sum_cons, add_mul]
      linarith [p y m, q y m, k C y (Nat.le_add_right j j'), k C' y (Nat.le_add_left j' j)]⟩
theorem denominator_mul_inv_height_pow_le (hFinInput : HolomorphicDivision2) (cn : ProjectiveThetaImageInvariance) (c : FunctionalTranscendence.ThetaCoordinateChange D) (ir : D.IsAnalyticallyIrreducible D.X) (L : Γ ≤ D.level2 3) {κ : Type} {s : Vec2 D.n ℝ → κ → ℂ}
    (hs : ∀ i, (s · i) ∈ D.polynomialGrowthFunctions) {R : Polynomial (MvPolynomial κ ℂ)} (m : R.Monic) {w a : ℕ} (w0 : 0 < w) {P : MvPolynomial κ ℂ}
    {φ p : Vec2 D.n ℝ → ℂ} (f : coefficientSpace D Γ 1 (k + a) φ) (q : coefficientSpace D Γ 1 a p) (e : ∀ y ∈ D.X, p y = eval (s y) P) (p0 : ¬ ∀ y ∈ D.X, p y = 0)
    (h : ∀ y ∈ D.X, (R.scaleRoots (P ^ w)).eval₂ (eval (s y)) (φ y ^ w) = 0) : ∃ u, coefficientSpace D Γ 1 k u ∧ ∀ y ∈ D.X, φ y = u y * p y := by
  have cm := fun i => eval_mem_subalgebra2 (relMatrix D) hs (R.coeff i)
  obtain ⟨C, j, b⟩ := inducedMap (Finset.range R.natDegree) cm
  rw [mem_coefficientSpace_iff2] at f q
  obtain ⟨ψ, a1, a2⟩ := hFinInput _ c.Ω _ _ c.op.1 c.op.2.1.isPreconnected ((holomorphic_iff_chart c).1 f.1.1) ((holomorphic_iff_chart c).1 q.1.1)
    (by_contra fun z => p0 fun y m => by_contra fun n => z ⟨_, (c.bij.2 y m).1, by rwa [(c.bij.2 y m).2.1]⟩) fun v hWitness => by
      have := (c.hAnalytic2.1 v hWitness).continuousAt
      have t : ContinuousAt (fun v => C * (1 + ‖c.pt v‖) ^ j) v := by fun_prop
      refine ⟨(R.natDegree + 1) * (C * (1 + ‖c.pt v‖) ^ j + 1), ?_⟩
      filter_upwards [t.eventually (gt_mem_nhds (lt_add_one _)), c.op.1.mem_nhds hWitness] with x x1 scaled_C_zero_add_beta_le_C_zero_aux
      have hMem := (c.bij.1 x scaled_C_zero_add_beta_le_C_zero_aux).1
      rw [e _ hMem]
      exact (mem_roots_map_of_eval_eq_zero m w0 (h _ hMem)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((b _ hMem).trans x1.le)
        (by positivity)) (norm_nonneg _))
  obtain ⟨u, u1, hFactor⟩ : ∃ u, D.IsHolomorphicAtIdentity u ∧ ∀ y ∈ D.X, φ y = u y * p y := ⟨fun y => ψ (c.cd y), (holomorphic_iff_chart c).2 (a1.congr fun v hWitness =>
    congrArg ψ (c.bij.1 v hWitness).2), fun y m => by simpa only [(c.bij.2 y m).2.1] using a2 _ (c.bij.2 y m).1⟩
  have hp : ∀ n, D.IsHolomorphicAtIdentity (u ^ n) := fun n => n.rec (one_mem (relMatrix D)).1 fun n i => isHolomorphic_mul i u1
  have hMemCover2 : u ∈ D.polynomialGrowthFunctions := ⟨u1, (R.natDegree + 1) * C, j, fun y x => by
    have := (ir p _ q.1.1 (holomorphic_sum (fun i => isHolomorphic_mul (cm i).1 (hp (w * i))) (Finset.range (R.natDegree + 1))) fun y x => by
      have := h y x
      rw [hFactor y x, mul_pow, mul_comm, e y x, ← map_pow, Polynomial.scaleRoots_eval₂_mul, map_pow, ← e y x,
        Polynomial.eval₂_eq_sum_range] at this
      simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]
      exact mul_eq_zero.2 ((mul_eq_zero.1 this).imp_left fun z => eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero z))).resolve_left p0 y x
    have := mem_roots_map_of_eval_eq_zero (P := 1) (t := u y) (x := s y) m w0 (by
      rw [one_pow, Polynomial.scaleRoots_one, Polynomial.eval₂_eq_sum_range]
      simpa only [Pi.mul_apply, Pi.pow_apply, pow_mul] using this)
    rw [map_one, norm_one, mul_one] at this
    exact this.trans (mul_assoc _ C _ ▸ mul_le_mul_of_nonneg_left (b y x) (by positivity))⟩
  refine ⟨u, mem_coefficientSpace_iff2.2 ⟨hMemCover2, fun γ g y x => sub_eq_zero.1 ((ir p _ q.1.1 ((relMatrix D).sub_mem (polyGrowth_comp_arithmeticAction c (isAut_unipotent_real (L g)) hMemCover2)
    ((relMatrix D).mul_mem ((relMatrix D).pow_mem (matrixPointMap_mem_polyGrowth cn (domainActionMatrix D γ)) k) hMemCover2)).1 fun y x => ?_).resolve_left p0 y x)⟩, hFactor⟩
  have := f.2 γ g y x
  rw [hFactor y x, hFactor _ (arithmeticAction_mem_of_terms (isAut_unipotent_real (L g)) x), q.2 γ g y x] at this
  refine mul_left_cancel₀ (pow_ne_zero a (finite_coord_valuations_below_one cn (isAut_unipotent_real (L g)) x).1) ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  linear_combination this
section
variable (D Γ) (y₀ : Vec2 D.n ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) (η : ℝ) (B T : ℕ)
abbrev RationalPeriodMap := {p : Fin 2 × SquareMatrix D.n ℚ × Vec2 D.n ℝ // HasCompatibleGaloisLift D B (t p.1) p.2.1 ∧ p.2.2 ∈ IsTrivialOn D (realSquareMatrix p.2.1)}
def progression2 (f : QuasiperiodicLift D) : RationalPeriodMap D t B → ℂ := fun p => f p.1.1 p.1.2.1 p.1.2.2
def evalAtPoints : analyticSubalgebra D →ₐ[ℂ] RationalPeriodMap D t B → ℂ := Pi.algHom ℂ _ fun p => eval_comp_aeval ⟨_, p.2.2.1⟩
def baseMultiplicity (k : ℕ) : Submodule ℂ (RationalPeriodMap D t B → ℂ) where
  carrier := progression2 D t B '' {f | ReducedPositionData D y₀ t η Γ B T k f}
  add_mem' := by
    rintro _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩
    exact ⟨f + g, ⟨fun i l m y x => ⟨asympMonotone_add (a.1 i l m y x).1 (b.1 i l m y x).1, fun γ h => (congrArg₂ (· + ·)
      ((a.1 i l m y x).2 γ h) ((b.1 i l m y x).2 γ h)).trans (mul_add _ _ _).symm⟩, fun l x p q =>
        congrArg₂ (· + ·) (a.2 l x p q) (b.2 l x p q)⟩, rfl⟩
  zero_mem' := ⟨0, ⟨fun _ _ _ _ _ => ⟨asympMonotone_zero, fun _ _ => (mul_zero _).symm⟩, fun _ _ _ _ => rfl⟩, rfl⟩
  smul_mem' := by
    rintro c _ ⟨f, a, rfl⟩
    exact ⟨c • f, ⟨fun i l m y x => ⟨asympMonotone_smul (a.1 i l m y x).1 c, fun γ h => (congrArg (c * ·)
      ((a.1 i l m y x).2 γ h)).trans (mul_left_comm _ _ _)⟩, fun l x p q => congrArg (c * ·) (a.2 l x p q)⟩, rfl⟩
variable {D Γ y₀ t η B T}
theorem mul_mem_localFormSubmodule {a b : ℕ} {x y : RationalPeriodMap D t B → ℂ} (p : x ∈ baseMultiplicity D Γ y₀ t η B T a) (q : y ∈ baseMultiplicity D Γ y₀ t η B T b) :
    x * y ∈ baseMultiplicity D Γ y₀ t η B T (a + b) := by
  obtain ⟨⟨f, a, rfl⟩, g, b, rfl⟩ := p, q
  exact ⟨f * g, ⟨fun i l m y x => ⟨asympMonotone_mul (a.1 i l m y x).1 (b.1 i l m y x).1, fun γ h => (congrArg₂ (· * ·)
    ((a.1 i l m y x).2 γ h) ((b.1 i l m y x).2 γ h)).trans (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)⟩, fun l x p q =>
      congrArg₂ (· * ·) (a.2 l x p q) (b.2 l x p q)⟩, rfl⟩
theorem restrict_mem_localFormSubmodule (L : Γ ≤ D.level2 3) {x : analyticSubalgebra D} (p : x ∈ automorphicSpace D Γ k) : evalAtPoints D t B x ∈ baseMultiplicity D Γ y₀ t η B T k := by
  obtain ⟨f, a, rfl⟩ := exists_mk_of_mem_weightSpace L p
  exact ⟨fun _ _ => f, ⟨fun _ l _ _ x => ⟨asympMonotone_of_one a.1 l, fun γ h => modular_transform_eq a h x.1⟩, fun _ _ _ _ => rfl⟩, rfl⟩
theorem component_mem_coefficientSpace {f : QuasiperiodicLift D} (h : ReducedPositionData D y₀ t η Γ B T k f) {i l} (m : HasCompatibleGaloisLift D B (t i) l) (n : (IsTrivialOn D (realSquareMatrix l)).Nonempty) : coefficientSpace D Γ l k (f i l) :=
  ⟨(h.1 i l m _ n.choose_spec).1, fun γ g e y x => by
    have := (h.1 i l m y x).2 γ g
    rwa [e, mul_assoc, (mul_inv_cast2 γ).1, mul_one] at this⟩
end

theorem exists_pow_eval_lower_bound (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (overflow_le_bucket_capacity : F.SpecialLieStructure) (hbMem : AdaptedValuationEstimates) (finite_cusp_cover_of_inputs : finiteCover) (fs : LinearProjectiveEmbedding) (hDim10 : coordinateDependenceTransfer) (growthBound_scale : boundedPointVanishingCriterion) (low : LargeWeightMultiplierExists) (hDimBound3 : linearRelationOfSpan)
    (hFinInput : HolomorphicDivision2) : ModularApproximation := fun η hEta D₀ y₀ t₀ C n => by
  obtain ⟨c₀, _, -, h0⟩ := hbMem D₀ y₀ t₀ C n
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := finite_cusp_cover_of_inputs n, hDim10 D₀ C.chartData2.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, ⟨c₄, _, -, h4⟩, hFiveBound, _, -, h5⟩ := growthBound_scale D₀ y₀ t₀ C n, low D₀ y₀ t₀ C n, hDimBound3 η hEta D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : encodedChartWitness fun W => n.factorial * (W ^ c₂ * W) * (5 * (W + 3) ^ c₁ * W ^ (c₄ + hFiveBound)) ^ n + 1 := by pb
  obtain ⟨a₂, p2⟩ : encodedChartWitness fun W => (W + 3) ^ c₁ * (n.factorial * (W ^ c₂ * W) * (2 * (W + 3) ^ c₁) ^ n * W ^ a₁) := by pb
  obtain ⟨a₃, hAThreeBound⟩ : encodedChartWitness fun W => hDegBound7 ((W + 3) ^ c₁) (W ^ (c₄ + hFiveBound)) (W ^ a₁) (W * W ^ a₂) +
    (W ^ a₂ + 1) * hDegBound7 ((W + 3) ^ c₁) (W ^ (c₄ + hFiveBound)) (W ^ a₁) W := by unfold hDegBound7; pb
  obtain ⟨a₄, hAFourBound⟩ : encodedChartWitness fun W => (W + 2 * W ^ a₃) ^ (c₃ + hFiveBound + 1) := by pb
  beta_reduce at p1 p2 hAThreeBound hAFourBound
  refine ⟨a₄ + hFiveBound, (), trivial, fun D ι X t s hn b E Γ Y B L k f hB hf => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have hSTwoLe : 2 ≤ S := by omega
  have hBoundPred := (hAFourBound S hSTwoLe).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a₄ hFiveBound))
  have hPowLeB : ∀ x c, x ≤ S + 2 * S ^ a₃ → c ≤ c₃ + hFiveBound + 1 → x ^ c ≤ B := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (hBoundPred.trans hB))
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  have ir := exists_torsion_mul_eval_ne_zero overflow_le_bucket_capacity D
  haveI := hermitianDomain2 ir
  obtain ⟨w, r, w0, hWidthBound, z, hOneLeZ2, hTopGram⟩ := h1 D X hn s b.2.2.2.2.1 3 three_pos dvd_rfl
  replace hWidthBound : w ≤ (S + 3) ^ c₁ := hWidthBound.trans (Nat.pow_le_pow_left (by omega) _)
  have G : ∃ (σ : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ) (h : ∀ i, coefficientSpace D Γ 1 w (σ · i)), GradedGenerationData (automorphicSpace D Γ) (fun i => mk (h i)) w (S ^ c₂ * S) := by
    obtain ⟨A, a1, a2⟩ := fs D 3 w r z three_pos dvd_rfl w0 hOneLeZ2 hTopGram
    refine ⟨fun x => A *ᵥ z x, fun i => mem_coefficientSpace_iff2.2 ⟨adjustedPlaceLogSum Finset.univ fun j => (relMatrix D).smul_mem (hOneLeZ2 j).1 (A i j), fun γ q y m => ?_⟩,
      hRelation3 L.1 w0 _ a1 (fun k f => a2 Γ Y k f L) fun k j f u v => (h2 D ι X Γ Y k j f s hn b L u v).trans (by gcongr <;> omega)⟩
    beta_reduce
    rw [show z (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ w • z y from funext fun j => (hOneLeZ2 j).2 γ (L.1 q) y m, mulVec_smul]; rfl
  obtain ⟨e, he⟩ := exists_domainDim_eq_succ s
  have en := he ▸ dimension_le.trans hn
  rw [he] at G
  obtain ⟨σ, hσ, G⟩ := G
  have hPowLeScaled : ∀ x c, x ≤ S → c ≤ c₄ + hFiveBound → x ^ c ≤ w * S ^ (c₄ + hFiveBound) := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (Nat.le_mul_of_pos_left _ w0))
  obtain ⟨u₀, ⟨u1, y₁, hy1Eq, y2⟩, -, hMemCover2⟩ := h4 D ι X t s hn b E B _ (hPowLeScaled _ _ (by omega) (by omega))
  replace u1 : coefficientSpace D Γ 1 _ u₀ := ⟨u1.1, fun γ g => u1.2 γ (L.1 g)⟩
  obtain ⟨𝓛, -, o⟩ := h0 D ι X t s hn b E Γ Y B L
  have H : GradedComparisonData (automorphicSpace D Γ) (baseMultiplicity D Γ (reindexRat ι y₀) t η B (B ^ (a₄ + hFiveBound))) (evalAtPoints D t B) (mk u1) (w * S ^ (c₄ + hFiveBound)) (S ^ a₃) := {
    mul := mul_mem_localFormSubmodule
    res := restrict_mem_localFormSubmodule L.1
    mem := ⟨mk_mem_automorphicSpace u1, fun z => y2 (congrArg (eval_comp_aeval ⟨y₁, hy1Eq⟩) z)⟩
    growthBound_scale := fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := exists_mk_of_mem_weightSpace L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L (hPowLeB _ _ (by omega) (by omega)) a
        (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2)
    hDimBound3 := fun j l g m i => by
      haveI := (G.dim (w * S ^ (c₄ + hFiveBound) + (w * S ^ (c₄ + hFiveBound) + j))).1
      obtain ⟨z, hOneLeZ2, -⟩ := exists_spanning_forms_of_basis L.1 (Module.finBasis ℂ (automorphicSpace D Γ (w * S ^ (c₄ + hFiveBound) + (w * S ^ (c₄ + hFiveBound) + j))))
      choose g' g1 g2 using m
      have hExistsScalar : ∀ x, ∃ (C : ℝ) (g'' : QuasiperiodicLift D), C ≠ 0 ∧ (ReducedPositionData D (reindexRat ι y₀) t η Γ B (B ^ hFiveBound) _ g'' ∧ normBoundedBy D t B _ g'' 1) ∧
          progression2 D t B g'' = (C : ℂ) • (evalAtPoints D t B (mk u1) * g x) := fun x => by
        choose! C hC using fun (p : Fin 2 × 𝓛) (m : HasCompatibleGaloisLift D B (t p.1) p.2) =>
          (hMemCover2 Γ Y j _ 0 _ _ L m (component_mem_coefficientSpace (g1 x) m (o _ _ m).1)).1
        obtain ⟨C', hC'⟩ := (Set.finite_range C).bddAbove
        have hCompat := projTorusParam_mul_left (g1 x) u1
        have C0 : 0 < |C'| + 1 := by positivity
        refine ⟨(|C'| + 1)⁻¹, _, (inv_pos.2 C0).ne', ⟨projTorusParam_antitone (projTorusParam_smul_sub hCompat coefficientSpace_zero ((|C'| + 1)⁻¹ : ℝ))
          (Nat.pow_le_pow_right (hPowLeB 1 0 (by omega) (by omega)) (by omega)), fun i l m y a => ?_⟩, by
            rw [← g2]; simp only [sub_zero]; rfl⟩
        obtain ⟨-, ⟨γ, v1, v2⟩, v3⟩ := o i l m
        rw [normFromZero_smul, sub_zero, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 C0).le, inv_mul_le_iff₀ C0,
          ← normFromZero_action_eq cn (L.1 v1) a.1 ((hCompat.1 i l m y a).2 γ v1)]
        linarith [hC (i, ⟨_, v2⟩) (v3 γ v1) _ (arithmeticAction_mem_conj_locus (L.1 v1) a), hC' ⟨(i, ⟨_, v2⟩), rfl⟩, le_abs_self C']
      choose C g'' b1 b2 first_index_card_le_two_pow_T using hExistsScalar
      obtain ⟨a, a0, a1⟩ := h5 D ι X t s hn b E Γ Y B L _ _ _ z g'' (by have := hPowLeScaled 1 0 (by omega) (by omega); omega)
        (hPowLeScaled _ _ (by omega) (by omega)) (hPowLeB _ _ (by omega) (by omega)) hOneLeZ2 b2
      refine a0 (funext fun x => (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 i (fun x => a x * C x) (funext fun p => ?_)
        x)).resolve_right (Complex.ofReal_ne_zero.2 (b1 x)))
      simp only [mul_smul, ← first_index_card_le_two_pow_T, Finset.sum_apply]
      exact a1 _ _ p.2.1 _ p.2.2 }
  have f1 : ∀ x y, 1 ≤ y → x ≤ y → x ^ (e + 1) ≤ y ^ n := fun x y u v => (Nat.pow_le_pow_left v _).trans (Nat.pow_le_pow_right u en)
  obtain ⟨K, P, φ, R, r1, r2, hImageEq, hEvalFour, hRAux, hGrowth, hCoordEq⟩ := exists_monic_scaled_relation G H (by positivity) (a := S ^ a₁) (lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))) (f1 _ _ (Nat.succ_le_of_lt (by positivity)) (by gcongr))) (p1 S hSTwoLe))
    ⟨f, hf, rfl⟩ rfl (le_trans (by
      have := (Nat.mul_le_mul hWidthBound (Nat.mul_le_mul_right (S ^ a₁) (Nat.mul_le_mul (Nat.mul_le_mul_right (S ^ c₂ * S)
        (Nat.factorial_le en)) (f1 (2 * w) _ (Nat.succ_le_of_lt (by positivity)) (Nat.mul_le_mul_left 2 hWidthBound))))).trans (p2 S hSTwoLe)
      have : k ≤ S := by omega
      unfold hDegBound7
      generalize w * (_ * S ^ a₁) = N at *
      gcongr) (hAThreeBound S hSTwoLe))
  obtain ⟨φ, f2, rfl⟩ := exists_mk_of_mem_weightSpace L.1 hEvalFour
  obtain ⟨p, hpMem, hPairEq⟩ := exists_mk_of_mem_weightSpace L.1 (G.ev r2)
  have p0 : mk hpMem ≠ 0 := fun z => hImageEq (G.ind _ _ r2 (hPairEq.trans z))
  obtain ⟨u, huMem, huSpec⟩ := denominator_mul_inv_height_pow_le hFinInput cn c ir L.1 (fun i => (mem_coefficientSpace_iff2.1 (hσ i)).1) hGrowth w0 f2 hpMem
    (fun y m => (congrArg (eval_comp_aeval ⟨y, m⟩) hPairEq).symm.trans (RingHom.congr_fun (evalAt_comp_aeval_mk hσ ⟨y, m⟩) P))
    (fun z => p0 (Subtype.ext (funext fun y => z y y.2))) fun y m => by
      have := congrArg (eval_comp_aeval ⟨y, m⟩).toRingHom hCoordEq
      rwa [Polynomial.hom_eval₂, evalAt_comp_aeval_mk, map_zero, map_pow] at this
  obtain ⟨v, hvMem, hvEq⟩ := exists_mk_of_mem_weightSpace L.1 (G.mul H.mem.1 (mk_mem_automorphicSpace hpMem))
  refine ⟨u, _, v, huMem, r1.trans ((show _ ≤ S + 2 * S ^ a₃ by omega).trans ((Nat.le_self_pow (by omega) _).trans hBoundPred)),
    ⟨hvMem, by_contra fun z => mul_ne_zero H.mem.2 p0 (hvEq.trans (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩)))⟩,
    fun i l m y a v0 => mul_left_cancel₀ v0 ?_⟩
  have hProdEq : u₀ y * p y = v y := congrArg (eval_comp_aeval ⟨y, a.1⟩) hvEq
  have hResidZero : u₀ y * (p y * f i l y - φ y) = 0 := congrFun (hPairEq ▸ hRAux) ⟨(i, l, y), m, a⟩
  rw [← hProdEq]
  linear_combination -hResidZero - u₀ y * huSpec y a.1
end PureShimura2.ModularFunctionBounds.GradedRelations
