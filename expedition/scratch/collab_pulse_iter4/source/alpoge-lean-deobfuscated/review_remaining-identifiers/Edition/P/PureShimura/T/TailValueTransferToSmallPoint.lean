/- Reading edition
Transfers a weighted norm value at a point of a fixed locus to a nearby small-height
point, losing only a polynomial factor raised to the weight.
-/

import P.PureShimura.G.GenericPairTransportAssembly
import P.PureShimura.E.ExplicitSizeCostBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.E
open Matrix Complex PureShimura2.L Metric Finset
open W (isIrreducibleDatum boundedIntegralGeneratorData realSquareMatrix IsReduced2 isLieEmbeddingWithBasepoint IsTrivialOn norm2)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram tensor2)
theorem tail_value_transfer_to_small_point (tr : HasPairedFlagTransfer) (hBound106 : ModelDimensionFormula) (gp : QuadraticFieldExtensionBound) (successiveMinimum : HeightFiniteness) (center2 : PureShimuraBounds2.TorusRealizesGoodSet.isotropicDecay) (D₁ D : Datum2) {t P : SquareMatrix D₁.n ℝ} {R c c₃ X Z k : ℕ} {μ : ℝ} {g f}
    (hI : IsAdmissible14 D₁ t D₁.y₀) (hP : PureShimuraBounds2.TorusRealizesGoodSet.IsAdStable D₁ P) (ir : PureShimuraBounds2.TorusRealizesGoodSet.scaledIdealSubmodule R D₁ D₁.y₀ t P) (hNormHeight2 : PureShimuraBounds2.TorusRealizesGoodSet.SourceSlot R D₁.n) (hMuLeR : μ ≤ R)
    (hμ : PureShimuraBounds2.TorusRealizesGoodSet.ReducedBasisWithStableMinima μ D.n) (hcLeR : c₃ ≤ R) (matrixCentralizer : PureShimuraBounds2.TorusRealizesGoodSet.ConsistentWithZero c₃ D X) (thetaAtLevel : PureShimuraBounds2.TorusRealizesGoodSet.X 4 R ≤ c) (hDValid : isIrreducibleDatum D) (hRankData : isLieEmbeddingWithBasepoint D₁ D g)
    (w : ∀ ω : SquareMatrix D.n ℝ, ω * g = g * P → ω ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D)) (hK6 : 0 < k) (hf : D₁.IsHolomorphicAtIdentity f)
    (b : ∀ y ∈ IsTrivialOn D₁ t, norm2 D₁ k f y ≤ 1) {x} (hxTrivialOn : x ∈ IsTrivialOn D₁ t) (exceptionRateNNReal : IsReduced2 D Z (g *ᵥ x)) :
    ∃ y ∈ IsTrivialOn D₁ t, IsReduced2 D ((X + 2) ^ c) (g *ᵥ y) ∧ norm2 D₁ k f x ≤ (X + Z + 2) ^ (c * k) * norm2 D₁ k f y := by
  obtain ⟨hRNonneg, nR, c₁, l1, c₂, hRoutingLower, -, hNuLeMax⟩ := id hNormHeight2
  obtain ⟨d, hdSpec, -, β, χ, ch⟩ := (hNuLeMax D₁ le_rfl).2 t _ hI
  obtain ⟨r, s, η, hRelZero, r1, s1, s2, hEta, hEtaBound, hHeightBound⟩ := center2 D₁ t P R c₂ d β χ hNormHeight2 hI hP ir hRoutingLower
    (hdSpec.trans (((Nat.div_le_self _ _).trans (rank_le_width _)).trans nR)) ch
  obtain ⟨P0, -, pc⟩ := hP
  have nu := fun D l x u y v => (hNuLeMax D l).1 x u y v
  have T1 : (1 : ℝ) ≤ 2 ^ c₁ := one_le_pow₀ one_le_two
  obtain ⟨s0, hs0Spec, a, C, ⟨u1, hUpper, hLowerAux, u4⟩, hC, hc⟩ := numerical_constants_bound hRNonneg (hRankData.2.1.ge.trans nR) l1 hcLeR s1 s2 hEta thetaAtLevel
  obtain ⟨K, K1, ha, lt⟩ := key_dichotomy successiveMinimum hμ s0 hs0Spec hEtaBound T1 u1 (hMuLeR.trans hUpper) hLowerAux u4
  have hm := sizeSum_le_pow successiveMinimum hμ (a := R) (hMuLeR.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)) s0
  rw [← pow_mul] at ha
  generalize D.n + (R + (R + 1) * D.n) * ⌈s⌉₊ = m at hm hc
  clear u1 hUpper hLowerAux u4 hNuLeMax hNormHeight2 ir center2 s1 hEta thetaAtLevel hμ hMuLeR
  generalize a * 13 = a at ha hc
  obtain ⟨-, S, hS, hSSpec⟩ := matrixCentralizer
  have hTwoLeXAddTwo : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have H1 : (1 : ℝ) ≤ (X + 2) ^ c₃ := one_le_pow₀ (by linarith)
  have hOneLeMul := one_le_mul_of_one_le_of_one_le (K1) H1
  have hTrFirst := (tr D₁ D g hRankData).1.1
  have pd := fun y (u : y ∈ IsTrivialOn D₁ t) => twistedForm_posDef D (hTrFirst u.1)
  let α := fun y => weightedMinimaSum s (K * (X + 2) ^ c₃) (D.twistedKillingForm (g *ᵥ y))
  have hAlphaGe : ∀ y ∈ IsTrivialOn D₁ t, 1 ≤ α y := fun y u => one_le_sizeSum successiveMinimum (pd y u) hOneLeMul
  have hKillingPSD : ∀ x ∈ D.X, ∀ y ∈ D.X, domainSeparation D y x ≤ 1 → ((2 ^ c₁ : ℝ) • D.twistedKillingForm y - D.twistedKillingForm x).PosSemidef := fun x u y v l =>
    .of_dotProduct_mulVec_nonneg (((twistedForm_posDef D v).smul (by positivity : (0 : ℝ) < 2 ^ c₁)).1.sub (twistedForm_posDef D u).1)
      fun z => by
        rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
        exact ((nu D hRankData.2.1.ge x u y v).2.2.2.1 z).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (by linarith [Real.sqrt_le_one.2 l]) _) (domainPair_nonneg D v z))
  have ms : ∀ (p : Fin d × Fin 4) (ζ : ℂ), ‖ζ‖ = r → Pi.single p.1 (I ^ p.2.1 * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun p ζ e => by
    rwa [mem_ball_zero_iff, Pi.norm_single, norm_mul, norm_pow, norm_I, e, one_pow, one_mul]
  have hDerivBound : ∀ D' g, isLieEmbeddingWithBasepoint D₁ D' g → ∀ a ∈ ball 0 1, domainSeparation D' (g *ᵥ D₁.y₀) (g *ᵥ χ a) ≤ 1 ∧ domainSeparation D' (g *ᵥ χ a) (g *ᵥ D₁.y₀) ≤ 1 :=
    fun D' g hRankData a u => by
      have l : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 u).le
      rw [domainSeparation, domainSeparation, ← mulVec_sub, ← mulVec_sub, (tr _ _ g hRankData).2.1, (tr _ _ g hRankData).2.1, ← ch.jet_block_map_eq_top.1]
      exact ⟨((ch.pt 0 (mem_ball_self one_pos)).2.2 a u).2.trans (by rwa [zero_sub, norm_neg]),
        ((ch.pt a u).2.2 0 (mem_ball_self one_pos)).2.trans (by rwa [sub_zero])⟩
  have core : ∀ k f, D₁.IsHolomorphicAtIdentity f → (∀ y ∈ IsTrivialOn D₁ t, norm2 D₁ k f y ≤ 1) → 0 < norm2 D₁ k f x → ∃ y ∈ IsTrivialOn D₁ t, IsReduced2 D ((X + 2) ^ c) (g *ᵥ y) ∧
      norm2 D₁ k f x / α x ^ (C * (k + 1)) ≤ norm2 D₁ k f y / α y ^ (C * (k + 1)) := fun k f hf b p => by
    have n0 : ∀ y, 0 ≤ norm2 D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    refine exists_target_of_doubling_steps (Φ := fun y => norm2 D₁ k f y / α y ^ (C * (k + 1))) (fun y u => (div_le_self (n0 y) (one_le_pow₀ (hAlphaGe y u))).trans
      (b y u)) (fun y u hYV => ?_) hxTrivialOn (div_pos p (pow_pos (one_pos.trans_le (hAlphaGe x hxTrivialOn)) _))
    rcases (n0 y).eq_or_lt with z | z
    · exact ⟨y, u, by simp [← z]⟩
    obtain ⟨h, hLimit, hUnit, rfl, hBlock, hRest⟩ := sigma_equivariant gp hI pc u
    have hRelated : isLieEmbeddingWithBasepoint D₁ D (g * h) := ⟨(rank_mul_eq_left_of_isUnit_det h g ((isUnit_iff_isUnit_det _).1 hUnit)).trans hRankData.1, hRankData.2.1, fun x => by
      rw [Matrix.mul_assoc, hLimit.2.2.1, ← Matrix.mul_assoc, hRankData.2.2.1, mulVec_mulVec, Matrix.mul_assoc], mulVec_mulVec _ g h ▸ hTrFirst u.1⟩
    obtain ⟨g', i, i'⟩ := exists_inverse_of_square_rank hRankData.2.1 hRelated.1
    have w' := w (g * h * P * g') (by
      obtain ⟨h', e⟩ := hUnit.exists_right_inv
      rw [← Matrix.mul_one (_ * g), ← e, ← Matrix.mul_assoc, Matrix.mul_assoc _ g, Matrix.mul_assoc _ g', i', Matrix.mul_one,
        Matrix.mul_assoc g, ← hBlock, Matrix.mul_assoc, mul_assoc, e, mul_one])
    have fx := fun a v => hRest _ (ch.pt a v).1
    have hWeighted : ∀ x j (B : Matrix (Fin D.n) (Fin j) ℝ), hRelation3 (D₁.twistedKillingForm x) (g' * B) = hRelation3 (D.twistedKillingForm (g *ᵥ h *ᵥ x)) B := fun x j B => by
      rw [hRelation3, ← twisted_conj_eq hRelated i i', transport_gram_eq i, mulVec_mulVec, hRelation3]
    have key := fun (ι : Type) [Fintype ι] Q' q l => (lt _ _ ι Q' H1 (pd _ u) q l).resolve_left fun o => hYV ⟨hTrFirst u.1, fun v v0 =>
      (o v v0).trans (mul_le_mul_of_nonneg_right (by
        push_cast
        exact (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right (ha.trans (pow_le_pow_left₀ two_pos.le hTwoLeXAddTwo a))
          (by linarith)) _).trans (by rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)))
        (domainPair_nonneg D (hTrFirst u.1) _))⟩
    have c' := fun ζ e j B r l =>
      have o := scaleFilter (j := j) (B := B) hRelated i i' hDValid P0 pc w' hS (hTrFirst u.1) (fun ω o => hSSpec ω o _ (hTrFirst u.1))
        (fun v w => ((nu D hRankData.2.1.ge _ (hTrFirst u.1) _ (hTrFirst u.1)).2.2.2.2.2.2.2 v w).2) r l
      hHeightBound ζ e _ _ o.1 o.2.1 o.2.2.1 o.2.2.2
    have a0 := fun y u => one_pos.trans_le (hAlphaGe y u)
    have d0 : 0 < d := by_contra fun o => by
      have q := hKillingPSD _ (hTrFirst u.1) _ (hTrFirst u.1) (by simp [domainSeparation, hPolar])
      have := key Unit _ (fun _ => ⟨pd _ u, q, q⟩) fun j B r' l => absurd (c' r (by simp [hRelZero.le]) j B r' l).1 o
      simp only [univ_unique, sum_singleton, Fintype.card_unique, Nat.cast_one] at this
      nlinarith [mul_pos hs0Spec (a0 _ u)]
    have : Nonempty (Fin d) := ⟨⟨0, d0⟩⟩
    have hDiffOn : ∀ F, D₁.IsHolomorphicAtIdentity F → DifferentiableOn ℂ (fun a => F (h *ᵥ χ a)) (ball 0 1) := fun F o => by
      obtain ⟨φ, hLowerBound37, hUpperBound29⟩ := ((hBound106 D₁ _ hI.2.2.2).1 _).1 (((tr _ _ h hLimit).2.2.2.1 F).1 o)
      exact (hLowerBound37.comp β.differentiableOn fun a v => ⟨_, (ch.pt a v).1.1, (ch.pt a v).2.1⟩).congr fun a v =>
        (hUpperBound29 _ (ch.pt a v).1.1).trans (congrArg φ (ch.pt a v).2.1)
    have hGenProp := fun x v => ((hBound106 D₁ _ u.1).2.2.1 x v).2.1
    have ne := fun x v => normalized_norm_eq D₁ k f x _ (hGenProp x v) (norm_pos_iff.2 (hGenProp _ u.1))
    simp only [div_eq_mul_inv] at ne
    obtain ⟨ζ, e, l⟩ := auxiliary_comparison (((hDiffOn f hf).fun_mul ((hDiffOn _ (isHolomorphic_matrixPointMap D₁ (tensor2 D₁ (h *ᵥ D₁.y₀)))).fun_pow k)).mul_const
      ((√(blockMinGram D₁ (h *ᵥ D₁.y₀) ^ k) : ℝ) : ℂ)⁻¹) hRelZero r1
    obtain ⟨p, l'⟩ := exponent_arith_bound (w := (2⁻¹ ^ c₁) ^ k) (E := C * (k + 1)) (fun p => a0 _ (fx _ (ms p ζ e)))
      (fun p => n0 (h *ᵥ χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) (a0 _ u) z (key _ _ (fun p =>
        have o := hDerivBound D _ hRelated _ (ms p ζ e)
        ⟨pd _ (fx _ (ms p ζ e)), hKillingPSD _ (hTrFirst (fx _ (ms p ζ e)).1) _ (hTrFirst u.1) (by simpa only [mulVec_mulVec] using o.1),
          hKillingPSD _ (hTrFirst u.1) _ (hTrFirst (fx _ (ms p ζ e)).1) (by simpa only [mulVec_mulVec] using o.2)⟩) fun j B r' l => by
            have := (c' ζ e j B r' l).2
            simp only [hWeighted] at this
            refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (posDef_congr_of_rank (pd _ u) r').det_pos.le _))
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_comm (d : ℝ)]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by
        rw [ne _ u.1, show rho2 D₁ _ _ = 1 from (div_eq_one_iff_eq (pow_ne_zero 2 (norm_ne_zero_iff.2 (hGenProp _ u.1)))).2 (sq _).symm, one_pow,
          Real.sqrt_one, mul_one, mul_pow]
        rw [ch.jet_block_map_eq_top.1] at l
        refine (mul_le_mul_of_nonneg_left l (by positivity)).trans ?_
        rw [← card_univ, ← prod_const, ← prod_mul_distrib]
        refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
        have v := (fx _ (ms p ζ e)).1
        obtain ⟨hLowerBound37, -, hUpperBound29, -⟩ := nu D₁ le_rfl _ v _ u.1
        have hInvPowLe := (inv_pow (2 : ℝ) c₁).trans_le ((inv_le_iff_one_le_mul₀ (by positivity)).2 (hUpperBound29.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one (domainPair_nonneg D₁ u.1 _)) ((add_le_add le_rfl
            (hDerivBound _ h hLimit _ (ms p ζ e)).1).trans_eq one_add_one_eq_two) _) hLowerBound37.le)))
        rw [ne _ v, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (le_trans ?_ (pow_le_pow_left₀ (by positivity) hInvPowLe k))) (norm_nonneg _)
        exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))) two_ne_zero) (by
        rw [pow_mul, pow_succ, ← mul_assoc, ← mul_pow]
        refine lt_of_lt_of_le (by linarith) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_))
        rw [inv_pow, one_le_inv_mul₀ (by positivity)]
        linarith)
    exact ⟨_, fx _ (ms p ζ e), l'⟩
  have n0 : ∀ y, 0 ≤ norm2 D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  rcases (n0 x).eq_or_lt with z | z
  · obtain ⟨y, u, v, -⟩ := core 0 1 (((hBound106 D₁ _ hI.2.2.2).1 _).2 ⟨1, differentiableOn_const 1, fun _ _ => rfl⟩) (by simp [norm2])
      (by simp [norm2])
    exact ⟨y, u, v, z ▸ mul_nonneg (by positivity) (n0 y)⟩
  obtain ⟨y, u, v, l⟩ := core k f hf b z
  have hZNonneg := Z.cast_nonneg (α := ℝ)
  refine ⟨y, u, v, ((div_le_iff₀' (pow_pos (one_pos.trans_le (hAlphaGe x hxTrivialOn)) _)).1 (l.trans (div_le_self (n0 y)
    (one_le_pow₀ (hAlphaGe y u))))).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (zero_le_one.trans (hAlphaGe x hxTrivialOn))
      (hm _ Z (X + Z + 2) _ (pd x hxTrivialOn) hOneLeMul (by linarith) hZNonneg (by linarith) exceptionRateNNReal.2) _).trans ?_) (n0 y))⟩
  rw [← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by linarith) ((Nat.mul_le_mul_left _ (by omega : k + 1 ≤ 2 * k)).trans
    ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (by omega))))
theorem _root_.PureShimuraBounds2.TorusRealizesGoodSet.Approx4.auxNode : PureShimuraBounds2.TorusRealizesGoodSet.genericPairAssembly := fun tr hBound106 gp successiveMinimum center2 D y l P R c c' Y Z k m f hNormHeight2 hMuLeR hm hcLeR matrixCentralizer hDValid _ hI hP ir thetaAtLevel hK6 hf b x auxiliary_comparison exceptionRateNNReal => by
  have hy := hI.2.2.2
  have e := EntrywiseAnalyticAt.P.rebased_domain_eq hy
  have hRankData : isLieEmbeddingWithBasepoint (EntrywiseAnalyticAt.P.channelSide hy) D 1 := ⟨rank_one.trans (Fintype.card_fin _), rfl, fun x => by rw [one_mulVec, Matrix.one_mul, Matrix.mul_one],
    (one_mulVec y).symm ▸ hy⟩
  have fx : ∀ x, x ∈ IsTrivialOn (EntrywiseAnalyticAt.P.channelSide hy) l ↔ x ∈ IsTrivialOn D l := fun x => and_congr_left' (Set.ext_iff.1 e x)
  obtain ⟨-, -, -, hTrAux, j, -, hjSpec, hjBound, -⟩ := tr _ D 1 hRankData
  simp only [one_mulVec] at hTrAux hjBound
  have hSliceEq : ∀ x ∈ (EntrywiseAnalyticAt.P.channelSide hy).X, norm2 (EntrywiseAnalyticAt.P.channelSide hy) k (fun x => f x * (j x)⁻¹ ^ k) x = norm2 D k f x := fun x m => by
    have z : ‖j x‖ ≠ 0 := fun z => ((hBound106 _ x m).2.2.1 x m).2.1 ((hBound106 _ x m).2.1.trans (by rw [← (hjBound x m).1, z]; simp))
    rw [norm2, norm2, ← (hjBound x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, norm_inv, mul_assoc, ← mul_assoc (_ ^ k), ← mul_pow, inv_mul_cancel₀ z, one_pow, one_mul]
  obtain ⟨x', u, v, l⟩ := tail_value_transfer_to_small_point tr hBound106 gp successiveMinimum center2 (EntrywiseAnalyticAt.P.channelSide hy) D (Z := Z) ⟨⟨hI.1.1, fun x m => e.ge (hI.1.2 x (e.le m))⟩, hI.2.1, hI.2.2.1,
    e.ge hy⟩ hP ir hNormHeight2 hMuLeR hm hcLeR matrixCentralizer thetaAtLevel hDValid hRankData (fun ω o => A.mem_span_rational_commutant fun x => by
      rw [(Matrix.mul_one ω).symm.trans (o.trans (Matrix.one_mul P)), hP.2.2 x]) hK6 (ModularFunctionBounds.Std.isHolomorphic_mul_pow ((hTrAux f).1 hf) hjSpec.1 k)
    (fun x m => (hSliceEq x m.1).trans_le (b x ((fx x).1 m))) ((fx x).2 auxiliary_comparison) ((one_mulVec x).symm ▸ exceptionRateNNReal)
  exact ⟨x', (fx _).1 u, one_mulVec x' ▸ v, by rwa [hSliceEq _ u.1, hSliceEq _ (e.ge auxiliary_comparison.1)] at l⟩

end PureShimura2.SubdataAndModularForms.E
