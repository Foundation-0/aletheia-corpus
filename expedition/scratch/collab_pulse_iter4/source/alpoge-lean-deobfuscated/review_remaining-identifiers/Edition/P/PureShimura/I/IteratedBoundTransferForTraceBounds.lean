/- Reading edition
Propagates growth-function bounds through iterates for conjugated representations and flag
weights, and combines the bounded ingredient statements to prove positive trace bounds for
representations.
-/

import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.SpecialPoints.B.BoundedRepresentationStatements
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.PureShimura.F.FrameAssemblyAndMinusculeWeights
import P.PureShimura.P.PolynomialHeightBoundsForSubspaces

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.LieFrameReduction
open Matrix Complex Finset Lie
open W (reindexRat realSquareMatrix isIrreducibleDatum)
open SubdataAndModularForms (hMem8 complexRho Intertwining2 FixedLocusEmbedding HasNonscalarAdjointCommutant hasBoundedFullSymmetricFrame)
open LT.A (IsIntegralAutomorph weights_eq_of_agree weights_neg_of_conj)
variable {Φ Ψ : ℕ → ℕ} {startValue : ℕ}
theorem iteratedBound3 (g : PureShimuraBounds2.MonotoneWithAckermannLowerBound Φ) (R j k : ℕ) (h : j < k := by omega) : Φ (Φ^[j] R) ≤ Φ^[k] R :=
  (Function.iterate_succ_apply' Φ j R).ge.trans (PureShimuraBounds2.LatticeExpressionJoinBound.up g R _ _ h)
theorem abs_le_of_eq_or_succ {x n : ℤ} {a b : ℕ} (v : |x| ≤ a) (w : a + 1 ≤ b) (h : x = n ∨ x = n + 1) : |n| ≤ b := by
  rw [abs_le] at v ⊢
  omega
theorem ne_zero_of_mem {D : Datum2} (a : isIrreducibleDatum D) {J} (x : J ∈ D.X) : J ≠ 0 := fun z => a.1 (by
  obtain ⟨Y, -, -, e⟩ := (L.cayley_param_bijection _ _ J (connectedComponentIn_subset _ _ x)).2.2.2.2.2.1 _
    ((connectedComponentIn_eq x).le (mem_connectedComponentIn D.mem))
  rw [e, z, mulVec_zero])
theorem iterate_bounds_for_conjugated_rep (g : PureShimuraBounds2.MonotoneWithAckermannLowerBound Φ) {ι : Type} [Fintype ι] [DecidableEq ι] {D : Datum2} {E J m} {ρ : Vec2 D.n ℂ →ₗ[ℂ] weights5 ι} {K K' : weights5 ι}
    {β : Matrix ι (Fin m) ℂ} (h : PureShimuraBounds2.LatticeExpressionJoinBound.upperThreshold startValue E D J ρ) (b : PureShimuraBounds2.LatticeExpressionJoinBound.Condition startValue β) (k : PureShimuraBounds2.LatticeExpressionJoinBound.Condition startValue K) (k' : PureShimuraBounds2.LatticeExpressionJoinBound.Condition startValue K') (i) :
    PureShimuraBounds2.LatticeExpressionJoinBound.upperThreshold (Φ^[2] startValue) E D J (![ρ, powAct ρ K K'] i) ∧ PureShimuraBounds2.LatticeExpressionJoinBound.Condition (Φ^[2] startValue) (![β, K' * β] i) := by
  have l := PureShimuraBounds2.LatticeExpressionJoinBound.self_le_ground g
  have u := h.mono (PureShimuraBounds2.LatticeExpressionJoinBound.up g startValue 0 2)
  exact Fin.forall_fin_two (p := fun i => PureShimuraBounds2.LatticeExpressionJoinBound.upperThreshold (Φ^[2] startValue) E D J (![ρ, powAct ρ K K'] i) ∧ PureShimuraBounds2.LatticeExpressionJoinBound.Condition (Φ^[2] startValue) (![β, K' * β] i)).2
    ⟨⟨u, b.mono (PureShimuraBounds2.LatticeExpressionJoinBound.up g startValue 0 2)⟩, ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, fun x => PureShimuraBounds2.LatticeExpressionJoinBound.matrix_height_bound_mul g (PureShimuraBounds2.LatticeExpressionJoinBound.exists_model_with_given_periods g h.1.1) (h.2.2.2.1.trans (l _)) (k'.mono (l _))
      (PureShimuraBounds2.LatticeExpressionJoinBound.matrix_height_bound_mul g h.1.1 h.2.2.2.1 (h.2.2.2.2 x) k)⟩, (PureShimuraBounds2.LatticeExpressionJoinBound.matrix_height_bound_mul g h.1.1 h.2.2.2.1 k' b).mono (l _)⟩ i
theorem flagWeights_bound_of_trace_ratio (g : PureShimuraBounds2.MonotoneWithAckermannLowerBound Φ) {D : Datum2} (a : isIrreducibleDatum D) {J m} (x : J ∈ D.X) {ϱ : Fin D.n → SquareMatrix m ℚ} {q : ℚ} (s : PureShimuraBounds2.isBoundedDatum D startValue) (j : PureShimuraBounds2.LatticeExpressionJoinBound.IsIrreducibleClosed startValue J)
    (l : m ≤ startValue) (r : ∀ k, PureShimuraBounds2.ReducedFourVertexData startValue (ϱ k)) (h : ((∑ k, J k • realSquareMatrix (ϱ k)) ^ 2).trace = q * (J ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ J)) {N N' : ℕ} (u : N ≤ startValue)
    (v : N' ≤ startValue) : PureShimuraBounds2.flagWeightsSatisfy (Φ^[8] startValue) (q * N / N') := by
  have b := PureShimuraBounds2.LatticeExpressionJoinBound.large_growth_iterate g s.1
  have w := fun j => PureShimuraBounds2.LatticeExpressionJoinBound.up g startValue 0 j
  have n := fun j => (Fintype.card_fin _).trans_le (s.2.1.1.trans (w j))
  have c := fun j => (Fintype.card_fin _).trans_le (l.trans (w j))
  have z := (PrimeFiltrationFamily.twisted_killing_posDef x).dotProduct_mulVec_pos (ne_zero_of_mem a x)
  rw [star_trivial, PrimeFiltrationFamily.twisted_killing_pairing_eq, L.involution_mulVec_self, neg_pos] at z
  have X : PureShimuraBounds2.LatticeExpressionJoinBound.Condition (Φ startValue) (∑ k, J k • realSquareMatrix (ϱ k)) := fun p q => by
    rw [Matrix.sum_apply]; exact PureShimuraBounds2.LatticeExpressionJoinBound.height_bound_sum_mul g s.1 (n 0) j fun k => PureShimuraBounds2.LatticeExpressionJoinBound.height_bound_map (Rat.castHom ℝ) (r k p q)
  have t := PureShimuraBounds2.LatticeExpressionJoinBound.height_bound_mul g (b 5) (PureShimuraBounds2.AlgebraicHeight.alg_bound_mono (PureShimuraBounds2.LatticeExpressionJoinBound.height_bound_sum g (b 2) (s := univ) (c 2) fun p _ => PureShimuraBounds2.LatticeExpressionJoinBound.matrix_height_bound_mul g (b 1) (c 1) X X p p) (iteratedBound3 g startValue 2 5))
    (PureShimuraBounds2.AlgebraicHeight.bounded_inv (PureShimuraBounds2.LatticeExpressionJoinBound.height_bound_sum_mul g (b 4) (s := univ) (n 4) (j.mono (w 4)) (PureShimuraBounds2.LatticeExpressionJoinBound.vector_height_bound_mul_vec g (b 3) (n 3) (PureShimuraBounds2.LatticeExpressionJoinBound.matrix_height_bound_killing g ⟨s.1, s.2.1⟩) (j.mono (w 3)))))
  have i : ∀ {N : ℕ} k, N ≤ startValue → PureShimuraBounds2.flagWeightsSatisfy (Φ^[k] startValue) (N : ℚ) := fun k u => Int.cast_natCast (R := ℚ) _ ▸
    PureShimuraBounds2.AlgebraicHeight.of_int_cast_abs_le ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 (u.trans (w k)))) (PureShimuraBounds2.LatticeExpressionJoinBound.b2 (b k))
  rw [div_eq_mul_inv]
  refine PureShimuraBounds2.LatticeExpressionJoinBound.height_bound_mul (F := Φ) g (b 7) (PureShimuraBounds2.LatticeExpressionJoinBound.height_bound_mul (F := Φ) g (b 6) (PureShimuraBounds2.LatticeExpressionJoinBound.bound_of_injective_map (Rat.castHom ℝ) Rat.cast_injective ?_) (i 6 u)) (PureShimuraBounds2.AlgebraicHeight.bounded_inv (i 7 v))
  rw [show Rat.castHom ℝ q = _ from (eq_mul_inv_iff_mul_eq₀ z.ne).2 h.symm, sq]
  exact t
theorem exists_bounded_frame_of_rank_bound (g : PureShimuraBounds2.MonotoneWithAckermannLowerBound Φ) (pj : PureShimuraBounds2.LatticeExpressionJoinBound.frameCoordinateAndSubspaceBounds Φ) (mv : PureShimuraBounds2.LatticeExpressionJoinBound.boundedWeightRealization Φ) (tb : MinusculeSetsNormalize) {D : Datum2} (a : isIrreducibleDatum D) (b : PureShimuraBounds2.LatticeExpressionJoinBound.hasBoundedFullSymmetricFrame startValue D) : ∃ J ∈ D.X,
    ∃ (E : TriBits) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : RationalSlTwoFrame D.L J E A ⊤), IsSpecialPoint E ∧ P.IsGaloisCompatible2 ∧ PureShimuraBounds2.LatticeExpressionJoinBound.SubFamily (Φ^[2] startValue) P ∧ r ≤ startValue ∧
      HasRootRealization A (Set.range P.μ) := by
  classical
  obtain ⟨sd, J, x, E, r, A, P, cm, F, hRFirst, r2, sp⟩ := b
  obtain ⟨projectedData, -, -, sj⟩ := pj D startValue J E r A ⊤ P ⟨sd.1, sd.2.1⟩ x cm sp
  replace sp := sp.mono (PureShimuraBounds2.LatticeExpressionJoinBound.self_le_ground g startValue)
  have x' := connectedComponentIn_subset _ _ x
  have hXEqComponent : D.X = hermitianDomain2 D.L J := connectedComponentIn_eq x
  obtain ⟨p, hp⟩ := cellsFromWires cm
  have hNegMuMemImage : ∀ σ, ¬ p σ → -P.μ σ ∈ P.μ '' {σ | p σ} := fun σ h =>
    ⟨σ.trans LT.A.powAct, ((hp σ _).2 fun _ _ => rfl).2 h, weights_neg_of_conj P fun _ _ => rfl⟩
  obtain ⟨σ, z⟩ := Top.U.exists_weight_coord_ne_zero P x' fun z => a.1 (by
    obtain ⟨Y, -, -, e⟩ := (L.cayley_param_bijection _ _ J x').2.2.2.2.2.1 _ (hXEqComponent.le (mem_connectedComponentIn D.mem))
    rw [e, z, mulVec_zero])
  obtain ⟨e, f, h, t⟩ := tb r A (P.μ '' {σ | p σ}) P.isActiveSlot.1 hRFirst r2 (Set.forall_mem_image.2 fun σ _ => weight_isMinuscule_of_special P x' cm σ)
    ((em (p σ)).elim (fun k => ⟨_, ⟨σ, k, rfl⟩, z⟩) fun k => ⟨_, hNegMuMemImage σ k, neg_ne_zero.2 z⟩)
  obtain ⟨J', y, P', F', m, hMoveSpec, -⟩ := mv ⟨_, _, J, x'⟩ E r _ (reindex10 P e) (Φ startValue) (PureShimuraBounds2.LatticeExpressionJoinBound.bounded_datum_iff_lattice_and_point.2 ⟨.mono (PureShimuraBounds2.LatticeExpressionJoinBound.self_le_ground g startValue) ⟨sd.1, sd.2.1⟩,
    sj L.mem_realSpan_top⟩) cm ⟨sp.1, fun i => sp.2 _⟩ (fun σ => (F σ).imp_right fun h i j => h _ _)
    (fun σ => if p σ then f (P.μ σ) else -f (-P.μ σ)) (fun σ => by
      split_ifs with k
      exacts [h _ ⟨σ, k, rfl⟩, (congrArg (wronskianDet2 _ · _) (neg_neg _)).mp (Top.U.blockIndex_neg (h _ (hNegMuMemImage σ k)))]) fun σ τ k => by
      by_cases q : p σ <;> simp [(hp σ τ).2 k, q, weights_neg_of_conj P k]
  refine ⟨J', hXEqComponent.ge y, E, r, _, P', cm, F', hMoveSpec, projectedData.trans sd.2.1.1, m ▸ t.pm ?_ (Set.forall_mem_range.2 fun σ => ?_)⟩
  · rintro _ ⟨_, ⟨σ, k, rfl⟩, rfl⟩
    exact ⟨σ, if_pos k⟩
  · split_ifs with k
    exacts [.inl ⟨_, ⟨σ, k, rfl⟩, rfl⟩, .inr ⟨_, hNegMuMemImage σ k, (neg_neg _).symm⟩]
theorem positive_trace_bounds_of_ingredients (ge : PureShimuraBounds2.LatticeExpressionJoinBound.DominatesIterates Φ Ψ) (tb : MinusculeSetsNormalize) (lv : CanonicalHeights2) (cut : EquationHeightBound) (derive_bound_from_cut : TermModelProperties) (derive_paired_subspace_bound : ProjectorTraceCompatibility) (gen : PrimeToPTorsionGeneration) (motiveInput : PureShimuraBounds2.LatticeExpressionJoinBound.frameCoordinateAndSubspaceBounds Φ) (mv : PureShimuraBounds2.LatticeExpressionJoinBound.boundedWeightRealization Φ)
    (normalized_theta_chart_bounds : PureShimuraBounds2.LatticeExpressionJoinBound.BoundedPointsAndRepresentations Φ) (liftArgumentPerm : PureShimuraBounds2.LatticeExpressionJoinBound.BoundedConjugatorPairRanked Φ) (psi : PureShimuraBounds2.LatticeExpressionJoinBound.RetractionForLocalCharts Φ) (hConstruct3 : PureShimuraBounds2.LatticeExpressionJoinBound.BoundedTermModelExists Φ) (hMixedSpec : PureShimuraBounds2.LatticeExpressionJoinBound.BoundedDescendedSections Φ) (sub : PureShimuraBounds2.LatticeExpressionJoinBound.BoundedSubdatumReduction Φ) (wittVariables : PureShimuraBounds2.LatticeExpressionJoinBound.BoundedIntertwiningMatrixLift Φ) : PureShimuraBounds2.LatticeExpressionJoinBound.positiveRepresentationTraceBounds Ψ := by
  intro D startValue hMoveInput hStructureInput pS
  classical
  have hGeSpec := ge.1
  have hPSSpec := pS.to_combined_input
  have hIntegrality := PureShimuraBounds2.LatticeExpressionJoinBound.large_growth_iterate hGeSpec pS.1.1
  have ex := fun j (l : j < 99) => (iteratedBound3 hGeSpec startValue j 99 l).trans (ge.iterate_le_dominating_scale startValue 99)
  obtain ⟨J, hJMem, E, r, A, P, cm, F, sp, rR, ϖ, s, col, I', β₀, π, t⟩ := exists_bounded_frame_of_rank_bound hGeSpec motiveInput mv tb hMoveInput pS
  replace rR := fun j => rR.trans (PureShimuraBounds2.LatticeExpressionJoinBound.up hGeSpec startValue 0 j)
  obtain ⟨sc, hScaleSpec, -⟩ := normalized_theta_chart_bounds r A ϖ s col E 1 0 t.ws (fun i => ⟨one_mem _, by simp⟩) (fun _ _ _ => by simp) _ (hIntegrality 2) (rR 2)
  replace sc := fun j (l : 2 < j) => sc.trans (iteratedBound3 hGeSpec startValue 2 j l)
  obtain ⟨o, N₀, hNZeroSpec, ho⟩ := t.pr
  obtain ⟨p, hp⟩ := cellsFromWires cm
  choose! N hN using fun μ m => (t.mu μ m).2
  obtain ⟨n, n1, hNSpec⟩ : ∃ n : IsIntegralAutomorph → ℤ, (∀ σ τ : IsIntegralAutomorph, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) →
      n τ = -n σ - 1)) ∧ ∀ i σ, ∀ q ∈ Upper s (I' i) (π i), q.1 ⬝ᵥ P.μ σ = n σ ∨ q.1 ⬝ᵥ P.μ σ = n σ + 1 := by
    refine ⟨fun σ => if p σ then N (P.μ σ) else -N (-P.μ σ) - 1, fun σ τ => ⟨fun k => by simp only [(hp σ τ).1 k, weights_eq_of_agree P k],
      fun k => by by_cases q : p σ <;> simp [(hp σ τ).2 k, q, weights_neg_of_conj P k]⟩, fun i σ q m => ?_⟩
    have a := hN _ ⟨σ, rfl⟩ i q q.2 (mem_filter.1 m).2
    have b := hN _ ⟨σ.trans LT.A.powAct, weights_neg_of_conj P (σ := σ) fun _ _ => rfl⟩ i q q.2 (mem_filter.1 m).2
    rw [dotProduct_neg] at b
    dsimp only
    omega
  have nb : ∀ σ, |n σ| ≤ (Φ^[4] startValue : ℕ) := fun σ => by
    obtain ⟨q, u⟩ := card_pos.1 (hNZeroSpec.trans_eq (ho 0).2.symm)
    have := hNSpec 0 σ ⟨q, (mem_filter.1 u).1⟩ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 u).2.1⟩)
    have k := Top.U.box P (connectedComponentIn_subset _ _ hJMem) σ
    have v : |q ⬝ᵥ P.μ σ| ≤ _ := LinearGroup.HeightBoundedSubspaces.rowSchedule (b := 1) (hScaleSpec q (mem_filter.1 u).1) fun i => abs_le.2 ⟨k.1 i, k.2 i⟩
    have w := (PureShimuraBounds2.Setup6.ad (hIntegrality 3) (PureShimuraBounds2.Setup6.segmentProfile (hIntegrality 3) (j := 0) (rR 3) ((mul_one _).trans_le (iteratedBound3 hGeSpec startValue 2 3))) (PureShimuraBounds2.Setup6.constantLift (hIntegrality 3) (a := 1) (by decide))).trans
      ((PureShimuraBounds2.LatticeExpressionJoinBound.ack_le_ground hGeSpec _).trans (iteratedBound3 hGeSpec startValue 3 4))
    exact abs_le_of_eq_or_succ v w this
  obtain ⟨η, hη, ρ, m, hMSpec2, β, ϱ, ψ, a, z, M, hMatrixSpec, sh, sβ, hRhoSpec, hPsiSpec, sz⟩ := hConstruct3 D _ J E r A P ϖ s col n (PureShimuraBounds2.LatticeExpressionJoinBound.bounded_datum_mono (PureShimuraBounds2.LatticeExpressionJoinBound.up hGeSpec startValue 0 4) pS.1)
    (sp.mono (PureShimuraBounds2.LatticeExpressionJoinBound.up hGeSpec startValue 2 4)) (sc 4 (by decide)) (fun p u i => (hScaleSpec p u i).trans (Int.ofNat_le.2 (iteratedBound3 hGeSpec startValue 2 4))) nb hJMem cm F t.ws n1
  replace hMSpec2 := fun j (l : 4 < j) => hMSpec2.trans (iteratedBound3 hGeSpec startValue 4 j l)
  have cs := fun j (l : 2 < j) => (Fintype.card_coe s).trans_le (sc j l)
  have rowSchedule := fun σ => (t.mu _ ⟨σ, rfl⟩).1
  obtain ⟨-, -, l1, hLevelSpec⟩ := lv r A ϖ s col E η P.μ t.ws hη rowSchedule
  have hFamSpec := fun j => (normalized_theta_chart_bounds r A ϖ s col E η P.μ t.ws hη rowSchedule _ (hIntegrality j) (rR j)).2.2
  replace liftArgumentPerm := fun I I' β π => liftArgumentPerm r A ϖ s col E η P.μ t.ws hη rowSchedule _ I I' β π (hIntegrality 5) (rR 5) (sc 5 (by decide)) (sh.mono (iteratedBound3 hGeSpec startValue 4 5))
  replace psi := psi r A ϖ s col E η P.μ t.ws hη rowSchedule
  let h := fun p : s => ∏ i, (η i : ℂ) ^ p.1 i
  let ν := fun σ (p : s) => p.1 ⬝ᵥ P.μ σ
  have two : ∀ ρ (β : Matrix s (Fin m) ℂ) (K K' : weights5 s), termModel J E h ν (mul_supported A ϖ s col univ) ρ β ϱ ψ a z n →
      IsAdmissibleConjugator E h ν (mul_supported A ϖ s col univ) K K' → ∀ i, termModel J E h ν (mul_supported A ϖ s col univ) (![ρ, powAct ρ K K'] i) (![β, K' * β] i) ϱ ψ a z n :=
    fun ρ β K K' M o => Fin.forall_fin_two.2 ⟨M, (derive_bound_from_cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M).1 K K' o⟩
  obtain ⟨K, K', hKBound, hKPrime, k1_2, -, hLower8, hKSpec⟩ := liftArgumentPerm univ I' β₀ π t.height_bound_of_offdiag
  obtain ⟨τ, c, a0, a1⟩ := (cut _ _ _ _ _ _ _ _ M.hControl5.1).2 _ _ K K' (fun i => (hLevelSpec _ _ _ t.height_bound_of_offdiag i (π i)).1) (k1_2 _ subset_rfl) hLower8 hMoveInput hStructureInput hPSSpec
  have hTwo := two ρ β K K' M (k1_2 _ subset_rfl)
  have ad : ∀ i, firstCoordsSubmodule (![ρ, powAct ρ K K'] i) (totalVariationDistance (Upper s (I' i) (π i))) (τ i) := Fin.forall_fin_two.2 ⟨a0, a1⟩
  choose e he using fun i => (derive_bound_from_cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hTwo i)).2.1 (blockProjectionMatrix (Upper s (I' i) (π i))) fun p q => by
    rw [blockProjectionMatrix, diagonal_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  have s2 := fun i => (iterate_bounds_for_conjugated_rep hGeSpec (hMatrixSpec.mono (iteratedBound3 hGeSpec startValue 4 6)) (sβ.mono (iteratedBound3 hGeSpec startValue 4 6)) (hKBound.mono (iteratedBound3 hGeSpec startValue 5 6)) (hKPrime.mono (iteratedBound3 hGeSpec startValue 5 6)) i).imp
    (PureShimuraBounds2.LatticeExpressionJoinBound.upperThreshold.mono (Function.iterate_add_apply Φ 2 6 startValue).ge) (PureShimuraBounds2.LatticeExpressionJoinBound.Condition.mono (Function.iterate_add_apply Φ 2 6 startValue).ge)
  have hSecondFamily := fun k => hMixedSpec.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _ _ (hIntegrality 5) (cs 5 (by decide)) (hMSpec2 5 (by decide)) (sβ.mono (iteratedBound3 hGeSpec startValue 4 5))
    ((hMatrixSpec.2.2.2.2 k).mono (iteratedBound3 hGeSpec startValue 4 5)) (M.rho2 k)
  have p1 := fun i => derive_paired_subspace_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hTwo i) _ _ _ _ N₀ _ (hLevelSpec _ _ _ t.height_bound_of_offdiag i (π i)).1 (ad i) (c.inv i).1
    (c.inv i).2.2.2 (he i) (l1 _) (hNSpec i) ((ho i).2 ▸ (hLevelSpec _ _ _ t.height_bound_of_offdiag i (π i)).2 o (ho i).1)
  obtain ⟨-, -, hMBound, hMCompat, hMRel, hMMap, hMSpec⟩ := derive_bound_from_cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M
  obtain ⟨g1, g2⟩ := gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ K K' τ e (k1_2 _ subset_rfl) (hKSpec col t) a0 a1 (he 0) (he 1)
  obtain ⟨q, q0, hq⟩ := M.killingMatrix2
  have hWtOneCardPos : 0 < #{m ∈ s | wt A ϖ m o = 1} := card_pos.2 ((t.ws.exists_mem_wt_apply_eq_one o).imp fun _ => mem_filter.2)
  have sq := flagWeights_bound_of_trace_ratio hGeSpec hMoveInput hJMem (PureShimuraBounds2.LatticeExpressionJoinBound.bounded_datum_mono (PureShimuraBounds2.LatticeExpressionJoinBound.up hGeSpec startValue 0 6) pS.1) (hMatrixSpec.2.1.mono (iteratedBound3 hGeSpec startValue 4 6)) (hMSpec2 6 (by decide)) (fun k => PureShimuraBounds2.LatticeExpressionJoinBound.Condition.mono (iteratedBound3 hGeSpec startValue 5 6) (hSecondFamily k))
    (trace_sq_real_eq_killing hq J) ((ho 0).2.ge.trans ((card_filter_le _ _).trans (sc 6 (by decide)))) ((card_filter_le s fun m => wt A ϖ m o = 1).trans (sc 6 (by decide)))
  generalize #{m ∈ s | wt A ϖ m o = 1} = N' at p1 hWtOneCardPos sq
  have pr : 0 < q * N₀ / N' ∧ ∀ i, ∀ y ∈ D.X, reindexRat (τ i) y = y → ∀ v ∈ D.pp y, reindexRat (τ i) v = v →
      ((∑ k, v k • realSquareMatrix (ϱ k)) ^ 2 * realSquareMatrix (e i)).trace = (q * N₀ / N' : ℚ) * (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) := ⟨by positivity, fun i y u1 hLeMul3 v hv u4 => by
    rw [eq_div_of_mul_eq (by positivity) (((p1 i).2.2 y u1 hLeMul3).2 v hv u4), trace_sq_real_eq_killing hq]
    push_cast
    ring⟩
  suffices S : ∀ i, ∃ H φ c y' t', PureShimuraBounds2.LatticeExpressionJoinBound.boundedSubdatumEmbedding (Ψ startValue) D (τ i) H φ c ∧ PureShimuraBounds2.LatticeExpressionJoinBound.boundedPointAndMatrixPair (Ψ startValue) H y' t' ∧ ∀ j, ∃ H' φ' c' e', PureShimuraBounds2.LatticeExpressionJoinBound.boundedSubdatumEmbedding (Ψ startValue) H (t' j) H' φ' c' ∧
      e' * e i = e' ∧ (∀ b ∈ Intertwining2 ϱ a φ, b * hMem8 e' = hMem8 e' * b) ∧ PureShimuraBounds2.LatticeExpressionJoinBound.boundedPolynomialMatrixLift (Ψ startValue) ϱ ψ a (reindexRat φ y' + c) (φ * φ') e' from
   ⟨J, τ, m, ϱ, ψ, a, z, e, ⟨⟨⟨c, ⟨⟨hMBound, hMCompat, fun i => ⟨(c.inv i).1, (c.inv i).2.1, (c.inv i).2.2.1, (p1 i).1⟩, fun i y u v =>
    ((p1 i).2.2 y u v).1, ⟨_, Rat.cast_pos.2 pr.1, pr.2⟩, g1.1, g1.2, J, hJMem, fun i => (c.inv i).2.2.2, c.tr⟩, hMRel⟩, hMMap,
    fun i => (p1 i).2.1, g2, fun i => let ⟨H, φ, c, y', t', a, b, d⟩ := S i
      ⟨H, φ, c, y', t', a.1, b.1, fun j => let ⟨H', φ', c', e', u, v, w, x⟩ := d j; ⟨H', φ', c', e', u.1, v, w, x.1⟩⟩⟩,
    c, pS.mono (ge.iterate_le_dominating_scale startValue 0), hMatrixSpec.2.1.mono (ex 4 (by decide)), fun i => PureShimuraBounds2.LatticeExpressionJoinBound.Condition.mono (ex 8 (by decide)) (hMixedSpec.1 _ _ _ _ _ _ _ _ (hTwo i).hControl5.1 _ _ _ (s2 i).1 (ad i))⟩,
    ⟨(hMSpec2 5 (by decide)).trans (ge.iterate_le_dominating_scale startValue 5), fun k => PureShimuraBounds2.LatticeExpressionJoinBound.Condition.mono (ex 5 (by decide)) (hSecondFamily k), PureShimuraBounds2.LatticeExpressionJoinBound.Condition.mono (ex 4 (by decide)) hRhoSpec, PureShimuraBounds2.LatticeExpressionJoinBound.Condition.mono (ex 4 (by decide)) hPsiSpec, sz.mono (ex 4 (by decide)), fun i =>
      PureShimuraBounds2.LatticeExpressionJoinBound.Condition.mono (ex 8 (by decide)) (hMixedSpec.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hTwo i) _ _ _ (hIntegrality 8) (cs 8 (by decide)) (hMSpec2 8 (by decide)) (s2 i).2 (fun p q => by
        rw [blockProjectionMatrix, diagonal_apply]
        split_ifs
        exacts [PureShimuraBounds2.LatticeExpressionJoinBound.height_bound_one (hIntegrality 8), PureShimuraBounds2.AlgebraicHeight.bounded_zero3 (PureShimuraBounds2.LatticeExpressionJoinBound.b2 (hIntegrality 8)), PureShimuraBounds2.AlgebraicHeight.bounded_zero3 (PureShimuraBounds2.LatticeExpressionJoinBound.b2 (hIntegrality 8))]) (he i))⟩, S⟩, hMSpec, _, pr.1,
    PureShimuraBounds2.AlgebraicHeight.alg_bound_mono sq ((Function.iterate_add_apply Φ 8 6 startValue).ge.trans (ge.iterate_le_dominating_scale startValue 14)), pr.2⟩
  intro i
  have lv := (hLevelSpec _ _ _ t.height_bound_of_offdiag i (π i)).1
  obtain ⟨H, φ, c₀, J', s1, s2', hSubProp, hFrame, R, hR⟩ := sub _ _ _ _ _ _ _ _ (hTwo i).hControl5.1 _ _ _ _ (s2 i).1 lv (hFamSpec 8 _ _ _ t.height_bound_of_offdiag i) (ad i) (c.inv i).1 (c.inv i).2.2.2 hStructureInput
  obtain ⟨k, g, β', t1, t2⟩ := t.inner_frame_apply_eq_matrix_sum i
  obtain ⟨G, G', hGBound, hGPrimeSpec2, k1_2, hGSpec, hLower8, -⟩ := liftArgumentPerm _ _ β' 0 t1
  obtain ⟨u1, hLeMul3⟩ := cut _ _ _ _ _ _ _ _ R
  obtain ⟨τ', c', hTauSpec, hCSpec⟩ := hLeMul3 _ _ G G' (fun j => (hLevelSpec _ _ _ t1 j 0).1) (k1_2 _ subset_rfl) hLower8 s1.1.hom.1 hSubProp hFrame.to_combined_input
  obtain ⟨U', un⟩ := psi _ _ _ _ g (hIntegrality 11) (sc 11 (by decide)) (le_trans (by
    simpa using Fintype.card_le_of_injective g fun u v e => by_contra fun d => by
      have := congrFun (congrFun t2.isActiveSlot.1 u) v
      rw [submatrix_apply, e, t.ws.two, CartanMatrix.A, of_apply, if_neg d] at this
      split_ifs at this <;> omega) (rR 11)) t2 (t1.sub 0).2
  rw [← Function.iterate_succ_apply' Φ] at un
  have hMonoFam := fun j => (iterate_bounds_for_conjugated_rep hGeSpec (hR.mono (iteratedBound3 hGeSpec startValue 8 10)) ((s2 i).2.mono (PureShimuraBounds2.LatticeExpressionJoinBound.up hGeSpec startValue 8 10)) (hGBound.mono (iteratedBound3 hGeSpec startValue 5 10))
    (hGPrimeSpec2.mono (iteratedBound3 hGeSpec startValue 5 10)) j).imp (PureShimuraBounds2.LatticeExpressionJoinBound.upperThreshold.mono (Function.iterate_add_apply Φ 2 10 startValue).ge) (PureShimuraBounds2.LatticeExpressionJoinBound.Condition.mono (Function.iterate_add_apply Φ 2 10 startValue).ge)
  have M' := two _ _ G G' (hTwo i) (k1_2 _ (subset_univ _))
  have hEi := he i
  generalize ![ρ, powAct ρ K K'] i = ρ at M' R u1 hTauSpec hCSpec hR hMonoFam
  generalize ![β, K' * β] i = β at M' hEi hMonoFam
  have hActionPair : ∀ j, PureShimuraBounds2.LatticeExpressionJoinBound.upperThreshold (Φ^[12] startValue) E H J' (![ρ, powAct ρ G G'] j ∘ₗ (hMem8 φ).mulVecLin) := Fin.forall_fin_two.2 ⟨(hMonoFam 0).1, (hMonoFam 1).1⟩
  have all : ∀ j, IsRootOfBoundedPoly H J' E h ν (mul_supported A ϖ s col (I' i)) (![ρ, powAct ρ G G'] j ∘ₗ (hMem8 φ).mulVecLin) ∧ firstCoordsSubmodule (![ρ, powAct ρ G G'] j ∘ₗ
      (hMem8 φ).mulVecLin) (totalVariationDistance (Upper s (univ.image g) 0)) (τ' j) ∧ Intertwines (![β, G' * β] j) (blockProjectionMatrix (Upper s (I' i) (π i))) (e i) := by
    refine Fin.forall_fin_two.2 ⟨⟨R, hTauSpec, hEi⟩, u1 G G' (k1_2 _ subset_rfl), hCSpec, ?_⟩
    have hInv := (k1_2 _ subset_rfl).inv.1
    show G' * β * hMem8 (e i) = blockProjectionMatrix (Upper s (I' i) (π i)) * (G' * β)
    rw [Matrix.mul_assoc, show β * hMem8 (e i) = _ from hEi, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_one (G' * _), ← hInv, ← mul_assoc, mul_assoc G', hGSpec _ lv.scaleChain.2.2, ← mul_assoc,
      mul_eq_one_comm.1 hInv, one_mul]
  refine ⟨H, φ, c₀, J', τ', s1.mono (ex 8 (by decide)), ⟨c', hFrame.mono (ex 8 (by decide)), hR.2.1.mono (ex 8 (by decide)), fun j => PureShimuraBounds2.LatticeExpressionJoinBound.Condition.mono (ex 12 (by decide))
    (hMixedSpec.1 _ _ _ _ _ _ _ _ (all j).1 _ _ _ (hActionPair j) (all j).2.1)⟩, fun j => ?_⟩
  obtain ⟨R', b, r'⟩ := all j
  obtain ⟨H', φ', c₁, jSub, v1, -, -, -, R'', -⟩ := sub _ _ _ _ _ _ _ _ R' _ _ _ _ (hActionPair j) (hLevelSpec _ _ _ t1 j 0).1 (hFamSpec 12 _ _ _ t1 j) b (c'.inv j).1 (c'.inv j).2.2.2 hSubProp
  obtain ⟨e', hEBound, hECompat, hESpec⟩ := wittVariables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (M' j) _ H H' φ (φ * φ') J' jSub _ _ _ U' (e i) (hIntegrality 12) (cs 12 (by decide)) (hMSpec2 12 (by decide)) (hMonoFam j).2 R' (by
    rwa [show hMem8 (φ * φ') = hMem8 φ * hMem8 φ' from Matrix.map_mul (f := Rat.castHom ℂ), mulVecLin_mul]) un r'
  exact ⟨H', φ', c₁, e', v1.mono (ex 12 (by decide)), hEBound, hECompat, s2'.symm ▸ hESpec.mono (ex 12 (by decide))⟩
end PureShimura2.LieFrameReduction
