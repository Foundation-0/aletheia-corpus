/- Reading edition
Proves homogeneous components vanish on punctured lines, theta values are nonzero, and
rank bounds for images of growth functions, assembling the Zariski closedness property of
theta images.
-/

import P.PureShimura.A.ArithmeticSaturationUnderSubgroups
import P.PureShimura.T.ThetaFunctionBaseStructure

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.LinearGroup.ThetaProductConstruction
open Matrix Complex Set Filter Topology MvPolynomial Metric PureShimura2.HasLocalProductExpansion
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix)
open Siegel4.FiniteIndexZilberPink (closed_iff2)
variable {D : Datum2} {Λ : Subgroup (IntGL D.n)}

theorem homogeneous_component_eval_zero {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {x : σ → ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = 0)
    (k : ℕ) : eval x (homogeneousComponent k P) = 0 := by
  classical
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent j P)) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s u => ?_)
    have a := h s u
    rw [← sum_homogeneousComponent P, map_sum] at a
    simp only [mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact (Finset.sum_congr rfl fun j _ => by rw [eval_smul_of_isHomogeneous11 (homogeneousComponent_isHomogeneous j P), mul_comm]).trans a
  by_cases hk : k ∈ Finset.range (P.totalDegree + 1)
  · simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hk] using
      congrArg (fun p : Polynomial ℂ => p.coeff k) hQ
  · rw [homogeneousComponent_eq_zero k P (by simpa [Nat.lt_succ_iff] using hk), map_zero]
theorem eval_aeval13 {ι κ : Type} (q : ι → MvPolynomial κ ℂ) (z : κ → ℂ) (R : MvPolynomial ι ℂ) :
    eval z (aeval q R) = eval (fun i => eval z (q i)) R :=
  show aeval z (aeval q R) = aeval (fun i => aeval z (q i)) R by rw [comp_aeval_apply]
theorem top_normal_of_mem {y} (h : y ∈ D.X) : D.TorsionMatrixCompatibility ⊤ y := ⟨h, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩
theorem orbit_top_eq_domain (y) : D.subspaceSlice ⊤ y = D.X := sep_eq_self_iff_mem_true.2 fun _ _ => L.mem_realSpan_top
theorem hNE {M k : ℕ} {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} (B : ThetaBaseData D M Λ k θ) {y} (h : y ∈ D.X) :
    θ y ≠ 0 := fun z => by
  obtain ⟨j, P, hJCastNonneg, p, a, -⟩ := B.boundedCoannihilator y h
  exact a (by rw [z, ← zero_smul ℂ (0 : κ → ℂ), eval_smul_of_isHomogeneous11 p, zero_pow hJCastNonneg.ne', zero_mul])

theorem tagged_rank_of_integral {κ κ' : Type} {S : Set (κ ⊕ κ' → ℂ)} {n : ℕ} (p : (vanishingIdeal ℂ S).IsPrime) (h : ∀ i,
    ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧ ∀ x ∈ S, (P.map (eval (x ∘ Sum.inl))).eval (x (.inr i)) = 0)
    (r : TaggedMatrixRank ((· ∘ Sum.inl) '' S) n) : TaggedMatrixRank S n := dimLe_of_integral p Sum.inl (by
  rintro (i | i)
  · exact isIntegral_adjoin_self _ i
  obtain ⟨P, m, h⟩ := h i
  refine integral_of_monic_relation _ _ P m ?_
  have e : (aeval (R := ℂ) fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (Sum.inl i))).toRingHom =
      (Ideal.Quotient.mk _).comp (rename Sum.inl).toRingHom := ringHom_ext
    (fun c => (aeval_C _ c).trans (congrArg (Ideal.Quotient.mk _) (rename_C _ c)).symm)
    fun i => (aeval_X _ i).trans (congrArg (Ideal.Quotient.mk _) (rename_X _ i)).symm
  rw [e, Ideal.Quotient.mkₐ_eq_mk, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
  refine fun x u => (Polynomial.hom_eval₂ P _ (eval x) _).trans ?_
  rw [← h x u, Polynomial.eval_map, eval_X]
  congr 1
  exact ringHom_ext (fun c => by simp) fun i => by simp) fun j => (r fun i => X (j i)).imp fun R a => ⟨a.1, fun x u => by
    have := a.2 _ ⟨x, u, rfl⟩
    rw [comp_aeval_apply] at this
    simpa using this⟩
theorem theta_image_tagged_rank (hDistLe6 : ThetaBaseExistence) (hrZeroCond : WeakSpecialTranscendenceBound) (it : AlgebraicRelationProperty) (ir : D.IsAnalyticallyIrreducible D.X) {M k : ℕ} (m0 : 0 < M) (base_ad_cube_mul_vec : 3 ∣ M) (f : IntegralOverCoordinates D M Λ)
    (hK6 : 0 < k) {κ : Type} {b : κ → ℕ} {u : Vec2 D.n ℝ → κ → ℂ}
    (h : ∀ i, (fun y => u y i) ∈ D.polynomialGrowthFunctions ∧ AutomorphyHypothesis D Λ (k * b i) fun y => u y i) : TaggedMatrixRank (weightedScalingOrbit b u D.X) (D.hFinMod ⊤ D.y₀ + 1) := by
  obtain ⟨r, Θ, 𝒯, B⟩ := hDistLe6 D M m0 base_ad_cube_mul_vec
  obtain ⟨w, hW, hWSpec⟩ := B.full
  have p := vanishingIdeal_isPrime2 b (fun i => (h i).1.1) ir ⟨_, base_proof D⟩
  have hU11 := fun i => (hFinMod D).pow_mem (h i).1 w
  have a := hrZeroCond D M _ Θ 𝒯 m0 base_ad_cube_mul_vec B ⊤ _ (top_normal_of_mem (base_proof D))
  rw [orbit_top_eq_domain] at a
  generalize D.hFinMod ⊤ D.y₀ + 1 = m at a ⊢
  replace a : TaggedMatrixRank (weightedScalingOrbit (Sum.elim (fun _ => 1) fun i => k * b i) (fun y => Sum.elim (Θ y) fun i => u y i ^ w) D.X) m :=
    tagged_rank_of_integral (vanishingIdeal_isPrime2 _ (Sum.rec (fun i => (B.holomorphic i).1) fun i => (hU11 i).1) ir ⟨_, base_proof D⟩) (fun i =>
      (it D M _ Θ 𝒯 m0 base_ad_cube_mul_vec B w (k * b i) Λ _ (hU11 i) ⟨hW, hWSpec⟩ f (pow_automorphy (h i).2 w)).imp fun P c => ⟨c.1,
        fun z ⟨s, _, q, v, e⟩ => by
          rw [show z ∘ Sum.inl = s • Θ q from _root_.funext fun i => by simpa using e (.inl i), e]
          exact c.2 s q v⟩) fun q => (a q).imp fun R c => ⟨c.1, fun _ ⟨z, ⟨s, s0, q, v, e⟩, t⟩ =>
      c.2 _ ⟨s, s0, q, v, fun i => t ▸ e (.inl i)⟩⟩
  refine dimLe_of_integral p (fun i => i) (fun i => isIntegral_adjoin_self (fun i => Ideal.Quotient.mkₐ ℂ _ (X i)) i) fun j => ?_
  obtain ⟨R, r1, r2⟩ := a fun i => X (.inr (j i))
  refine ⟨aeval (fun i => X i ^ w) R, fun z => r1 (MvPolynomial.funext fun x => ?_), fun x ⟨s, s0, y, v, e⟩ => ?_⟩
  · choose t ht using fun i => IsAlgClosed.exists_pow_nat_eq (x i) hW
    have := eval_aeval13 (fun i => X i ^ w) t R
    simp only [z, map_pow, eval_X, ht, map_zero] at this ⊢
    exact this.symm
  · obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w) hK6
    refine (eval_aeval13 _ _ R).trans (Eq.trans (congrArg (eval · R) (_root_.funext fun i => ?_)) ((eval_aeval13 _ _ R).symm.trans
      (r2 _ ⟨t, fun z => pow_ne_zero w s0 (by rw [← ht, z, zero_pow hK6.ne']), y, v, fun _ => rfl⟩)))
    rw [map_pow, eval_X, eval_X, e, Sum.elim_inr, pow_mul, ht, mul_pow, pow_right_comm]
    rfl

theorem fillSegmentVertices (fl : Siegel2.AlgebraicLocusFromLocalCharts) (hc : Lie.Comparison2) (co : Lie.PeriodDomainCompatibility) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (fr : LocalStructureStatement) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) (ho : HolomorphicFunctionAxioms)
    (hDistLe6 : ThetaBaseExistence) (hrZeroCond : WeakSpecialTranscendenceBound) (it : AlgebraicRelationProperty) {M k b j : ℕ} {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} (B : ThetaBaseData D M Λ k θ) {u}
    (hU11 : u ∈ D.polynomialGrowthFunctions ∧ AutomorphyHypothesis D Λ (k * b) u) {h : MvPolynomial κ ℂ} (hJCastNonneg : 0 < j) (h1 : h.IsHomogeneous j) (h2 : ∀ ε : ℝ, 0 < ε →
      ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ orbitSet Λ K)
    {A} (hA : A = weightedScalingOrbit (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) D.X) :
    ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), eval (x ∘ Sum.inl) h ≠ 0 → x ∈ A := by
  subst hA
  obtain ⟨hK6, m0, base_ad_cube_mul_vec, mm, coordForm⟩ := B.coordForm
  have hU : ∀ i : κ ⊕ Unit, (fun x => Sum.elim (θ x) (fun _ => u x) i) ∈ D.polynomialGrowthFunctions ∧
      AutomorphyHypothesis D Λ (k * Sum.elim (fun _ => 1) (fun _ => b) i) fun x => Sum.elim (θ x) (fun _ => u x) i :=
    Sum.rec (fun i => (mul_one k).symm ▸ coordForm i :) fun _ => hU11
  have ir : D.IsAnalyticallyIrreducible D.X := orbit_top_eq_domain D.y₀ ▸ (overflow_le_bucket_capacity D ⊤ _ (top_normal_of_mem (base_proof D))).2.2.2.2.2.2.2.1
  have p := vanishingIdeal_isPrime2 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun i => (hU i).1.1) ir ⟨_, base_proof D⟩
  have a1 : ∀ {z : κ ⊕ Unit → ℂ} {s : ℂ} {q}, (∀ i, z i = s ^ Sum.elim (fun _ => 1) (fun _ => b) i *
      Sum.elim (θ q) (fun _ => u q) i) → z ∘ Sum.inl = s • θ q := fun e => _root_.funext fun i => by simpa using e (.inl i)
  refine fun x hx n => fl _ _ (rename Sum.inl h) _ _ p rfl (theta_image_tagged_rank hDistLe6 hrZeroCond it ir m0 base_ad_cube_mul_vec mm hK6 hU) (fun x hx e => ?_) ?_ x hx
    ((eval_rename _ _ h).trans_ne n)
  · rw [eval_rename] at e
    obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt (norm_pos_iff.2 e) (‖x ∘ Sum.inl‖ ^ j)
    obtain ⟨K, hKSub, hKAddTwo, hRest⟩ := h2 ε ε0
    have hMono := fun i => ((ho D).2.1 _ (hU i).1.1).1.mono hKSub
    obtain ⟨δ, δ0, hδ⟩ := hKAddTwo.exists_forall_le' (f := fun q => ‖θ q‖) (continuousOn_pi.2 fun i => hMono (.inl i)).norm
      fun q v => norm_pos_iff.2 (hNE B (hKSub v))
    obtain ⟨⟨s, q⟩, ⟨-, v⟩, rfl⟩ := (((isCompact_closedBall (0 : ℂ) ((‖x ∘ Sum.inl‖ + 1) / δ)).prod hKAddTwo).image_of_continuousOn
      (f := fun a i => a.1 ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i * Sum.elim (θ a.2) (fun _ => u a.2) i)
      (continuousOn_pi.2 fun i => (continuous_fst.pow _).continuousOn.mul
        ((hMono i).comp continuousOn_snd fun _ v => v.2))).isClosed.closure_subset (closure_mono (by
        rintro z ⟨⟨hNormLt, hTopGram⟩, s, s0, q, v, t⟩
        replace hNormLt : ‖z ∘ Sum.inl‖ ^ j * ε < ‖eval (z ∘ Sum.inl) h‖ := hNormLt
        rw [a1 t, eval_smul_of_isHomogeneous11 h1, norm_smul, norm_mul, norm_pow, mul_pow, mul_assoc] at hNormLt
        obtain ⟨γ, g, q', v', rfl⟩ := hRest q v ((mul_comm _ _).trans_le (lt_of_mul_lt_mul_left hNormLt (by positivity)).le) (hNE B v)
        simp only [fun i => (hU i).2 γ g q' (hKSub v'), pow_mul, ← mul_assoc, ← mul_pow] at t
        refine ⟨(_, q'), ⟨mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ?_), v'⟩, (_root_.funext t).symm⟩
        exact (mul_le_mul_of_nonneg_left (hδ _ v') (norm_nonneg _)).trans
          (((norm_smul _ _).symm.trans (congrArg _ (a1 t).symm)).trans_le (le_of_lt hTopGram)))
      (((isOpen_lt (f := fun z : κ ⊕ Unit → ℂ => ‖z ∘ Sum.inl‖ ^ j * ε) (g := fun z => ‖eval (z ∘ Sum.inl) h‖)
        (by fun_prop) (h.continuous_eval.comp (by fun_prop)).norm).inter (isOpen_lt (f := fun z : κ ⊕ Unit → ℂ =>
          ‖z ∘ Sum.inl‖) (g := fun _ => ‖x ∘ Sum.inl‖ + 1) (by fun_prop) (by fun_prop))).inter_closure
            ⟨⟨hε, lt_add_one ‖x ∘ Sum.inl‖⟩, hx⟩))
    exact ⟨s, fun z => e (by rw [a1 fun _ => rfl, eval_smul_of_isHomogeneous11 h1, show (s, q).1 = 0 from z, zero_pow hJCastNonneg.ne', zero_mul]), q, hKSub v,
      fun _ => rfl⟩
  rintro x ⟨s, s0, q, v, e⟩ -
  rw [← ((energyBounds D ⊤ _ (top_normal_of_mem (base_proof D))).1 q ((orbit_top_eq_domain _).ge v)).2]
  obtain ⟨r, Φ, hrZeroCond, hPhi, f1, f2, hLast⟩ := exists_local_chart_injective hc co overflow_le_bucket_capacity fr ch (fun i => (coordForm i).1.1) B.theta_tangent_eq_zero_of_proportional (fun _ => hNE B) ⊤ q (top_normal_of_mem v)
  generalize D.hFinMod ⊤ q = m at Φ hPhi f1 f2 hLast ⊢
  have r1 := lt_min hrZeroCond (norm_pos_iff.2 s0)
  have hTailMem : ∀ z ∈ ball (0 : Fin (m + 1) → ℂ) (min r ‖s‖), Fin.tail z ∈ ball (0 : Fin m → ℂ) r :=
    fun z t => mem_ball_zero_iff.2 (((pi_norm_le_iff_of_nonneg (x := Fin.tail z) (norm_nonneg z)).2 fun i =>
      norm_le_pi_norm z (Fin.succ i)).trans_lt ((mem_ball_zero_iff.1 t).trans_le (min_le_left _ _)))
  have d : DifferentiableOn ℂ (fun (z : Fin (m + 1) → ℂ) i => (s + z 0) ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i *
      Sum.elim (θ (Φ (Fin.tail z))) (fun _ => u (Φ (Fin.tail z))) i) (ball 0 (min r ‖s‖)) :=
    differentiableOn_pi.2 fun i => (((differentiable_apply 0).const_add s).pow _).differentiableOn.mul
      ((f2 _ (hU i).1.1).comp (differentiable_pi.2 fun j => differentiable_apply j.succ).differentiableOn hTailMem)
  refine ⟨_, _, r1, _root_.funext fun i => ?_, d, ?_, fun z t => ⟨_, fun c => ?_, _, (f1 _ (hTailMem z t)).1, fun _ => rfl⟩⟩
  · rw [e, ← hPhi, Pi.zero_apply, add_zero]
    rfl
  · let π : (κ ⊕ Unit → ℂ) →L[ℂ] (κ → ℂ) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have h := hLast s s0
    rw [((π.hasFDerivAt.comp 0 (d.differentiableAt (ball_mem_nhds 0 r1)).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (a1 fun _ => rfl).symm)).fderiv, ContinuousLinearMap.coe_comp'] at h
    exact h.of_comp
  · exact ((norm_le_pi_norm z 0).trans_lt ((mem_ball_zero_iff.1 t).trans_le (min_le_right _ _))).ne
      (by rw [eq_neg_of_add_eq_zero_right c, norm_neg])

theorem eventual_combined_estimate (fl : Siegel2.AlgebraicLocusFromLocalCharts) (hc : Lie.Comparison2) (co : Lie.PeriodDomainCompatibility) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (fr : LocalStructureStatement) (ch : HasLocalProductExpansion.PeriodCoordinateTopology)
    (ho : HolomorphicFunctionAxioms) (hOrderAux : AutomorphicClosedSetCriterion) (hDistLe6 : ThetaBaseExistence) (hrZeroCond : WeakSpecialTranscendenceBound) (it : AlgebraicRelationProperty) : thetaClosedSetsProperty := fun D M Λ k κ _ θ B W w => by
  obtain ⟨s, c, -⟩ := hOrderAux D (D.level2 M) fun _ u => mem_level_one_of_isAut lv (isAut_unipotent_real lv u)
  have hFirst := (closed_iff2.1 w.1).1
  refine closed_iff2.2 ⟨hFirst, fun q hq n => ?_⟩
  obtain ⟨g, g1, g2, hG⟩ := (closed_iff2.1 ((c W).2 w)).2 q hq n
  obtain ⟨b, -, l, -⟩ := id g1
  obtain ⟨j, h, hJCastNonneg, h1, h2, h3⟩ := B.boundedCoannihilator q hq
  have hK6 := B.coordForm.1.ne'
  have a := fillSegmentVertices fl hc co overflow_le_bucket_capacity energyBounds fr ch ho hDistLe6 hrZeroCond it B (u := g ^ k) ⟨(hFinMod D).pow_mem (s g1) k, fun γ u =>
    pow_automorphy l k γ (B.coordForm.2.2.2.1.1 u)⟩ hJCastNonneg h1 h3 rfl (Sum.elim (θ q) fun _ => 0)
  by_contra z
  obtain ⟨t, t0, x, hx, e⟩ := a (fun R hR => by
    have e : ∀ x : κ → ℂ, eval x (aeval (Sum.elim X fun _ => 0) R) = aeval (Sum.elim x fun _ => 0) R := fun x =>
      (eval_aeval13 _ x R).trans (congrArg (eval · R) (_root_.funext (Sum.rec (fun _ => eval_X _) fun _ => map_zero _)))
    rw [← e, ← sum_homogeneousComponent (aeval _ R), map_sum]
    exact Finset.sum_eq_zero fun i _ => by_contra fun v => z ⟨_, ⟨i, _, homogeneousComponent_isHomogeneous i _,
      fun _ => trivial, rfl⟩, v, fun y u => homogeneous_component_eval_zero (fun s s0 => (e _).trans (hR _ ⟨s, s0, y, hFirst u,
        Sum.rec (fun _ => by simp) fun _ => by simp [hG y u, hK6]⟩)) i⟩) h2
  obtain ⟨γ, u, _, rfl, rfl⟩ := B.sep x hx q hq ⟨t, t0, _root_.funext fun i => by simpa using e (.inl i)⟩
  exact g2 ((l γ u _ hx).trans (mul_eq_zero_of_right _ (by simpa [t0, hK6] using e (.inr ()))))

end PureShimura2.LinearGroup.ThetaProductConstruction
