/- Reading edition
Defines a rank inequality predicate at a scale η for projection families and shows that
bounded height inputs produce such a scale equal to an inverse of a growth function.
-/

import P.PureShimura.G.GroundAlgebraRationalFibers
import P.SpecialPoints.L.LocalApproximationCoreStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.ProjectionRank
open Matrix NormedSpace SubmoduleModel PureShimura2.L PureShimura2.scaleFactor5.SpanProjection Module
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData isIrreducibleDatum FrameworkConditions Pair AdmissibleExtension ExponentVector)
open SubdataAndModularForms (hPolar GaussianFiltrationData)
open SubdataAndModularForms.A
open ScalarDescent (tensor2 mem_kernelImage_iff rank_eq_rank_mul_add_finrank_meet linearCombo slotDegree exp_pair_mem aeval_pair_mem3)

variable {D₀ : Datum2} {m₀ : ℕ} (ρ₀ : Fin D₀.n → SquareMatrix m₀ ℚ) (backMap a₀ : SquareMatrix m₀ ℚ) (z₀ : SquareMatrix m₀ ℝ) (y₀ : Vec2 D₀.n ℝ) (t₀ : Fin 2 → SquareMatrix D₀.n ℚ)
  (e₀ : Fin 2 → SquareMatrix m₀ ℚ)
def frobeniusPower (η : ℝ) : Prop := ∀ D ι X t m ρ ψ a z e q, AdmissibleExtension D₀ D ι X X → ExponentVector D ι t₀ t → HasLocalFactorNetwork (m := m) ρ ψ a z (reindexRat ι y₀) t e X q →
  shareChannel ρ ψ a z ι ρ₀ backMap a₀ z₀ e₀ e X → ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x,
    (∀ i, SubdataAndModularForms.neatCompatibleMonoid D B (α i) ∧ l i * α i = α i * t i ∧ HasIntertwiningLift ρ ψ a (realSquareMatrix (α i)) (e i) (e' i)) →
      SubdataAndModularForms.nearTwistedFixedPoint D (reindexRat ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
theorem rank_statement_eq_exists_scale : rankDropBound = ∀ D₀ m₀ ρ₀ backMap a₀ z₀ y₀ t₀ e₀, GaussianFiltrationData (D := D₀) (m := m₀) ρ₀ backMap a₀ y₀ z₀ t₀ e₀ → ∃ η > 0, frobeniusPower ρ₀ backMap a₀ z₀ y₀ t₀ e₀ η := rfl
theorem rank_gap_of_bounded_inputs (pos : GlobalPositivityFromOnePoint) {F : ℕ → ℕ} (inducedMap : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) (eta : PureShimuraBounds2.TorusRealizesGoodSet.LocalImmersionStatement F) {R : ℕ} (b : PureShimuraBounds2.ScaleAtLeast65536 R) (sl : PureShimuraBounds2.TorusRealizesGoodSet.BoxRow R D₀) (hMLeR : m₀ ≤ R)
    (ay : PureShimuraBounds2.hasBoundedCoords ℝ R y₀) (al : PureShimuraBounds2.hasBoundedCoords ℝ R (fun i => realSquareMatrix (ρ₀ i), realSquareMatrix backMap, realSquareMatrix a₀, fun i => realSquareMatrix (t₀ i), fun i => realSquareMatrix (e₀ i)))
    (d : GaussianFiltrationData ρ₀ backMap a₀ y₀ z₀ t₀ e₀) : 0 < F R ∧ frobeniusPower ρ₀ backMap a₀ z₀ y₀ t₀ e₀ (F R : ℝ)⁻¹ := by
  have hFPos : 0 < F R := ((ack_pos 6 _).trans_eq (Function.iterate_succ_apply' (ack 6) 8 R).symm).trans_le (inducedMap.le R)
  obtain ⟨p, mp, p0, pp, hη⟩ := eta D₀ m₀ ρ₀ backMap a₀ y₀ z₀ t₀ e₀ R b sl hMLeR ay al d
  have hFPosReal : (0 : ℝ) < F R := Nat.cast_pos.2 hFPos
  simp only [← le_inv_mul_iff₀ hFPosReal] at hη
  have hInvPos := inv_pos.2 hFPosReal
  refine ⟨hFPos, ?_⟩
  generalize (F R : ℝ)⁻¹ = η at hη hInvPos
  clear eta inducedMap b sl ay al
  rintro D ι X t m ρ ψ a z e q quarterMin ex r ⟨κ, hKappaSpec, -⟩ B T α l e' x hα ⟨-, -, h, hAux, hkLe⟩
  have q₀ := d.pair.1
  have q₁ := r.pair.1
  have k₀ := pos _ _ _ _ _ _ _ _ _ d
  have gc := fun {x y} => commute_of_mem_ground (κ := κ) (x := x) (y := y) (fun b => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (a := a₀) b.2 (by
    rintro _ (rfl | ⟨j, rfl⟩); exacts [rfl, (q₀.lie j j).2.2])).symm) fun b => (hKappaSpec b).1
  have on : ∀ x, Commute (realSquareMatrix a₀) x → ∃ y, (x, y) ∈ realGraphSubalgebra κ := fun x c => by
    obtain ⟨w, u, rfl⟩ := Algebra.adjoin_le (S := (realGraphSubalgebra κ).map (AlgHom.fst ℝ _ _)) (by
      rintro _ ⟨b, u, rfl⟩; exact ⟨_, pair_mem_groundAlgebra κ ⟨b, Algebra.subset_adjoin u⟩, rfl⟩) (mem_adjoin_of_commute_a q₀ k₀ d.hCommutant2 c.symm)
    exact ⟨_, u⟩
  have hAdjoinLift : ∀ c ∈ Algebra.adjoin ℝ {realSquareMatrix a₀}, ∃ c' ∈ Algebra.adjoin ℝ {realSquareMatrix a}, (c, c') ∈ realGraphSubalgebra κ := fun c u => by
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ _).le u
    exact ⟨_, Algebra.adjoin_le (Set.singleton_subset_iff.2 (ScalarDescent.ratMatrix_mem_adjoin ((hKappaSpec ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩).2.2.2.2.2 rfl).1))
      (Polynomial.aeval_mem_adjoin_singleton ℝ _), aeval_pair_mem3 (pair_mem_groundAlgebra κ ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩) Q⟩
  have ge : ∀ i, (realSquareMatrix (e₀ i), realSquareMatrix (e i)) ∈ realGraphSubalgebra κ := fun i => by
    obtain ⟨w, u⟩ := on _ (hFactorEq2 q₀ i).symm
    obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨b, v, -⟩ := exists_rat_preimage_of_mem u φ
    have : b.1 = e₀ i := v.trans (Matrix.ext fun j k => LinearMap.congr_fun hφ (e₀ i j k))
    exact this ▸ (hKappaSpec b).2.2.2.1 i this ▸ pair_mem_groundAlgebra κ b
  have hMultiplicityPairMem : ∀ u, (rhoCombination ρ₀ u, rhoCombination ρ (realMatrix ι *ᵥ u)) ∈ realGraphSubalgebra κ := fun u => by
    rw [show rhoCombination ρ (realMatrix ι *ᵥ u) = _ from ScalarDescent.repCombination_mulVec ρ (realMatrix ι) u, rhoCombination, prod_mk_sum]
    exact sum_mem fun j _ => (realGraphSubalgebra κ).smul_mem (x := (_, _)) (by
      have := pair_mem_groundAlgebra κ ⟨ρ₀ j, Algebra.subset_adjoin (.inr ⟨j, rfl⟩)⟩
      rwa [(hKappaSpec _).2.2.1 j rfl, realSquareMatrix_sum_smul] at this) _
  obtain ⟨p', hLiftMemAdjoin, gp⟩ := hAdjoinLift p mp
  have hLiftIdempotent : p' * p' = p' := sub_eq_zero.1 (eq_zero_of_zero_pair_mem (by simpa only [Prod.mk_mul_mk, Prod.mk_sub_mk, pp, sub_self] using sub_mem (mul_mem gp gp) gp))
  obtain ⟨ε, Y, pm, hYMemAdjoin, hY, P0⟩ : ∃ ε Y, adjointProjector D ε ∧ Y ∈ Algebra.adjoin ℝ {realSquareMatrix a} ∧ (∀ u, rhoCombination ρ (ε *ᵥ u) = Y * rhoCombination ρ u) ∧ p' * Y ≠ 0 := by
    obtain ⟨n, ε, pm, s1, -⟩ := exists_orthogonal_projector_decomposition D
    obtain ⟨-, -, -, ht⟩ := ScalarDescent.hat (R := ℝ) q₁
    choose Y hYMemAdjoin hY using fun j => ht (ε j) (E.Estimates31.mem_centralizer_iff3.2 fun x => ((pm j).1 x).symm)
    by_contra! z
    obtain ⟨B, hB⟩ := ScalarDescent.exists_partition_of_unity q₁ r.pair.2.2 r.hCommutant2 r.cut.1.1
    obtain rfl : p' = 0 := ScalarDescent.lie_statement_of_inputs hB fun u => by
      rw [← one_mulVec u, ← s1, sum_mulVec, map_sum, Finset.mul_sum, zero_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [hY j u, ← mul_assoc, z _ _ (pm j) (ScalarDescent.mem_adjoin_of_mem_adjoin_mul_self (hYMemAdjoin j)) (hY j), zero_mul]
    refine p0 (eq_zero_of_forall_linearForm_map_eq_zero fun φ => by_contra fun n => ?_)
    obtain ⟨b, u, v⟩ := exists_rat_preimage_of_mem gp φ
    refine r.pair.2.1 ?_
    obtain ⟨b', i⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft ℚ b)).1 (fun _ _ h => Subtype.ext
      ((u ▸ kerFixedField q₀.cm.2.2.2.1 (ScalarDescent.map_functional_mem_adjoin φ mp) n).mul_left_cancel (congrArg Subtype.val h))) 1
    rw [← one_mul a, ← map_one κ, ← i, LinearMap.mulLeft_apply, map_mul, v, Matrix.map_zero _ φ.map_zero, zero_mul, zero_mul]
  obtain ⟨s, S⟩ := exists_scaling_of_adjointProjector quarterMin pm
  have hMulMem := mul_mem hLiftMemAdjoin hYMemAdjoin
  let 𝓡 := projectedGraphSubalgebra κ (p' * Y) fun w u => (commute_of_mem_adjoin (gc u).2.symm hMulMem).symm
  have le : ∀ {w}, w ∈ realGraphSubalgebra κ → w ∈ 𝓡 := fun u => ⟨_, u, rfl⟩
  have r1 : (p, 1) ∈ 𝓡 := ⟨p', gp, by rw [mul_one, mul_assoc, ← commute_of_mem_adjoin (commute_of_mem_adjoin rfl hLiftMemAdjoin).symm hYMemAdjoin, ← mul_assoc, hLiftIdempotent]⟩
  have r2 : ∀ x, (rhoCombination ρ₀ (s *ᵥ x), rhoCombination ρ x) ∈ 𝓡 := fun x => ⟨_, hMultiplicityPairMem _, by
    rw [mul_assoc, mul_assoc, ← hY, ← hY, mulVec_mulVec, mulVec_mulVec, S.hOrderAux]⟩
  have all := indicator2 (D := D) (P := fun g => ∃ g₀ ∈ FrameworkConditions D₀, ∃ A₀ A, Lift ρ₀ backMap a₀ g₀ A₀ ∧ Lift ρ ψ a g A ∧ s * g = g₀ * s ∧
      g₀ * (1 - s * (ε * realMatrix ι)) = 1 - s * (ε * realMatrix ι) ∧ (A₀, A) ∈ 𝓡 ∧ (A₀⁻¹, A⁻¹) ∈ 𝓡)
    ⟨1, one_mem_component, 1, 1, one7, one7, by simp, one_mul _, one_mem _, by rw [inv_one, inv_one]; exact one_mem _⟩
    fun g x ⟨g₀, m₀, A₀, A, u₀, u, a1, a2, a3, hActionSpec⟩ => ⟨_, mul_mem_component (exp_ad_mem_component _) m₀, _, _, mul24 (lift_exp_ad q₀ (s *ᵥ x)) u₀, mul24 (lift_exp_ad q₁ x) u,
      mul_mem (exp_pair_mem (S := slotDegree s) (section_mul_ad pm S x)) (show (g₀, g) ∈ slotDegree s from a1), by
      have := exp_pair_mem (S := slotDegree (1 - s * (ε * realMatrix ι))) (x := ad D₀.L ℝ (s *ᵥ x)) (y := 0) (show _ = _ by rw [mul_zero, mul_sub, ad_mul_section_proj S, mul_one, sub_self])
      rw [mul_assoc, a2, ← show _ = exp _ * _ from this, exp_zero, mul_one], mul_mem (exp_pair_mem (r2 x)) a3, by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.exp_neg, ← Matrix.exp_neg]; exact mul_mem hActionSpec (exp_pair_mem (neg_mem (r2 x)))⟩
  obtain ⟨H, uH⟩ := exists_lift11 q₁ h hAux
  have hTransformedMem := fun i => mul_mem_component (inv_mem_component hAux) (hα i).1.2.1
  choose g₀ m₀ A₀ A u₀ u a1 a2 a3 hActionSpec using fun i => all _ (hTransformedMem i)
  have rk := hη g₀ A₀ fun i => ⟨m₀ i, u₀ i, fun v => by
    have ce : ∀ {D : Datum2} {ω} {t : SquareMatrix D.n ℚ}, IsAdCompatible D ω → (∀ ω ∈ boundedIntegralGeneratorData D, ω * t = t * ω) → realSquareMatrix t * ω = ω * realSquareMatrix t := fun c k =>
      (Submodule.span_le (p := (Subalgebra.centralizer ℝ {realSquareMatrix _}).toSubmodule)).2 (by
        rintro _ ⟨ω, u, rfl⟩ _ rfl; exact Commute.map (k ω u).symm ratMatrixToRealHom) (mem_span_rational_commutant c) _ rfl
    rw [curve_valuation_ratio_cases S.hOrderAux S.isFormula_set_eq (ce pm.1 (ex i).2) (by
      rw [← Matrix.mul_assoc, ce pm.1 (ex i).2, Matrix.mul_assoc, Matrix.mul_assoc]
      exact congrArg (HMul.hMul ε) ((ratMatrixToReal_mul (t i) ι).symm.trans ((congrArg realMatrix (ex i).1).trans (ratMatrixToReal_mul ι _)))) (ce S.pm.1 (q₀.inv i).2.2.1) (a1 i) (a2 i)
      (exists_bounded_inner_inverse (hTransformedMem i)).1 (exists_bounded_inner_inverse (m₀ i)).2]
    refine quadratic_bound_transfer pm S d.cut.chartData2.2.2.2 r.cut.2.1 hInvPos.le (fun v => ?_) v
    rw [← pairForm_group_invariant hAux, mulVec_mulVec, mul_sub, mul_assoc h⁻¹, ← show realSquareMatrix (l i) * realSquareMatrix (α i) = realSquareMatrix (α i) * realSquareMatrix (t i) from
      (map_mul ratMatrixToRealHom _ _).symm.trans ((congrArg ratMatrixToRealHom (hα i).2.1).trans (map_mul ratMatrixToRealHom _ _)), Matrix.mul_inv_rev,
      nonsing_inv_nonsing_inv _ (isAut_of_mem_component hAux).1.1]
    simpa only [← mul_assoc, (exists_bounded_inner_inverse hAux).1, one_mul, mul_assoc _ (realSquareMatrix (α i)), (exists_bounded_inner_inverse (hα i).1.2.1).1, mul_one] using hkLe i v⟩
  clear hη hkLe all ex quarterMin hKappaSpec
  have hProductCommute := fun i => (((show Commute _ _ from (u₀ i).2.1).mul_left (hFactorEq2 q₀ i)).mul_left (lift_inv2 q₀ (m₀ i) (u₀ i)).2.1).symm
  have hTripleProductMem := fun i => mul_mem (mul_mem (a3 i) (le (ge i))) (hActionSpec i)
  have hConjIntertwine : ∀ i, A i * realSquareMatrix (e i) * (A i)⁻¹ * H⁻¹ = H⁻¹ * realSquareMatrix (e' i) := fun i => by
    obtain ⟨C, hCCondition, c⟩ := (hα i).2.2
    have v := mul24 (lift_inv2 q₁ (hTransformedMem i) (u i)) (mul24 (lift_inv2 q₁ hAux uH) hCCondition)
    rw [(exists_bounded_inner_inverse (hTransformedMem i)).2] at v
    have := commute_of_mem_adjoin (hFactorEq2 q₁ i) (mem_adjoin_a_of_commute_all r.hCommutant2 v.2.1 fun x => by rw [v.2.2, one_mulVec])
    refine (IsUnit.of_mul_eq_one _ (inv_mul_and_det q₁ hCCondition).2.1).mul_right_cancel ?_
    simp only [mul_assoc] at this ⊢
    rw [this, c, ← mul_assoc, (inv_mul_and_det q₁ (u i)).2.1, one_mul]
  obtain ⟨y₁, y₂, f, c₁, c₂, c₃, e₁, k⟩ := exists_commuting_decomposition (Q := realSquareMatrix backMap * expPeriod ρ₀ z₀ y₀) (a := realSquareMatrix a₀) k₀ (by
      rw [← mul_assoc, transpose_mul_form_neg q₀, neg_mul, mul_assoc, (commute_copyTailWeight q₀ (.refl _) (commute_productMultiplicity_a q₀ y₀).symm).eq, mul_assoc])
    ((kerFixedField q₀.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) d.pair.2).map ratMatrixToRealHom) (hProductCommute 1) ((hProductCommute 0).mul_right (commute_of_mem_adjoin rfl mp)) (by
      rw [mul_assoc, ← mul_assoc p, ← commute_of_mem_adjoin (hProductCommute 0).symm mp, mul_assoc _ p, pp, ← mul_assoc, conj_proj_idempotent q₀ (u₀ 0)]) rk
  obtain ⟨w₁, g₁⟩ := on _ c₁
  obtain ⟨w₂, g₂⟩ := on _ c₂
  obtain ⟨f', g₃⟩ := on _ c₃
  have e₂ := proj_mul_eq_of_mem (y' := 1) (e₁ ▸ add_mem (add_mem (mul_mem (le g₁) (hTripleProductMem 1)) (mul_mem (le g₂) (sub_mem (one_mem _) (mul_mem (hTripleProductMem 0) r1)))) (le g₃) :
    (1, w₁ * (A 1 * realSquareMatrix (e 1) * (A 1)⁻¹) + w₂ * (1 - A 0 * realSquareMatrix (e 0) * (A 0)⁻¹ * 1) + f') ∈ 𝓡) (one_mem 𝓡)
  have hHSpec := inv_mul_and_det q₁ uH
  clear hTripleProductMem hProductCommute rk a1 a2 a3 hActionSpec u₀ m₀ ge hMultiplicityPairMem hα on S pos d k₀ e₁ g₁ g₂ c₁ c₂ c₃ hY r1 gp pm hTransformedMem
  rw [rank_eq_rank_mul_add_finrank_meet (e' 1) (e' 0)]
  refine Nat.add_le_add_left (embed2 r hMulMem P0 (gc g₃).2 uH.2.1 hHSpec.1 (fun b hBMem => ?_) fun v mv => ?_) _
  · let 𝓜 : Submonoid (SquareMatrix m ℝ) := ⟨⟨{b | ∃ c ∈ Algebra.adjoin ℝ {realSquareMatrix a}, ∃ x y, (x, y) ∈ 𝓡 ∧ Commute y (realSquareMatrix a) ∧ b = c * y},
      fun ⟨c, u, x, y, v, w, e⟩ ⟨c', u', x', y', v', w', e'⟩ => ⟨_, mul_mem u u', _, _, mul_mem v v', w.mul_left w', by
        rw [e, e', mul_assoc, ← mul_assoc y, commute_of_mem_adjoin w u', mul_assoc, mul_assoc]; rfl⟩⟩, 1, one_mem _, 1, 1, one_mem _, .one_left _, (one_mul 1).symm⟩
    have : b ∈ (Algebra.adjoin ℝ _).toSubmodule := mem_adjoin_of_commute_a q₁ r.pair.2.2 r.hCommutant2 hBMem.symm
    rw [Algebra.adjoin_eq_span] at this
    refine (Submodule.span_le (p := ((Algebra.adjoin ℝ {realSquareMatrix a}).toSubmodule.map (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f')).comap
      (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f' ∘ₗ LinearMap.mulLeft ℝ f'))).2 (fun b u => ?_) this |>.imp fun _ h => ⟨h.1, h.2.symm⟩
    obtain ⟨c, hCMem, x, y, v, -, rfl⟩ := (Submonoid.closure_le (S := 𝓜)).2 (by
      rintro _ ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
      exacts [⟨_, Algebra.self_mem_adjoin_singleton _ _, 1, 1, one_mem _, .one_left _, (mul_one _).symm⟩,
        ⟨1, one_mem _, _, _, r2 _, commute_productMultiplicity_a q₁ _, ((one_mul _).trans (productMultiplicity_single j)).symm⟩]) u
    obtain ⟨c₀, m₀, e₃⟩ := k x (let ⟨_, w, _⟩ := v; (gc w).1)
    obtain ⟨c', m', w⟩ := hAdjoinLift c₀ m₀
    have := proj_mul_eq_of_mem (y' := c' * f') (e₃ ▸ mul_mem (mul_mem (le g₃) v) (le g₃) : (c₀ * f, f' * y * f') ∈ 𝓡) (mul_mem (le w) (le g₃))
    have hProductRelation := commute_of_mem_adjoin (commute_of_mem_adjoin rfl hMulMem).symm hCMem
    refine ⟨c * c', Subalgebra.mul_mem _ hCMem m', show _ * (c * c' * f') = _ * (f' * (c * y) * f') from ?_⟩
    rw [← mul_assoc f', commute_of_mem_adjoin (gc g₃).2.symm hCMem, mul_assoc c, mul_assoc c, mul_assoc c, ← mul_assoc _ c, ← mul_assoc _ c, hProductRelation, mul_assoc c,
      mul_assoc c, this]
  obtain ⟨v0, v1⟩ := (mem_kernelImage_iff (ratMatrixToRealHom_injective ((map_mul ratMatrixToRealHom _ _).trans ((IsUnit.of_mul_eq_one _ hHSpec.1).mul_left_cancel (by
    rw [← mul_assoc, ← realSquareMatrix_eq_cast, ← hConjIntertwine, mul_assoc, ← hConjIntertwine, ← mul_assoc, conj_proj_idempotent q₁ (u 0)]))))).1 mv
  have ev : ∀ i, (A i * realSquareMatrix (e i) * (A i)⁻¹) *ᵥ H⁻¹ *ᵥ countable_algebraicClosure_rat v = H⁻¹ *ᵥ countable_algebraicClosure_rat (e' i *ᵥ v) := fun i => by
    rw [mulVec_mulVec, hConjIntertwine, ← mulVec_mulVec, ← realMatrix_mulVec_cast]; rfl
  have := congrArg (· *ᵥ H⁻¹ *ᵥ countable_algebraicClosure_rat v) e₂
  simp only [mul_one, ← mulVec_mulVec _ (p' * Y), add_mulVec, ← mulVec_mulVec _ w₁, ← mulVec_mulVec _ w₂, sub_mulVec, one_mulVec, ev, v0, v1,
    sub_self, show countable_algebraicClosure_rat (0 : Vec2 m ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero, zero_add] at this
  exact (mulVec_mulVec _ _ f').symm.trans this

end PureShimura2.ModularFunctionBounds.ProjectionRank
