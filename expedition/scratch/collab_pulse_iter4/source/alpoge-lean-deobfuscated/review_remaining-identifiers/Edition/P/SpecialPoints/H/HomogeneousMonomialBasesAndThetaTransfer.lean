/- Reading edition
Selects linearly independent monomial evaluations spanning all homogeneous evaluations of
a fixed degree and applies them to transfer auxiliary coordinate bounds.
-/

import P.SpecialPoints.E.EffectiveStabilizerBoundFramework
import P.PureShimura.R.RapidTowersAndExplicitRelations
import P.PureShimura.W.WronskianSlashAndTwistedAutomorphy

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.EffectiveStabilizerBounds
open PureShimura2 Setup6 Matrix MvPolynomial PureShimura2.AlgebraicIdempotentExists.Q PureShimura2.ModelValuationsAndHeights.T PureShimura2.Z.logT
open W (IsBoundedAlgebraic HasBoundedRepresentative ExplicitAbc)

theorem exists_homogeneous_monomial_basis {Y : Type} (X : Set Y) {r : ℕ} (θ : Y → Fin r → ℂ) (w : ℕ) : ∃ (r' : ℕ) (μ : Fin r' → Fin r →₀ ℕ), (∀ i, (μ i).degree = w) ∧
    LinearIndependent ℂ (fun i (y : X) => eval (θ y) (monomial (μ i) (1 : ℂ))) ∧ ∀ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous w →
      ∃ x : Fin r' → ℂ, ∀ y ∈ X, eval (θ y) P = x ⬝ᵥ fun i => eval (θ y) (monomial (μ i) 1) := by
  haveI : Finite {μ : Fin r →₀ ℕ // μ.degree = w} := ((Finsupp.finite_of_degree_le w).subset fun _ (h : _ = w) => h.le).to_subtype
  obtain ⟨κ, a, ia, sp, li⟩ := exists_linearIndependent' ℂ fun (μ : {μ : Fin r →₀ ℕ // μ.degree = w}) (y : X) =>
    eval (θ y) (monomial μ.1 (1 : ℂ))
  haveI := Finite.of_injective a ia
  obtain ⟨r', ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨r', fun i => (a (e.symm i)).1, fun i => (a _).2, li.comp _ e.symm.injective, fun P h => ?_⟩
  rw [← e.symm.surjective.range_comp] at sp
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (sum_mem fun μ (m : μ ∈ P.support) =>
    Submodule.smul_mem _ (P.coeff μ) (x := fun y : X => eval (θ y) (monomial μ (1 : ℂ)))
      (Submodule.subset_span ⟨⟨μ, by_contra fun n => mem_support_iff.1 m (h.coeff_eq_zero n)⟩, rfl⟩)))
  refine ⟨x, fun y m => ?_⟩
  have := congrFun hx ⟨y, m⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this
  refine Eq.trans ?_ this.symm
  rw [eval_eq]
  exact Finset.sum_congr rfl fun μ _ => by rw [eval_monomial, one_mul, Finsupp.prod]
theorem homogeneous_eval_integral_relation {Y κ : Type} {X : Set Y} {k : ℕ} {b : Y → κ → ℂ} {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous k) :
    W.Int X Set.univ k (fun y => eval (b y) Q) b := by
  refine ⟨Polynomial.X - Polynomial.C Q, Polynomial.monic_X_sub_C Q, fun m => ⟨?_, fun _ => trivial⟩,
    fun x _ => by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]⟩
  rw [Polynomial.natDegree_X_sub_C]
  rcases m with _ | _ | m
  exacts [by simpa using q.neg, by simpa using isHomogeneous_one _ _, by simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _]

theorem seq2 (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) (S : Scheme2) : thetaComparisonOfDegreeBounds S := by
  rintro D n R R' hR sz ⟨hImageEq, k, hkAux, wt⟩ ⟨c₁, l1, hExponentBound⟩ ⟨c, lc, r, z, hzCondition, hWeightCondition⟩ lR hp
  have kl := killing_det_le_ack hR sz
  have hRLeRPrime : R ≤ R' := (standardProductBasis le_rfl).trans lR
  have hRPrime : ScaleAtLeast65536 R' := hR.trans hRLeRPrime
  refine ⟨c, standardProductBasis (lc.trans hRLeRPrime), r, z, hzCondition, fun w em => ?_⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (proj2 D + 5) ^ c + k + (S.C D).r 3 + 3 := ⟨_, rfl⟩
  have hDeltaBound14 : Δ ≤ A 11 R := hΔ.trans_le (Setup6.ad hR (Setup6.ad hR (Setup6.ad hR (scale2 hR (Setup6.ad hR kl (constantLift hR (by decide))) (standardProductBasis lc)) (standardProductBasis hkAux)) (standardProductBasis hImageEq)) (constantLift hR (by decide)))
  obtain ⟨Ξ, s1, s2⟩ := hWeightCondition ((Δ + 2) ^ c₁)
  have hPowLeAck : (proj2 D + (Δ + 2) ^ c₁ + 5) ^ c ≤ A 20 R := up (scale2 hR (Setup6.ad hR (Setup6.ad hR (up kl) (scale2 hR (Setup6.ad hR hDeltaBound14 (constantLift hR (by decide))) (standardProductBasis l1)))
    (constantLift hR (by decide))) (standardProductBasis lc))
  obtain ⟨-, -, -, hwPos, lw⟩ := em.pos
  obtain ⟨r', μ, m1, hMonomialIndependent, hMonomialSpan⟩ := exists_homogeneous_monomial_basis D.X ((S.C D).θ 3) w
  have hMonomialHomogeneous : ∀ i, (monomial (μ i) (1 : ℂ)).IsHomogeneous w := fun i => isHomogeneous_monomial _ (m1 i)
  have hMonomialEval : ∀ i, D.IsAutomorphicForm 3 (k * w) fun y => eval ((S.C D).θ 3 y) (monomial (μ i) 1) := fun i => (wt.2 _ _).2 ⟨_, hMonomialHomogeneous i, fun _ _ => rfl⟩
  have hRPrimeLeMul : (R' : ℝ) ≤ (w * R' : ℕ) := Nat.cast_le.2 (Nat.le_mul_of_pos_left _ hwPos)
  obtain ⟨d, ρ, d0, hz, t⟩ := hExponentBound D _ 3 w (z D 3) Δ le_rfl (by omega) (coordinateRankEmbedding_mono em (by omega)) k w _ _ r' ((S.C D).θ 3) (z D 3)
    (fun y i => eval ((S.C D).θ 3 y) (monomial (μ i) 1)) Ξ (w * R' : ℕ) (Nat.cast_nonneg _) wt.1 hwPos (by omega) s1 (heightSubmodule.P.automorphic_of_tuple_coord wt) em.coordForm hMonomialIndependent
    (fun f => (wt.2 _ _).trans ⟨fun ⟨P, a, b⟩ => (hMonomialSpan P a).imp fun _ e y m => (b y m).trans (e y m), fun ⟨x, e⟩ =>
      ⟨∑ i, C (x i) * monomial (μ i) 1, IsHomogeneous.sum _ _ _ fun i _ => (hMonomialHomogeneous i).C_mul _, fun y m => by
        rw [e y m, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]⟩⟩)
    (fun i => ⟨homogeneous_eval_integral_relation (hMonomialHomogeneous i), em.int 3 k _ three_pos (mul_comm k w ▸ hMonomialEval i)⟩) (exists_independent_coordinate_subset monoElt em) (fun _ => coordinateRankEmbedding_ne_zero em) fun y m => by
      obtain ⟨n0, s, s0, p⟩ := hp y (ModularFunctionBounds.GaloisTransferData.mono27 (s2 y m).1 hPowLeAck)
      refine ⟨uniformBasisDegreeBound_mono ⟨n0, s, s0, p⟩ hRPrimeLeMul, uniformBasisDegreeBound_mono (s2 y m).2 ((Nat.cast_le.2 (hPowLeAck.trans lR)).trans hRPrimeLeMul), fun o => ?_, s ^ w, pow_ne_zero _ s0,
        fun i => ?_⟩
      · obtain ⟨i, n1⟩ := Function.ne_iff.1 n0
        obtain ⟨x, e⟩ := hMonomialSpan (X i ^ w) (isHomogeneous_X_pow i w)
        exact pow_ne_zero w n1 (by simpa using (e y (s1.1 m)).trans ((congrArg _ o).trans (dotProduct_zero x)))
      · rw [← isHomogeneous_eval_smul (hMonomialHomogeneous i), eval_monomial, one_mul, Finsupp.prod]
        refine W.CramerKernelSpan.mono (W.CramerKernelSpan.abelianProd _ _ _ fun j _ => W.CramerKernelSpan.pow (p j) (μ i j)) (le_of_eq ?_)
        rw [← Finset.sum_mul, ← Nat.cast_sum, ← Nat.cast_mul, ← m1 i, Finsupp.degree_apply]
  have hRhoNeZero : ρ ≠ 0 := by
    rintro rfl
    obtain ⟨i, n1⟩ := Function.ne_iff.1 (coordinateRankEmbedding_ne_zero em EntrywiseAnalyticAt.P.base_point_mem_domain)
    have := (le_of_mem_set (t.2 i) EntrywiseAnalyticAt.P.base_point_mem_domain).2 (.refl ℂ)
    rw [zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin ((S.C D).r 3) → ℂ) = 0 from rfl, norm_zero, zero_pow hwPos.ne', mul_zero] at this
    exact mul_ne_zero d0 (pow_ne_zero _ n1) (norm_le_zero_iff.1 this)
  obtain ⟨τ, e⟩ := IsAlgClosed.exists_pow_nat_eq (ρ⁻¹ ^ w) wt.1
  have t2 := explicit_relation_smul t (σ := fun _ => ρ⁻¹) (τ := fun _ => τ) fun _ => e.symm
  simp only [inv_smul_smul₀ hRhoNeZero] at t2
  have hDeltaLeRPrime : Δ ≤ R' := (up hDeltaBound14).trans lR
  have hPowLeAckRPrime : ((Δ : ℝ) + (w * R' : ℕ) + 2) ^ c₁ ≤ (A 9 R' : ℕ) := by
    exact_mod_cast up (k := 9) (scale2 hRPrime (Setup6.ad hRPrime (Setup6.ad hRPrime (standardProductBasis hDeltaLeRPrime) (segmentProfile (j := 0) hRPrime (show w ≤ R' by omega) le_rfl)) (constantLift hRPrime (by decide)))
      (standardProductBasis (l1.trans hRLeRPrime)))
  exact ⟨τ, d, k, standardProductBasis (hkAux.trans hRLeRPrime), ne_zero_pow wt.1.ne' (e.trans_ne (pow_ne_zero _ (inv_ne_zero hRhoNeZero))), d0, W.CramerKernelSpan.mono hz hPowLeAckRPrime, wt.1,
    explicit_relation_mono ⟨t2.2, t2.1⟩ hPowLeAckRPrime⟩

end PureShimuraBounds2.EffectiveStabilizerBounds
