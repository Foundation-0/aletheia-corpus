/- Reading edition
Combines modular comparison, local log estimates and Siegel action inputs to produce theta
base data built from products of theta constants, and assembles hypotheses into a closed
pullback statement.
-/

import P.Shimura.M.MixedShimuraInputPackages
import P.PureShimura.T.ThetaBaseExistenceForSiegelSpace
import P.PureShimura.T.ThetaBasesToPermutationExpansion

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.ResidueSubspaceFamily
open Matrix Complex HermitianTransfer.B PureShimura2.HasLocalProductExpansion Filter Topology Metric
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex LayeredIndex SubFamily IsInfinitesimallySymplectic siegelProof hcLe2 den thetaConstantAtLevel exceptionRateNNReal diagonal_equalizer_stable NonzeroScalarProportional)
open Siegel2.CongruenceAndGaloisLifting (gatherAt matrix_congr_iff_exists_smul matrix_congr_of_dvd symplectic_val_mul_inv)
theorem exists_theta_product (a2 : Siegel2.SecondAuxIndex) (st : Siegel2.ModularAndThetaFormPowerComparison) (lc : Siegel2.LocalLogApproximationAndSeparation) (hSum8 : Siegel2.AnalyticUniformization.hLambdaBounds) (hMem8 : Siegel2.AnalyticUniformization.ThetaModerateGrowth) (coordForm : HermitianTransfer.AnalyticFrameCoordinates) (fr : LocalStructureStatement) (lv : F.CanonicalHeights2) {g N D ρ π 𝒯}
    (s : IsSiegelModel D ρ π) (base_ad_cube_mul_vec : 3 ∣ N) (hFrame27 : Siegel2.GradingRep g N 𝒯) : ∃ (Λ : _) (k r : ℕ) (H : _ → ℂ) (t : _ → CoordinateFamily g), (∀ τ ∈ siegelProof g, t (π τ) = τ) ∧
      (∀ y ∈ D.X, H y ≠ 0) ∧ ThetaBaseData D N Λ k fun y (I : Fin r → LayeredIndex g N) => H y * ∏ l, thetaConstantAtLevel N (t y) (I l) := by
  classical
  obtain ⟨b, rfl, h⟩ := exists_basis_of_siegelModel s
  have l1 := Siegel2.complex_structure_properties
  have hBase := Siegel2.gram_bounds
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 hFrame27
  obtain ⟨e, e0, -, hEProperty⟩ := st g N 𝒯 hFrame27
  replace lc := lc g N 𝒯 hFrame27
  obtain ⟨levelWitness, -, _, c', _, -, -, -, -, -, B⟩ := hFrame27
  obtain ⟨t, ht⟩ : ∃ t : Vec2 D.n ℝ → CoordinateFamily g, ∀ τ ∈ siegelProof g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : Vec2 D.n ℝ → Prop}, (∀ τ ∈ siegelProof g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, q0, h2⟩ := h.wt ht fr coordForm
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : SubFamily g →* IntGL D.n, (∀ β, IsAut2 D.L D.y₀ (Φ β)) ∧ ∀ β, AuxiliaryBounds b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.exists_aut_of_symplectic hBase
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).model_hom_ext_of_projection h.inj (symplectic_val_mul_inv _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (diagonal_equalizer_stable g N).map Φ ≤ D.level2 N := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D N).1 _).2 ⟨f1 β, sameValueAt_iff_reduce_eq2.2 (((f2 β).reduce2 N).model_hom_ext_of_projection (w' := gatherAt N β⁻¹.1) (h.basisCombination_injective_zmod levelWitness)
      (by rw [← map_mul, symplectic_val_mul_inv, map_one]) fun x => ?_)⟩
    rcases B.hLiftCongr β u with a | a <;> rw [matrix_congr_iff_exists_smul.1 (matrix_congr_of_dvd (dvd_mul_left N 2) a)] <;> simp
  have nm : ∀ i, (fun y => thetaConstantAtLevel N (t y) i) ∈ HasLocalProductExpansion.hFinMod D := fun i => h.hFinMod ht fr coordForm (f := fun τ => thetaConstantAtLevel N τ i) (B.holomorphic i)
    (Siegel4.ThetaZerosAsModularZeros.polyBounded_norm_theta hSum8 hMem8 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ siegelProof g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  refine ⟨(diagonal_equalizer_stable g N).map Φ, p * e, r + 1, fun y => H y ^ (p * e), t, ht, fun y m => (H0 y m).1,
    ⟨mul_pos p0 e0, levelWitness, base_ad_cube_mul_vec, ⟨le, ⟨fun z => ?_⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (prod_mem_subring fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩
  · refine (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (diagonal_equalizer_stable g N))).index_ne_zero ?_
    rw [Subgroup.index_comap]
    refine Subgroup.relIndex_eq_zero_of_le_right (fun γ u => ?_) z
    obtain ⟨β, a⟩ := h.exists_symplectic_of_aut hBase l1 (isAut_unipotent_real lv u)
    exact ⟨β, Units.ext ((f2 β).model_hom_ext_of_projection h.inj (symplectic_val_mul_inv _) a)⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    obtain ⟨c, c1, -⟩ := hMax2 (n0 τ m)
    have w := (hEProperty 1 _ (MvPolynomial.isHomogeneous_X ℂ c)).inv β u τ m
    simp only [MvPolynomial.eval_X, a, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at w
    beta_reduce
    rw [← h.act2 hBase (f2 β) m, ht τ m, ht _ (Siegel2.CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms hBase β m), a]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
    rw [show z ^ (r + 1) = ((den β.1 τ).det ^ q) ^ e by
      rw [hr, pow_mul, mul_right_cancel₀ (pow_ne_zero _ c1) w, pow_right_comm], pow_mul, ← mul_assoc, ← mul_pow, (h2 τ m).2 β _ (f2 β)]
    ring
  · obtain ⟨c, c1, -⟩ := hMax2 (n0 τ m)
    have a' : ∀ i, thetaConstantAtLevel N τ' i * (H (π τ') ^ (p * e) * thetaConstantAtLevel N τ' c ^ r) = thetaConstantAtLevel N τ i * (z * (H (π τ) ^ (p * e) * thetaConstantAtLevel N τ c ^ r)) :=
      fun i => by
        have := congrFun a (Fin.cons i fun _ => c)
        simp only [Pi.smul_apply, smul_eq_mul, intCast_mulVec_eq, ht τ m, ht τ' m'] at this
        rw [this, mul_left_comm]
    have hStepAux5 := mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (p * e) (h2 τ m).1) (pow_ne_zero r c1))
    obtain ⟨β, u, rfl⟩ := B.sep τ m τ' m' (proportional_of_mul_eq_mul hStepAux5 (right_ne_zero_of_mul ((a' c).trans_ne (mul_ne_zero c1 hStepAux5))) a')
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.act2 hBase (f2 β) m⟩
  · have o := H0 _ (a.2.1 0 (mem_ball_self one_pos))
    obtain ⟨c, c1, -⟩ := hMax2 (n0 _ o.2)
    exact im y a (curve_deriv_zero_of_theta_proportional B (x := fun r => t (y r)) (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      differentiable_comp_curve a (h.partitionEntropy ht fr coordForm i j).1) (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (H0 _ (a.2.1 r u)).2)
      (denominator_mul_inv_height_pow_le (f := fun r => thetaConstantAtLevel N (t (y r))) (fun x => H (y x) ^ (p * e) * thetaConstantAtLevel N (t (y x)) c ^ r) (fun i => differentiable_comp_curve a (nm i).1)
        (((differentiable_comp_curve a h1.1).pow _).mul ((differentiable_comp_curve a (nm c).1).pow r)) (mul_ne_zero o.1 (pow_ne_zero r c1))
        fun i => by simpa only [intCast_mulVec_eq] using w (Fin.cons i fun _ => c)))
  · obtain ⟨S, u, a⟩ := B.ratIndicator τ m
    have ev : ∀ y, MvPolynomial.eval (fun I : Fin (r + 1) → LayeredIndex g N => H y ^ (p * e) * ∏ l, thetaConstantAtLevel N (t y) (I l))
        (∏ i ∈ S, MvPolynomial.X fun _ => i) = (H y ^ (p * e)) ^ 4 ^ g * Siegel2.ratIndicator N S (t y) ^ (r + 1) := fun y => by
      simp only [map_prod, MvPolynomial.eval_X, Fin.prod_const]
      rw [Finset.prod_mul_distrib, Finset.prod_const, B.card S u, Finset.prod_pow, Siegel2.ratIndicator]
    obtain ⟨l, hl⟩ := (taggedConsistencyRows ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.basisCombination_injective)
    have pc : ContinuousOn π (siegelProof g) := ((l.continuous_of_finiteDimensional.comp_continuousOn (l1 g).2.2.1).const_smul
      (2 : ℝ)⁻¹).congr fun x v => by
        change _ = (2 : ℝ)⁻¹ • l (hcLe2 x)
        rw [h.hcLe2 x v, map_smul, inv_smul_smul₀ two_ne_zero]
        exact (LinearMap.congr_fun hl _).symm
    refine ⟨4 ^ g, ∏ i ∈ S, MvPolynomial.X fun _ => i, by positivity, ?_, (ev _).trans_ne (mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (h2 τ m).1)) (pow_ne_zero _ (by rw [ht τ m]; exact a))), fun ε ε0 => ?_⟩
    · rw [← B.card S u, Finset.card_eq_sum_ones]
      exact .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    obtain ⟨K, k1_2, k2, hKProperty⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (k1_2 v), k2.image_of_continuousOn (pc.mono k1_2), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := hKProperty S u x v (mem_roots_map_of_eval_eq_zero r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := hMax2 (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → LayeredIndex g N => H (π x) ^ (p * e) * ∏ l, thetaConstantAtLevel N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (thetaConstantAtLevel N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (Siegel2.ratIndicator N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖thetaConstantAtLevel N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.act2 hBase (f2 β) (k1_2 v')⟩
end PureShimura2.LinearGroup.ResidueSubspaceFamily
namespace MixedShimura3.keyEstimate
open PureShimura2 MvPolynomial Finset
theorem eval_smul_of_is_homogeneous {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, mul_sum]
  exact sum_congr rfl fun m u => by
    simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [← h (mem_support_iff.1 u), mul_left_comm, Finsupp.weight_apply]; simp [Finsupp.sum]
theorem is_homogeneous_fin_prod {κ : Type} {n d : ℕ} {f : Fin n → MvPolynomial κ ℂ} (h : ∀ i, (f i).IsHomogeneous d) : (∏ i, f i).IsHomogeneous (n * d) := by
  simpa using IsHomogeneous.prod univ f (fun _ => d) fun i _ => h i
theorem mixed_coordinate_statement_holds (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (wp : LinearGroup.thetaBaseProductProperty) (wz : LinearGroup.thetaClosedSetsProperty) (st : Siegel2.ModularAndThetaFormPowerComparison) (hSum8 : Siegel2.AnalyticUniformization.hLambdaBounds) (hMem8 : Siegel2.AnalyticUniformization.ThetaModerateGrowth) (coordForm : HermitianTransfer.AnalyticFrameCoordinates) :
    ClosedPullbackFromCombinedDomain := fun g => (a.b.frobBase g).imp fun _ h => ⟨h.1, fun M m0 l r 𝔲 𝒟 base_ad_cube_mul_vec B κ _ θ 𝒯 b W c => by
  classical
  obtain ⟨_, _, G⟩ := h.2 M m0 l
  obtain ⟨Λ, k, n, H, t, ht, H0, w⟩ := LinearGroup.ResidueSubspaceFamily.exists_theta_product a.G.f.hSecondAux2 st a.G.f.hLocalLogApprox hSum8 hMem8 coordForm x.height_condition_of_subgroup_vanishing x.lv B.sum_single_mul_eq base_ad_cube_mul_vec G.grading_rep
  obtain ⟨k', w'⟩ := LinearGroup.ThetaProductConstruction.exists_theta_base_of_base x.loc b m0 base_ad_cube_mul_vec
  obtain ⟨_, w⟩ := wp _ _ _ _ B.levelPowerOperator_prod _ _ _ _ _ _ _ _ _ w w'
  obtain ⟨T, s, e⟩ := wz _ _ _ _ _ _ w W ⟨c.1, Set.Subset.antisymm (fun _ ⟨γ, u, v⟩ => c.2.le ⟨γ, ((x.lv _ 3).1 γ).2 ((((x.lv _ M).1 γ).1 u).imp_right
    fun o i j => (Int.natCast_dvd_natCast.2 base_ad_cube_mul_vec).trans (o i j)), v⟩)
    fun z u => ⟨1, one_mem _, z, u, by simp [act2]⟩⟩
  have X : ∀ q ∈ B.X r, B.π (MixedShimura2.tau2 q.1) ∈ B.IsDirectSumDecomposition.X := fun q u => B.sum_single_mul_eq.2.2.2.2.1.1 u.1.2
  refine ⟨{f ∈ _ | ∀ q ∈ B.X r, B.flipFirstBlock q ∈ W → f q = 0}, Set.sep_subset _ _, Set.ext fun p => and_congr_right fun u =>
    ⟨fun v f o => o.2 p u v, fun v => e.ge ⟨(B.levelPowerOperator_prod.2.1 _ _).2 ⟨X p u, u.2⟩, fun f o => ?_⟩⟩⟩
  obtain ⟨d, P, hP, -, rfl⟩ := s o
  obtain ⟨γ, m, hStepAux5, g1⟩ := 𝒟.gen p.1 u.1 (univ.image fun c => Finsupp.single (none, c) 1) (by
    simp [MixedShimura2.IsWeightCompatible, MixedShimura2.pairIndicator])
  choose j hj using fun c => g1 _ (mem_image_of_mem _ (mem_univ c))
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (b.model.ne _ u.2)
  obtain ⟨a₀, a0⟩ := Function.ne_iff.1 (𝒟.model.ne _ u.1)
  have k1_2 : ∀ q ∈ B.X r, ∀ c, ∏ l, 𝒟.θ q.1 (j c l) = Siegel2.thetaConstantAtLevel M (MixedShimura2.tau2 q.1) c * γ.prod fun k e => MixedShimura2.co M q.1 k ^ e := fun q u c => by
    rw [← (((a.b.hB1 g r).1 _ u.1).2.2.2 M (none, c)).2]
    exact (Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ => pow_add _).trans (by
      rw [← hj, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _]; simp)
  have k2 : ∀ q ∈ B.X r, (H (B.π (MixedShimura2.tau2 q.1)) ^ k') ^ d * eval (MixedDatum.stateAt 𝒟.θ θ q) (aeval (fun I : (Fin k' → Fin n → _) × (Fin k → κ) =>
      ((∏ i, ∏ l, ∏ o, .X (j (I.1 i l) o, i₀)) * ∏ i, .X (a₀, I.2 i) : MvPolynomial _ ℂ)) P) =
      ((((γ.prod fun k e => MixedShimura2.co M q.1 k ^ e) * θ q.2 i₀ ^ m) ^ n) ^ k' * 𝒟.θ q.1 a₀ ^ k) ^ d * eval (LinearGroup.stateAt B.e (fun x (I : Fin k' → Fin n → _) =>
        ∏ i, H x * ∏ l : Fin n, Siegel2.thetaConstantAtLevel M (t x) (I i l)) (fun x (I : Fin k → κ) => ∏ i, θ x (I i)) (B.flipFirstBlock q)) P := fun q u => by
    rw [show ∀ x G, eval x (aeval G P) = eval (fun I => eval x (G I)) P from fun _ _ => eval₂Hom_bind₁ _ _ _ _, ← eval_smul_of_is_homogeneous hP, ← eval_smul_of_is_homogeneous hP]
    refine congrArg (eval · P) (funext fun I => ?_)
    simp [MixedDatum.stateAt, LinearGroup.stateAt, MixedDatum.flipFirstBlock, LinearGroup.prob, prod_mul_distrib, k1_2 q u, show (t fun i => B.π (MixedShimura2.tau2 q.1) i) = MixedShimura2.tau2 q.1 from ht _ u.1.2]
    ring
  generalize hQ : (aeval _ P : MvPolynomial (Fin 𝒟.n × κ) ℂ) = Q at k2
  have q0 : eval (MixedDatum.stateAt 𝒟.θ θ p) Q = 0 := v (fun q => eval (MixedDatum.stateAt 𝒟.θ θ q) Q) ⟨⟨_, Q, hQ ▸ hP.aeval _ fun I => (is_homogeneous_fin_prod fun _ => is_homogeneous_fin_prod fun _ =>
    is_homogeneous_fin_prod fun _ => isHomogeneous_X _ _).mul (is_homogeneous_fin_prod fun _ => isHomogeneous_X _ _), fun _ => trivial, rfl⟩, fun q u z => (mul_eq_zero.1
      ((k2 q u).trans (mul_eq_zero_of_right _ ((e.le z).2 _ o)))).resolve_left (pow_ne_zero _ (pow_ne_zero _ (H0 _ (X q u))))⟩
  exact (mul_eq_zero.1 ((k2 p u).symm.trans (mul_eq_zero_of_right _ q0))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _
    (pow_ne_zero _ (mul_ne_zero (prod_ne_zero_iff.2 fun k v => pow_ne_zero _ (hStepAux5 k v)) (pow_ne_zero _ i0)))) (pow_ne_zero _ a0)))⟩
theorem closedPullback_of_inputs (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) (st : Siegel2.ModularAndThetaFormPowerComparison) (hSum8 : Siegel2.AnalyticUniformization.hLambdaBounds) (hMem8 : Siegel2.AnalyticUniformization.ThetaModerateGrowth) (coordForm : HermitianTransfer.AnalyticFrameCoordinates) : ClosedPullbackFromCombinedDomain :=
  mixed_coordinate_statement_holds a x y.wp y.wz st hSum8 hMem8 coordForm
end MixedShimura3.keyEstimate
