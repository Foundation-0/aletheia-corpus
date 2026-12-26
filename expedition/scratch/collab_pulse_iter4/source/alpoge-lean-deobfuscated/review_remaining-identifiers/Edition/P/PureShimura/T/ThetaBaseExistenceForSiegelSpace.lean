/- Reading edition
Proves curve differentiability and that proportional theta derivatives force vanishing
curve derivatives, then combines many analytic hypotheses to establish existence of theta
bases with matching.
-/

import P.PureShimura.S.SiegelTangentEmbedding
import P.PureShimura.T.ThetaFunctionBaseStructure
import P.Siegel.T.ThetaPeriodicityAndCongruenceTransfer
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.ResidueSubspaceFamily
open Matrix Complex HermitianTransfer.B PureShimura2.HasLocalProductExpansion Filter Topology Metric
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex LayeredIndex SubFamily IsInfinitesimallySymplectic siegelProof hcLe2 den thetaConstantAtLevel exceptionRateNNReal diagonal_equalizer_stable NonzeroScalarProportional)
open Siegel2.CongruenceAndGaloisLifting (gatherAt matrix_congr_iff_exists_smul matrix_congr_of_dvd symplectic_val_mul_inv)
variable {g : ℕ} {κ : Type}

theorem hMax2 [Fintype κ] {x : κ → ℂ} (h : x ≠ 0) : ∃ c, x c ≠ 0 ∧ ‖x‖ ≤ ‖x c‖ := by
  have : Nonempty κ := (Function.ne_iff.1 h).nonempty
  obtain ⟨c, a⟩ := Finite.exists_max fun i => ‖x i‖
  have b := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 a
  exact ⟨c, norm_pos_iff.1 ((norm_pos_iff.2 h).trans_le b), b⟩
theorem mem_roots_map_of_eval_eq_zero {ε a b : ℝ} {e : ℕ} (e0 : e ≠ 0) (ε0 : 0 < ε) (a0 : 0 ≤ a) (exists_injective_family_of_distinct_fibers : 0 ≤ b) (h : ε * a ^ e ≤ b ^ e) :
    min ε 1 * a ≤ b := le_of_pow_le_pow_left₀ e0 exists_injective_family_of_distinct_fibers (by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right ((pow_le_of_le_one (lt_min ε0 one_pos).le (min_le_right _ _) e0).trans
    (min_le_left _ _)) (by positivity)).trans h)
theorem proportional_of_mul_eq_mul {x y : κ → ℂ} {a a' : ℂ} (a0 : a ≠ 0) (a1 : a' ≠ 0) (h : ∀ i, y i * a' = x i * a) : NonzeroScalarProportional x y :=
  ⟨a / a', div_ne_zero a0 a1, funext fun i => show y i = a / a' * x i by rw [div_mul_eq_mul_div, eq_div_iff a1, h, mul_comm]⟩
theorem denominator_mul_inv_height_pow_le {f : ℂ → κ → ℂ} (G : ℂ → ℂ) (hf : ∀ i, DifferentiableAt ℂ (fun t => f t i) 0) (hg : DifferentiableAt ℂ G 0)
    (hStepAux5 : G 0 ≠ 0) {s : ℂ} (h : ∀ i, deriv (fun t => f t i * G t) 0 = s * (f 0 i * G 0)) (i : κ) :
    deriv (fun t => f t i) 0 = (s - deriv G 0 / G 0) * f 0 i := by
  have : deriv (fun t => f t i) 0 * G 0 + f 0 i * deriv G 0 = s * (f 0 i * G 0) :=
    ((hf i).hasDerivAt.mul hg.hasDerivAt).deriv.symm.trans (h i)
  refine mul_right_cancel₀ hStepAux5 ?_
  linear_combination this + f 0 i * div_mul_cancel₀ (deriv G 0) hStepAux5
theorem differentiable_comp_curve {D : Datum2} {y f} (a : D.LocalModelGrowth y) (h : D.IsHolomorphicAtIdentity f) : DifferentiableAt ℂ (fun t => f (y t)) 0 :=
  let ⟨_, p, q⟩ := h
  ((p.comp (differentiableOn_pi.2 a.1) fun t u => ⟨_, a.2.1 t u, rfl⟩).congr fun t u =>
    q _ (a.2.1 t u)).differentiableAt (ball_mem_nhds 0 one_pos)
theorem intCast_mulVec_eq {e : ℕ} (a : ℂ) (x : κ → ℂ) (i c : κ) :
    a * ∏ l, x ((Fin.cons i fun _ => c : Fin (e + 1) → κ) l) = x i * (a * x c ^ e) := by
  simp [Fin.prod_univ_succ, mul_left_comm]

theorem degree_le_of_bounded_shear (t0 : Siegel2.ThetaTranslationAndLevelMonotonicity) (u : ℕ → MatrixFamily g ℤ) {M : ℕ} (hM : 0 < M) : ∃ (ρ : LayeredIndex g M → LayeredIndex g M) (ζ : LayeredIndex g M → ℂ), ∀ σ x x',
    Siegel2.IsConjugateAtLevel σ u (2 * M ^ 2) x x' → ∃ k : ℂ, k ≠ 0 ∧ ∀ c, σ (thetaConstantAtLevel M x c) = k * (ζ c * thetaConstantAtLevel M x' (ρ c)) := by
  have red : ∀ w : SymplecticIndex g → ℤ, ∃ (c : LayeredIndex g M) (ζ : ℂ), ∀ τ : CoordinateFamily g, (exceptionRateNNReal τ fun i => (w i : ℚ) / M) = ζ * thetaConstantAtLevel M τ c := by
    intro w
    have a : ∀ i, 0 ≤ w i % M := fun i => Int.emod_nonneg _ (by omega)
    have b : ∀ i, w i % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
    refine ⟨fun i => ⟨(w i % M).toNat, by have := a i; have := b i; omega⟩, _, fun τ =>
      Eq.trans ?_ ((t0 g).1 τ _ fun i => w i / M)⟩
    congr 1; funext i
    have m0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have e := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv (w i) M)
    rw [← Int.cast_natCast (w i % M).toNat, Int.toNat_of_nonneg (a i), ← e]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
  choose ρ ζ hρ using fun c : LayeredIndex g M => red (u (2 * M ^ 2) *ᵥ fun i => ((c i : ℕ) : ℤ))
  refine ⟨ρ, ζ, fun σ x x' ⟨v, mv, intCast_mulVec_eq⟩ => mv.val.imp fun k a => ⟨a.1, fun c => ?_⟩⟩
  have := a.2 M _ (by positivity) dvd_rfl fun i => ((c i : ℕ) : ℤ)
  simp only [Int.cast_natCast] at this
  rw [← hρ, ← Siegel2.CongruenceAndGaloisLifting.theta_eq_of_congr_two_mul_level_sq t0 x' hM (w' := v (2 * M ^ 2) *ᵥ fun i => ((c i : ℕ) : ℤ)) fun i => ?_]
  · exact this
  · rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (intCast_mulVec_eq i j).mul_right _
theorem curve_deriv_zero_of_theta_proportional {M c 𝒯} (B : Siegel2.Base g M c 𝒯) {x : ℂ → Fin g → Fin g → ℂ} (d : DifferentiableAt ℂ x 0)
    (m : ∀ᶠ r in 𝓝 (0 : ℂ), of (x r) ∈ siegelProof g) {s : ℂ}
    (h : ∀ i, deriv (fun r => thetaConstantAtLevel M (of (x r)) i) 0 = s * thetaConstantAtLevel M (of (x 0)) i) : HasDerivAt x 0 0 := by
  have d1 := d.hasDerivAt
  generalize deriv x 0 = Δ at d1
  have m0 := m.self_of_nhds
  have en := fun i j => hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j
  have hyPolar : ∀ i j, Δ j i = Δ i j := fun i j =>
    ((en j i).congr_of_eventuallyEq (m.mono fun r u => u.1.apply j i)).unique (en i j)
  have l : HasDerivAt (fun r : ℂ => x 0 + r • Δ) Δ 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (x 0)
  have hAddZeroSmul : x 0 = x 0 + (0 : ℂ) • Δ := by rw [zero_smul, add_zero]
  have e : ∀ r : ℂ, Siegel4.HasPermutationExpansion.hyPolar (x 0 + r • Δ) = of (x 0 + r • Δ) := fun r => Matrix.ext fun i j => by
    have : x 0 j i = x 0 i j := m0.1.apply i j
    simp only [Siegel4.HasPermutationExpansion.hyPolar, of_apply, Pi.add_apply, Pi.smul_apply, this, hyPolar i j]
    ring
  have ev : ∀ᶠ r : ℂ in 𝓝 0, of (x 0 + r • Δ) ∈ siegelProof g :=
    (l.continuousAt.eventually (Siegel4.HasPermutationExpansion.eventually_symmetrize_mem (by rw [e, ← hAddZeroSmul]; exact m0))).mono fun r u => e r ▸ u
  obtain rfl : Δ = 0 := B.theta_tangent_eq_zero_of_proportional _ m0 (of Δ) s (Matrix.ext hyPolar) fun i =>
    have f := (B.holomorphic i _ m0).hasFDerivWithinAt
    (f.comp_hasDerivAt_of_eq 0 l ev hAddZeroSmul).deriv.trans ((f.comp_hasDerivAt 0 d1 m).deriv.symm.trans (h i))
  exact d1

theorem main_assembly3 (grading_rep : Siegel2.FrobeniusGradingExists) (a2 : Siegel2.SecondAuxIndex) (st : Siegel2.ModularAndThetaFormPowerComparison) (lc : Siegel2.LocalLogApproximationAndSeparation) (t0 : Siegel2.ThetaTranslationAndLevelMonotonicity) (c0 : Siegel2.ArithmeticComputability) (hSizeBound9 : Siegel2.ConjugateExistenceAtEveryLevel) (hSum8 : Siegel2.AnalyticUniformization.hLambdaBounds)
    (hMem8 : Siegel2.AnalyticUniformization.ThetaModerateGrowth) (coordForm : HermitianTransfer.AnalyticFrameCoordinates) (fr : LocalStructureStatement) (lv : F.CanonicalHeights2) : thetaBaseExistenceWithMatching := fun g D _ π s T is M m0 hMCondition => by
  classical
  obtain ⟨b, rfl, h⟩ := exists_basis_of_siegelModel s
  have l1 := Siegel2.complex_structure_properties
  have hAuxResult := Siegel2.gram_bounds
  replace is := isSiegelCorrespondence_iff_block.1 is
  obtain ⟨N, 𝒯, hMDvdN, hLevelData⟩ : ∃ N 𝒯, M ∣ N ∧ Siegel2.GradingRep g N 𝒯 :=
    let ⟨M₀, a, q⟩ := grading_rep g; let ⟨𝒯, r⟩ := q (M₀ * M) (mul_pos a m0) (Dvd.intro _ rfl); ⟨_, 𝒯, Dvd.intro_left _ rfl, r⟩
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 hLevelData
  obtain ⟨e, e0, -, hEProperty⟩ := st g N 𝒯 hLevelData
  replace lc := lc g N 𝒯 hLevelData
  obtain ⟨levelWitness, -, _, c', _, -, -, -, -, -, B⟩ := hLevelData
  obtain ⟨t, ht⟩ : ∃ t : Vec2 D.n ℝ → CoordinateFamily g, ∀ τ ∈ siegelProof g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : Vec2 D.n ℝ → Prop}, (∀ τ ∈ siegelProof g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, q0, h2⟩ := h.wt ht fr coordForm
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : SubFamily g →* IntGL D.n, (∀ β, IsAut2 D.L D.y₀ (Φ β)) ∧ ∀ β, AuxiliaryBounds b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.exists_aut_of_symplectic hAuxResult
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).model_hom_ext_of_projection h.inj (symplectic_val_mul_inv _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (diagonal_equalizer_stable g N).map Φ ≤ D.level2 M := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D M).1 _).2 ⟨f1 β, sameValueAt_iff_reduce_eq2.2 (((f2 β).reduce2 M).model_hom_ext_of_projection (w' := gatherAt M β⁻¹.1) (h.basisCombination_injective_zmod m0)
      (by rw [← map_mul, symplectic_val_mul_inv, map_one]) fun x => ?_)⟩
    rcases B.hLiftCongr β u with a | a <;> rw [matrix_congr_iff_exists_smul.1 (matrix_congr_of_dvd (hMDvdN.mul_left 2) a)] <;> simp
  have nm : ∀ i, (fun y => thetaConstantAtLevel N (t y) i) ∈ HasLocalProductExpansion.hFinMod D := fun i => h.hFinMod ht fr coordForm (f := fun τ => thetaConstantAtLevel N τ i) (B.holomorphic i)
    (Siegel4.ThetaZerosAsModularZeros.polyBounded_norm_theta hSum8 hMem8 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ siegelProof g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  refine ⟨(diagonal_equalizer_stable g N).map Φ, p * e, Fin (r + 1) → LayeredIndex g N, inferInstance, fun y I => H y ^ (p * e) * ∏ l, thetaConstantAtLevel N (t y) (I l),
    ⟨⟨mul_pos p0 e0, m0, hMCondition, ⟨le, ⟨fun z => ?_⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (prod_mem_subring fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩, fun σ y y' u mk => ?_⟩
  · refine (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (diagonal_equalizer_stable g N))).index_ne_zero ?_
    rw [Subgroup.index_comap]
    refine Subgroup.relIndex_eq_zero_of_le_right (fun γ u => ?_) z
    obtain ⟨β, a⟩ := h.exists_symplectic_of_aut hAuxResult l1 (isAut_unipotent_real lv u)
    exact ⟨β, Units.ext ((f2 β).model_hom_ext_of_projection h.inj (symplectic_val_mul_inv _) a)⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    obtain ⟨c, c1, -⟩ := hMax2 (n0 τ m)
    have w := (hEProperty 1 _ (MvPolynomial.isHomogeneous_X ℂ c)).inv β u τ m
    simp only [MvPolynomial.eval_X, a, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at w
    beta_reduce
    rw [← h.act2 hAuxResult (f2 β) m, ht τ m, ht _ (Siegel2.CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms hAuxResult β m), a]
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
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.act2 hAuxResult (f2 β) m⟩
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
    obtain ⟨K, k1_2, hKCondition2, hKProperty⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (k1_2 v), hKCondition2.image_of_continuousOn (pc.mono k1_2), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := hKProperty S u x v (mem_roots_map_of_eval_eq_zero r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := hMax2 (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → LayeredIndex g N => H (π x) ^ (p * e) * ∏ l, thetaConstantAtLevel N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (thetaConstantAtLevel N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (Siegel2.ratIndicator N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖thetaConstantAtLevel N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.act2 hAuxResult (f2 β) (k1_2 v')⟩
  · obtain ⟨auxWitness, τ, _, w, ⟨τ₁, v, β, m, -, hBetaProperty⟩, -, -, a⟩ := (is σ y y' u).1 mk
    obtain ⟨ρ, ζ, a1⟩ := degree_le_of_bounded_shear t0 v levelWitness
    obtain ⟨ρ', ζ', -, -, a2⟩ := B.mono β⁻¹
    obtain ⟨v', m', hVProperty⟩ := (c0 g _ _ _ _ m).1
    have o : 0 < 2 * N ^ 2 := by positivity
    refine ⟨of fun I I' => if (fun l => ρ'.symm (ρ (I l))) = I' then ∏ l, ζ (I l) * ζ' (ρ'.symm (ρ (I l))) else 0, ind fun x' z' => ?_⟩
    obtain ⟨x, hXProperty⟩ := hSizeBound9 g _ _ _ _ m' _ o _ (Siegel2.CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms hAuxResult β⁻¹ z')
    replace hXProperty := ((hVProperty _ o).2.2 _ _).2 hXProperty
    obtain ⟨k, hKCondition, a1⟩ := a1 σ _ _ hXProperty
    obtain ⟨z, z0, a2⟩ := a2 x' z'
    replace z0 : z ≠ 0 := fun y => pow_ne_zero _ (((hAuxResult g).2.1 β⁻¹).2 x' z').1 (by rw [← z0, y, zero_pow (by positivity)])
    obtain ⟨v₁, m₁, c₁⟩ := hXProperty
    have e₁ : IsLevelTwist σ x x' fun K => β.1 * v₁ K := ⟨_, v₁, β, m₁, (Siegel2.CongruenceAndGaloisLifting.arithmetic_action_inv_apply2 hAuxResult β z').symm, fun _ _ => rfl⟩
    obtain ⟨u₁, a₁⟩ := e₁.orbit_eq_exp_image hAuxResult c0 hSizeBound9 h.toAuxVar2
    have k1_2 : ∀ K, K ∣ M → frameZeroSet K (u₁ K) = frameZeroSet K (u K) := fun K d => by
      have K0 := Nat.pos_of_dvd_of_pos d m0
      have d' : K ∣ 2 * N ^ 2 := (((d.trans hMDvdN).trans (dvd_pow_self N two_ne_zero))).mul_left 2
      obtain ⟨_, i⟩ := e₁.exists_inverse_mod2 hAuxResult c0 hSizeBound9 K0
      refine (a₁ K K0).model_hom_ext_of_projection (h.basisCombination_injective_zmod K0) i ?_
      rw [map_mul, matrix_congr_iff_exists_smul.1 (m₁.action_entry_compatible K _ o d'), matrix_congr_iff_exists_smul.1 (matrix_congr_of_dvd d' c₁), ← matrix_congr_iff_exists_smul.1 (m.action_entry_compatible K _ o d'), ← map_mul, ← hBetaProperty K K0]
      exact a K K0
    refine ⟨π x, ⟨u₁, (is _ _ _ _).2 ⟨sameValueAt_iff_reduce_eq2.2 ((k1_2 3 hMCondition).trans (sameValueAt_iff_reduce_eq2.1 auxWitness)), _, _, _, e₁, rfl, rfl, a₁⟩, sameValueAt_iff_reduce_eq2.2 (k1_2 M dvd_rfl)⟩,
      proportional_of_mul_eq_mul (pow_ne_zero (p * e) (h2 x' z').1) (mul_ne_zero ((map_ne_zero σ).2 (pow_ne_zero (p * e) (h2 x m₁.src).1))
        (pow_ne_zero (r + 1) (mul_ne_zero hKCondition z0))) fun I => ?_⟩
    have a3 : ∀ c, σ (thetaConstantAtLevel N x c) = k * z * (ζ c * ζ' (ρ'.symm (ρ c)) * thetaConstantAtLevel N x' (ρ'.symm (ρ c))) := fun c => by
      rw [a1, ← ρ'.apply_symm_apply (ρ c), a2, ρ'.apply_symm_apply]
      ring
    simp only [mulVec, dotProduct, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_mul, map_prod,
      ht x' z', ht x m₁.src, a3]
    simp only [Finset.prod_mul_distrib, Fin.prod_const]
    ring

end PureShimura2.LinearGroup.ResidueSubspaceFamily
