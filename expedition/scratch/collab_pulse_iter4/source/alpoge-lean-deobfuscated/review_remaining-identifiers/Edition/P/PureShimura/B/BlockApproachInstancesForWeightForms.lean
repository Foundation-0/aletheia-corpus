/- Reading edition
Provides approach instances for exponential blocks and states, with effective exponents,
the existence of weighted automorphic forms whose size at a point is bounded below.
-/

import P.PureShimura.T.ThetaSeriesDominantTermBounds
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.E.EffectiveKernelAndThreeTermBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
local instance (priority := 500) PureShimuraBounds2.WeightedTensor.instLinearApproach {Sₜ SourceSpace} {IndexType2 : Type} {weightFn4 : IndexType2 → ℝ} {n : IndexType2 → ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weightFn4 fun idx9 => delta% PureShimura2.SubdataAndModularForms.U.e2 (n idx9)) SourceSpace] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weightFn4 fun idx9 => PureShimura2.SubdataAndModularForms.U.e2 (n idx9)) SourceSpace := instApprox
local instance (priority := 500) PureShimuraBounds2.WeightedTensor.instWeightedApproach {Sₜ SourceSpace} {IndexType2 : Type} {weightFn4 : IndexType2 → ℝ} {n : IndexType2 → ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weightFn4 fun idx9 => delta% PureShimura2.SubdataAndModularForms.U.hIdem4 (n idx9)) SourceSpace] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weightFn4 fun idx9 => PureShimura2.SubdataAndModularForms.U.hIdem4 (n idx9)) SourceSpace := instApprox
local instance PureShimuraBounds2.WeightedTensor.e2BlockApproach {Sₜ SourceSpace} {n : ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (delta% PureShimura2.SubdataAndModularForms.U.e2 n)) SourceSpace] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (PureShimura2.SubdataAndModularForms.U.e2 n)) SourceSpace := instApprox
local instance PureShimuraBounds2.WeightedTensor.expTwoPiIBlockApproach {Sₜ SourceSpace} {n : ℕ} [instApprox : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (delta% PureShimura2.SubdataAndModularForms.U.hIdem4 n)) SourceSpace] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (PureShimura2.SubdataAndModularForms.U.hIdem4 n)) SourceSpace := instApprox
set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.G.I
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.U Filter Topology
open W (FrameworkConditions norm2 isIrreducibleDatum)
open NormedSpace (exp)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear)
open scoped N.NilpotentOrbitDegeneration
open Complex hiding exp
open P (base_point_mem_domain)
open H (dist_sq_le_of_segment blockMinGram_pos isAut_of_mem_congruence)
variable {D : Datum2} {γ : IntGL D.n}
theorem exists_bounded_weight_form (inner_frame_apply_eq_matrix_sum : ModularFunctionBounds.BoundedThetaSetupExists) (nu : NumericalDomainBounds) (hKernel7 : IntegralKernelBasisBounds) (hDescent6 : CellEigenstructureBounds) (scaleChain : poincareSeriesConvergence) (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 11) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 11) PureShimuraBounds2.WeightedTensor.Condition fun (k : ℕ) => 0 < k ∧ ∀ D : Datum2, D.n ≤ n → isIrreducibleDatum D →
    ∃ Φ : ℕ → Vec2 D.n ℝ → ℝ, ∀ T M y x h, CellAssignment D T 1 y x h → 3 ∣ M → T ^ c ≤ M → ∃ E, D.IsAutomorphicForm M k E ∧
      1 ≤ 2 * (norm2 D k E y * √(SubdataAndModularForms.rho2 D y x ^ k)) ∧ ∀ u ∈ D.X, ‖E u‖ ≤ Φ T u := by
  obtain ⟨c₁, -, hDescent6⟩ := hDescent6 n
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (n + 1) ^ n := ⟨_, rfl⟩
  try have hHeightEq5 := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.eq hν
  obtain ⟨c₂, hCTwo⟩ := effective_integral_kernel_bound hKernel7 n ν c₁
  obtain ⟨a, e, co⟩ := effective_three_term_bound nu n ν c₂
  obtain ⟨c₀, -, nu⟩ := nu n
  obtain ⟨ζ, hZeta⟩ := lattice_tsum_bound
  obtain ⟨c', hc⟩ : ∃ c', c' = (2 * (1 * n * 2 + c₀) + 2) * ((e + 1) * (ν * ν) + 1) := ⟨_, rfl⟩
  try have hHeightEq5 := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.eq hc
  obtain ⟨m, hm⟩ : ∃ m, m = (e + 1) * (2 * (ν * ν) + (c' + 1)) := ⟨_, rfl⟩
  try have hHeightEq5 := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.eq hm
  have m1 : 2 * (ν * ν) + (c' + 1) ≤ m := hm ▸ Nat.le_mul_of_pos_left _ e.succ_pos
  have hExponentProductLeM : (e + 1) * (2 * (ν * ν) + 1) ≤ m := hm ▸ Nat.mul_le_mul_left _ (by omega)
  refine ⟨(a + 1 * n * 2) * m + ζ * (ν * ν) + 1 + 1, 2 * m, by omega, fun D l sp => ?_⟩
  obtain ⟨C₀, C1, hCZeroBound⟩ := exists_quadratic_bound D
  refine ⟨fun T u => (T ^ a * ((C₀ * (1 + ‖u‖) ^ 2) ^ (1 * n)) ^ 2 / blockMinGram D u) ^ m * 2 ^ (ζ * (ν * ν)), fun T M y x h S hSSpec hParam => ?_⟩
  obtain ⟨P, -, -, -, K, -⟩ := exists_reduction_data2 S
  have hx := K.1
  have t := K.2.1
  obtain ⟨s, τ, κ, Y, hScaleSpec, hCoordSpec, t1, t2⟩ := H.uniform_genus_bound_of_auxiliaries hx S.pt.2.2.1
  obtain ⟨b, hB, hBSpec⟩ := (hDescent6 D l T 1 y x h s τ κ one_pos S hScaleSpec).2.2.1
  obtain ⟨p1, p2⟩ := mem_traceOrthogonalCenter_and_ad_mem one_pos S hScaleSpec
  obtain ⟨g, N, hNBound, g1, g2, hRest11⟩ := change_support_weight_bound cayley_param_bijection lie_domain_chart_structure H.idealUnit dist_sq_le_of_segment D b x _ hB
  have N2 := hNBound.trans l
  have hFunCardLeNu : Fintype.card (Fin N → Fin D.n) ≤ ν := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hν]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right n.succ_pos N2)
  obtain ⟨d, W, hWidthBound, hDistBound, hWeights, hScaleLe, hAddBound⟩ := hCTwo D T N _ x P b.N l N2 hFunCardLeNu K hBSpec
  obtain ⟨d0, wK, hWeightBound, hRest11⟩ := hRest11 d W hWeights hScaleLe hAddBound
  have hProdCardLeNuSq : Fintype.card (Fin d × (Fin N → Fin D.n)) ≤ ν * ν := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul hWidthBound hFunCardLeNu
  have pt : ∀ u ∈ D.X, ∀ (F : SquareMatrix D.n ℝ) (Q : IntGL D.n) L ℓ γ, IsAut2 D.L D.y₀ γ → (∀ j, 𝐐[D, u] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1) →
      EntriesBounded2 L ℓ → 0 ≤ ℓ → (W * rho2 (Fin N) γ.1).map (Int.castRingHom ℝ) * (rho2 (Fin N) F * L) =
        (W * rho2 (Fin N) γ.1).map (Int.castRingHom ℝ) * rho2 (Fin N) (hgZero2 ℝ Q) →
      T ≤ T ^ a * ℓ ^ 2 / blockMinGram D u * ‖D.idx5 (g * domainActionMatrix D γ) u‖ ^ 2 ∧ EntriesBounded2 ((W * rho2 (Fin N) γ.1 * rho2 (Fin N) Q.1).map (Int.castRingHom ℝ))
        ((T ^ a * ℓ ^ 2 / blockMinGram D u * ‖D.idx5 (g * domainActionMatrix D γ) u‖ ^ 2) ^ (e + 1)) := fun u mu F Q L ℓ γ ia hF hL hEll eL => by
    obtain ⟨σ, p, k, R, hSigmaNonneg, hRootBound, rk, hKSpec, hR, e1, e2, hTensorPairingBound⟩ := hRest11 u mu γ ia
    replace eL := (Matrix.map_mul.trans (congrArg _ (map_rho2 _ Q.1))).trans eL.symm
    have cr : ∀ A : Matrix (Fin d) (Fin N → Fin D.n) ℤ, (A.map (Int.castRingHom ℝ)).map ofRealHom = A.map (Int.castRingHom ℂ) :=
      fun A => Matrix.ext fun _ _ => ofReal_intCast _
    exact co D T x P N d _ l N2 hFunCardLeNu hWidthBound d0 K hDistBound _ F p k L R ℓ σ _ _ u mu hF hL hEll (blockMinGram_pos mu) hSigmaNonneg hRootBound rk hKSpec hR (vecMul_injective_mul_rho (vecMul_injective_mul_rho hScaleLe γ) Q)
      (by rw [eL, e1, Matrix.smul_mul, Matrix.mul_assoc _ _ L])
      (by rw [← cr, eL, Matrix.map_mul, cr, e2, Matrix.smul_mul, Matrix.mul_assoc _ _ L, Matrix.mul_assoc R, ← Matrix.map_mul]) hTensorPairingBound
  have hInjective : ∀ γ γ' Q : IntGL D.n, W * rho2 (Fin N) γ.1 * rho2 (Fin N) Q.1 = W * rho2 (Fin N) γ'.1 * rho2 (Fin N) Q.1 →
      D.idx5 (g * domainActionMatrix D γ) = D.idx5 (g * domainActionMatrix D γ') := fun γ γ' Q e => funext fun u => (hWeightBound _ _ 1 (by
    have := congrArg (·.map (Int.castRingHom ℂ) * rho2 (Fin N) (Q⁻¹.1.map (Int.castRingHom ℂ))) e
    simp only [Matrix.map_mul, map_rho2, Matrix.mul_assoc, rho_mul_rho_inv3, mul_one] at this
    exact this.trans (one_smul _ _).symm) u).trans (one_mul _)
  have hAuxEstimate := fun u (mu : u ∈ D.X) γ ia => (exists_simultaneous_diagonalization4 (T := 0) (hodgeMetric_posDef2 (mem_periods_of_mem_domain mu)) (by simp)).elim fun F q => q.elim fun F' q =>
    q.elim fun _ q => pt u mu F 1 _ _ γ ia (form_basis_eq_one q.1 q.2.1) (tensor_power_entry_bound (hCZeroBound u mu).1.2.1 N2 (entriesBounded_frame_mul (hCZeroBound u mu).1 q.2.1)) (by positivity)
      (by rw [← tensorPow_mul2, ← mul_assoc, q.1, one_mul])
  have T1 : (1 : ℝ) ≤ T := by linarith
  obtain ⟨ι, γ, i₁, hGammaAux, invGamma, hTrace, hGammaBounds⟩ := tensorEval dist_sq_le_of_segment scaleChain M (k := 2 * m) (degreeBoundCondition_of_intMatrix_entriesBounded _ hProdCardLeNuSq (fun _ _ => hInjective _ _ 1) (r := 2 * (1 * n * 2 + c₀))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := a) T1) (one_le_pow₀ (n := 1 * n * 2 + c₀) C1)) fun u mu => ⟨_, by
      have hNu := (nu D l u mu _ base_point_mem_domain).2.2.1
      rw [SubdataAndModularForms.rho2, A.point_map_basepoint_one dist_sq_le_of_segment mu, block_min_gram_base_point dist_sq_le_of_segment, norm_one, one_pow, div_one, mul_one] at hNu
      refine (div_le_iff₀ (blockMinGram_pos mu)).2 ((le_mul_of_one_le_right (by positivity) (hNu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg zero_le_one ((domainPairMatrix_eq_quadForm _ _).ge.trans' ((height_bound_of_offdiag base_point_mem_domain).nonneg8 _))) (hCZeroBound u mu).2 _) (blockMinGram_pos mu).le))).trans_eq ?_)
      generalize 1 + ‖u‖ = s
      ring, fun γ ia => (hAuxEstimate u mu γ ia).imp_left T1.trans⟩) (by omega)
  have hInj : ∀ Q : IntGL D.n, Function.Injective fun i (p : Fin d × (Fin N → Fin D.n)) =>
      (W * rho2 (Fin N) (γ i).1 * rho2 (Fin N) Q.1) p.1 p.2 := fun Q i j q => invGamma i j (hInjective _ _ Q (Matrix.ext fun a b => congrFun q (a, b)))
  refine ⟨_, hTrace, ?_, fun u mu => ?_⟩
  swap
  · have q := fun i => hAuxEstimate u mu _ (isAut_of_mem_congruence (hGammaAux i))
    have o := fun i => one_le_pow₀ (n := e + 1) (T1.trans (q i).1)
    exact hZeta _ _ _ _ _ _ _ hProdCardLeNuSq (hInj 1) (pow_nonneg (div_nonneg (mul_nonneg (pow_nonneg T.cast_nonneg _) (sq_nonneg _)) (blockMinGram_pos mu).le) _)
      fun i => ⟨o i, fun p => (q i).2 p.1 p.2,
      (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (o i)) _)) (o i)).trans (translateWitt t (q i).1 hExponentProductLeM)⟩
  clear hAuxEstimate hCZeroBound nu co hCTwo hDescent6 hRest11 hDistBound hWeights hScaleLe hAddBound hTrace
  have hPointEq := S.pt.2.2.2
  rw [← hPointEq] at t1
  have hy := t1.1
  have gy := blockMinGram_pos hy
  obtain ⟨χ, hχ⟩ := annihilator_eigen_of_center (p := Fin d) (κ := Fin N) p1
  have re : hasFamilySizeWithAdvice D (exp (ad D.L ℝ h)) := exp_ad_preserves_domain D h
  have k1_2 : ‖D.idx5 g y‖ ^ 2 = Real.exp χ ^ 2 * blockMinGram D y := by
    have k1_2 := congrArg norm (hWeightBound ((exp (ad D.L ℝ h)).map ofRealHom) 1 (Real.exp χ) (by
      rw [← map_rho2, rho_one, Matrix.mul_one, show W.map (Int.castRingHom ℂ) = (W.map (Int.castRingHom ℝ)).map ofRealHom from
        Matrix.ext fun _ _ => (ofReal_intCast _).symm, ← Matrix.map_mul, show _ * rho2 _ _ = Real.exp χ • W.map (Int.castRingHom ℝ) from
        funext fun k => vecMul_tensorPow_exp_of_eigen (congrFun (hχ _ wK) k)]
      exact Matrix.ext fun _ _ => ofReal_mul _ _) x)
    have k2 := A.norm_sq_scaledPeriod_mul_gram re hx
    rw [show D.idx5 (g * Matrix.map _ ofRealHom) x = _ from A.point_map_mul_real re hx g, ← hPointEq, norm_mul, norm_mul, mul_one, norm_real,
      Real.norm_of_nonneg (Real.exp_pos χ).le] at k1_2
    rw [← hPointEq] at k2
    refine mul_right_cancel₀ (blockMinGram_pos hx).ne' ?_
    generalize ‖realScaledPeriod D _ x‖ = J, ‖D.idx5 g y‖ = j, ‖D.idx5 g x‖ = i at k1_2 k2 g2
    linear_combination (blockMinGram D y * (j * J + Real.exp χ * i)) * k1_2 - j ^ 2 * k2 + Real.exp χ ^ 2 * blockMinGram D y * g2
  obtain ⟨F, F', δ, f1, f2, hDeltaSpec⟩ := exists_simultaneous_diagonalization4 (hodgeMetric_posDef2 (mem_periods_of_mem_domain hx)) (ad_transpose_twisted_killing (mem_periods_of_mem_domain hx) ((mem_pp_iff_anti_fixed (mem_periods_of_mem_domain hx)).1 S.pt.2.2.1))
  have sp := fun i => pt y hy (exp (ad D.L ℝ h) * F) P (diagonal (fun I => if ∑ j, δ (I j) < χ then 0 else Real.exp (-∑ j, δ (I j))) *
    rho2 (Fin N) (F' * hgZero2 ℝ P)) (Real.exp (-χ) * T ^ (1 * n)) _ (isAut_of_mem_congruence (hGammaAux i)) (fun j => by
      rw [← mulVec_mulVec, hPointEq, hodge_form_aut_invariant re.1, form_basis_eq_one f1 f2]) (fun I J => by
      rw [diagonal_mul, abs_mul]
      refine mul_le_mul ?_ (tensor_power_entry_bound t N2 (entriesBounded_frame_mul K f2) I J) (abs_nonneg _) (Real.exp_pos _).le
      split_ifs with q
      exacts [abs_zero.trans_le (Real.exp_pos _).le, (Real.abs_exp _).trans_le (Real.exp_le_exp.2 (neg_le_neg (not_lt.1 q)))])
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg T.cast_nonneg _)) (by
      rw [show rho2 (Fin N) (hgZero2 ℝ P) = rho2 (Fin N) F * rho2 (Fin N) (F' * hgZero2 ℝ P) by rw [← tensorPow_mul2, ← mul_assoc, f1, one_mul],
        show exp (ad D.L ℝ h) * F = F * diagonal fun i => Real.exp (δ i) by
          rw [hDeltaSpec, ← inv_eq_right_inv f1, Matrix.exp_conj _ _ (.of_mul_eq_one _ f1), Matrix.exp_diagonal, inv_eq_right_inv f1, mul_assoc,
            mul_eq_one_comm.1 f1, mul_one, Pi.exp_def, Real.exp_eq_exp_ℝ],
        tensorPow_mul2 F, show rho2 (Fin N) (diagonal _) = _ from tensor_prod_diagonal _, Matrix.map_mul, map_rho2]
      simp only [← Matrix.mul_assoc]
      refine congrArg (· * _) (Matrix.ext fun a I => ?_)
      rw [mul_diagonal, mul_diagonal, ← Real.exp_sum]
      split_ifs with q
      · exact (mul_zero _).trans (low f1 hDeltaSpec hχ (fun w m μ l z a => annihilator_stable (p2 μ l z a) m) wK (congruenceSubgroup_mem_real inner_frame_apply_eq_matrix_sum sp hSSpec (hGammaAux i)) a I q).symm
      · rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
  have k2 : T ^ a * (Real.exp (-χ) * T ^ (1 * n)) ^ 2 / blockMinGram D y * ‖D.idx5 (g * domainActionMatrix D (γ i₁)) y‖ ^ 2 = T ^ (a + 1 * n * 2) := by
    rw [(hGammaBounds y hy).1, k1_2, Real.exp_neg, pow_add, pow_mul _ _ 2]
    clear * - gy
    field_simp
  have cg : ∀ i, (W * rho2 (Fin N) (γ i).1 * rho2 (Fin N) P.1).map (Int.castRingHom (ZMod M)) =
      (W * rho2 (Fin N) P.1).map (Int.castRingHom (ZMod M)) := fun i => by
    rw [Matrix.map_mul, Matrix.map_mul, map_rho2, show (γ i).1.map (Int.castRingHom (ZMod M)) = Matrix.map 1 (Int.castRingHom (ZMod M)) from
      Matrix.ext fun a b => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((((canonical_heights_holds3 D M).1 _).1 (hGammaAux i)).2 a b)).symm, ← map_rho2,
      rho_one, ← Matrix.map_mul, Matrix.mul_one, ← Matrix.map_mul]
  have hApply := hermitianDomain2 (hZeta _ _ _ _ · · · hProdCardLeNuSq (hInj P)) t (hGammaBounds y hy).2.of_norm (fun i => ⟨(sp i).1, fun p => ⟨(sp i).2 p.1 p.2,
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun ((cg i₁).trans (cg i).symm) p.1) p.2)⟩⟩) (hInj P) k2 hExponentProductLeM
      (by exact_mod_cast hParam)
  have hRatioNonneg : 0 ≤ SubdataAndModularForms.rho2 D y x := div_nonneg (mul_pos gy (blockMinGram_pos hx)).le (sq_nonneg _)
  have hNormSqPos : 0 < ‖D.idx5 g y‖ ^ 2 := k1_2 ▸ mul_pos (pow_pos (Real.exp_pos χ) 2) gy
  rw [norm2, mul_comm 2 m, pow_mul (blockMinGram D y), pow_mul (SubdataAndModularForms.rho2 D y x), Real.sqrt_sq (pow_nonneg gy.le _), Real.sqrt_sq (pow_nonneg hRatioNonneg _), mul_assoc,
    ← mul_pow, ← mul_assoc, mul_comm m 2]
  refine le_trans ?_ (mul_le_mul hApply (pow_le_pow_left₀ hNormSqPos.le (upperRay hB hCoordSpec t1 t2 g1 g2) m)
    (pow_nonneg hNormSqPos.le _) ((norm_nonneg _).trans hApply))
  rw [(hGammaBounds y hy).1, norm_div, norm_one, norm_pow, pow_mul, one_div_mul_cancel (pow_pos hNormSqPos m).ne']
end PureShimura2.EntrywiseAnalyticAt.G.I
