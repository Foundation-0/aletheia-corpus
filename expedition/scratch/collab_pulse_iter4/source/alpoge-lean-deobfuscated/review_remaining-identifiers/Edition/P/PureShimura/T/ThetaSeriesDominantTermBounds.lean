/- Reading edition
Bounds a single term of a lattice series by twice the whole sum under congruence and
growth hypotheses, and derives counting and weighted form existence results.
-/

import P.PureShimura.G.GramNormalisationAtBasePoint
import P.PureShimura.T.TensorBoundsAndIntegralKernels
import P.PureShimura.U.UpperHalfPlaneBoundsForForms
import P.PureShimura.M.ModularFunctionBoundStatements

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
theorem congruenceSubgroup_mem_real (inner_frame_apply_eq_matrix_sum : ModularFunctionBounds.BoundedThetaSetupExists) (s : isIrreducibleDatum D) {M : ℕ} (d : 3 ∣ M) (h : γ ∈ D.level2 M) : γ.1.map (Int.castRingHom ℝ) ∈ FrameworkConditions D := by
  choose A hA using fun i j => (Int.natCast_dvd_natCast.2 d).trans ((((canonical_heights_holds3 D M).1 γ).1 h).2 i j)
  convert inner_frame_apply_eq_matrix_sum D (queryKey γ) 1 s ((canonical_heights_holds3 D M).2 γ (isAut_of_mem_congruence h)) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [queryKey, Matrix.one_apply, this]) using 1
  exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
theorem norm_inv_pow_mul_eq {j : ℂ} {l T : ℝ} (t : 2 ≤ T) (h : T ≤ l * ‖j‖ ^ 2) (m : ℕ) : ‖1 / j ^ (2 * m)‖ * (l * ‖j‖ ^ 2) ^ m = l ^ m := by
  have : ‖j‖ ≠ 0 := fun z => by rw [z] at h; linarith
  rw [norm_div, norm_one, norm_pow, pow_mul, mul_pow]
  field_simp
theorem translateWitt {j : ℂ} {l T : ℝ} (t : 2 ≤ T) (q : T ≤ l * ‖j‖ ^ 2) {e ν m : ℕ} (k : e * (ν + 1) ≤ m) :
    ‖1 / j ^ (2 * m)‖ * ((l * ‖j‖ ^ 2) ^ e) ^ ν * (l * ‖j‖ ^ 2) ^ e ≤ l ^ m := by
  rw [← norm_inv_pow_mul_eq t q m, mul_assoc, ← pow_succ, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) k) (norm_nonneg _)
theorem hermitianDomain2 {ι p : Type} {f : ι → p → ℤ} {j : ι → ℂ} {i₁ : ι} {T Λ : ℝ} {e ν m a ζ M : ℕ} (xs2 : ∀ (β : ι → ℝ) (F : ι → ℂ) (K : ℝ), 0 ≤ K →
    (∀ i, 1 ≤ β i ∧ (∀ q, |(f i q : ℝ)| ≤ β i) ∧ ‖F i‖ * β i ^ ν ≤ K) → ‖∑' i, F i‖ ≤ K * 2 ^ ζ) (t : 2 ≤ T)
    (s : Summable fun i => 1 / j i ^ (2 * m)) (h : ∀ i, T ≤ Λ * ‖j i‖ ^ 2 ∧ ∀ q, |(f i q : ℝ)| ≤ (Λ * ‖j i‖ ^ 2) ^ e ∧
      (M : ℤ) ∣ f i q - f i₁ q) (bounds_pull : Function.Injective f) (k2 : Λ * ‖j i₁‖ ^ 2 = T ^ a) (k : e * (ν + 1) ≤ m)
    (hTPowLeM : T ^ (a * m + ζ + 1 + 1) ≤ M) : ‖1 / j i₁ ^ (2 * m)‖ ≤ 2 * ‖∑' i, 1 / j i ^ (2 * m)‖ := by
  have hLower8 := norm_inv_pow_mul_eq t (h i₁).1 m
  have hPowEq19 := fun q => ((h i₁).2 q).1
  rw [k2, ← pow_mul] at hLower8 hPowEq19
  have hPowEstimate := mul_le_pow_add5 t (le_refl (T ^ (a * m))) (pow_le_pow_left₀ zero_le_two t ζ) (by positivity)
  replace hPowEstimate := (add_bound t (add_bound t hPowEstimate hPowEstimate) (add_bound t hPowEstimate hPowEstimate)).trans hTPowLeM
  have hExponentEstimate := (pow_le_pow_of_le6 t (Nat.mul_le_mul_left a ((Nat.le_mul_of_pos_right e ν.succ_pos).trans k))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := ζ) one_le_two))
  classical
  have hTailEst := xs2 _ (fun i => if i = i₁ then 0 else 1 / j i ^ (2 * m)) (‖1 / j i₁ ^ (2 * m)‖ / 2 / 2 ^ ζ) (by positivity) fun i =>
    ⟨one_le_pow₀ (by linarith [(h i).1]), fun q => ((h i).2 q).1, by
      split_ifs with q
      · rw [norm_zero, zero_mul]
        positivity
      obtain ⟨p, hp⟩ := Function.ne_iff.1 (bounds_pull.ne q)
      have hCastLeAbs := Int.cast_mono (R := ℝ) (Int.le_abs_of_dvd (sub_ne_zero.2 hp) ((h i).2 p).2)
      rw [Int.cast_natCast, Int.cast_abs, Int.cast_sub] at hCastLeAbs
      replace hCastLeAbs := hCastLeAbs.trans ((abs_sub _ _).trans (add_le_add ((h i).2 p).1 ((hPowEq19 p).trans hExponentEstimate)))
      rw [div_div, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right (((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _)
        (pow_nonneg ((abs_nonneg _).trans ((h i).2 p).1) _)))).trans ((translateWitt t (h i).1 k).trans hLower8.ge)) (by positivity)
      linarith [show 0 ≤ T ^ (a * m) * 2 ^ ζ by positivity]⟩
  have hNormTermLe := norm_le_add_norm_add (1 / j i₁ ^ (2 * m)) (∑' i, if i = i₁ then 0 else 1 / j i ^ (2 * m))
  rw [← s.tsum_eq_add_tsum_ite i₁] at hNormTermLe
  rw [div_mul_cancel₀ _ (by positivity)] at hTailEst
  linarith
theorem degreeBoundCondition_of_intMatrix_entriesBounded {p q : Type} [Fintype p] [Fintype q] (Z : IntGL D.n → Matrix p q ℤ) {ν e r : ℕ} (l : Fintype.card (p × q) ≤ ν) {g : SquareMatrix D.n ℂ}
    (hEqOfZEq : ∀ γ γ', Z γ = Z γ' → D.idx5 (g * domainActionMatrix D γ) = D.idx5 (g * domainActionMatrix D γ')) {A : ℝ} (A1 : 1 ≤ A) (h : ∀ u ∈ D.X, ∃ Λ ≤ A * (1 + ‖u‖) ^ r,
      ∀ γ, IsAut2 D.L D.y₀ γ → 1 ≤ Λ * ‖D.idx5 (g * domainActionMatrix D γ) u‖ ^ 2 ∧ EntriesBounded2 ((Z γ).map (Int.castRingHom ℝ)) ((Λ * ‖D.idx5 (g * domainActionMatrix D γ) u‖ ^ 2) ^ e)) :
    B.DegreeBoundCondition g (3 ^ ν * A ^ (e * ν + 1)) ((r + 2) * (e * ν + 1)) := fun u mu => by
  obtain ⟨Λ, k1_2, h⟩ := h u mu
  have s1 : 1 ≤ 1 + ‖u‖ := le_add_of_nonneg_right (norm_nonneg _)
  generalize 1 + ‖u‖ = s at k1_2 s1 ⊢
  have hK6 := one_le_mul_of_one_le_of_one_le A1 (one_le_pow₀ (n := r) s1)
  have k2 : ∀ v : ℝ, 1 ≤ v → 3 ^ ν * (A * s ^ r * v ^ 2) ^ (e * ν + 1) ≤ 3 ^ ν * A ^ (e * ν + 1) * (s * v) ^ ((r + 2) * (e * ν + 1)) :=
    fun v v1 => by
      rw [pow_mul _ (r + 2), mul_assoc (3 ^ ν), ← mul_pow, mul_pow s, mul_assoc]
      gcongr <;> omega
  refine ⟨fun γ ia => ?_, fun v v1 S hs => ?_⟩
  · have hPowEq19 := k2 1 le_rfl
    rw [one_pow, mul_one, mul_one] at hPowEq19
    refine le_trans ((one_le_sq_iff₀ (by positivity)).1 ((h γ ia).1.trans ?_)) (mul_le_mul_of_nonneg_right (((le_self_pow₀ hK6
      (Nat.succ_ne_zero _)).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))).trans hPowEq19) (norm_nonneg _))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (k1_2.trans (le_self_pow₀ hK6 two_ne_zero)) (sq_nonneg _)
  have hLower8 := one_le_mul_of_one_le_of_one_le hK6 (one_le_pow₀ (n := 2) v1)
  choose! γ hγ using hs
  refine (le_pow_of_le_pow S (fun φ => Z (γ φ)) (fun φ a φ' a' q => (hγ φ a).2.1.trans ((congrArg (fun (F : Vec2 D.n ℝ → ℂ) (x : D.X) => F x.1)
    (hEqOfZEq _ _ q)).trans (hγ φ' a').2.1.symm)) (one_le_pow₀ (n := e) hLower8) fun φ a i j => ((h _ (hγ φ a).1).2 i j).trans (pow_le_pow_left₀
      (zero_le_one.trans (h _ (hγ φ a).1).1) (mul_le_mul k1_2 (pow_le_pow_left₀ (norm_nonneg _) (hγ φ a).2.2 2) (sq_nonneg _)
        (zero_le_one.trans hK6)) _)).trans (le_trans ?_ (k2 v v1))
  rw [mul_comm (Fintype.card q), ← Fintype.card_prod, mul_pow, ← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) l) (pow_le_pow_right₀ hLower8 ((Nat.mul_le_mul_left _ l).trans (Nat.le_succ _)))
    (by positivity) (by positivity)
theorem upperRay {b : D.NilpotentConeData} {x y k Y : Vec2 D.n ℝ} {g : SquareMatrix D.n ℂ} (b1 : CuspDirectionData b x k) (hEigen9 : ad D.L ℝ k *ᵥ Y = Y) (t1 : D.IsAdjointDomainShift (I • permutationTags Y) x y)
    (t2 : ∀ σ : ℝ, 0 ≤ σ → ∃ y, D.IsAdjointDomainShift (I • permutationTags (σ • Y)) x y) (g1 : ∀ z, D.bracket2 D.y₀ * g * D.e2 (b.coordVal z) = D.bracket2 D.y₀ * g)
    (g2 : ‖D.idx5 g x‖ ^ 2 = blockMinGram D x) : ‖D.idx5 g y‖ ^ 2 ≤ blockMinGram D y * SubdataAndModularForms.rho2 D y x := by
  obtain ⟨c, rfl⟩ : ∃ c, H.combinedVector b c = Y := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((b1.top Y).1 hEigen9)
  replace t1 : N.movesTo D (H.G b c I) x y := by rw [H.G, H.nilpotentSum_smul_eq]; exact t1
  have hx := b1.mem.1
  have k1_2 := pow_le_pow_left₀ (norm_nonneg _) (H.norm_monotone_imaginary hx (fun ζ z => H.movesTo_of_imaginary_part hx (by
    rw [H.G, H.nilpotentSum_smul_eq, show (I * ζ.im) • permutationTags (H.combinedVector b c) = I • permutationTags (ζ.im • H.combinedVector b c) from funext fun i => by simp [permutationTags, mul_assoc]]
    exact t2 _ z)) zero_le_one (show 1 ≤ 2 * I.im by simp)) 2
  have k2 := H.matrixPointMap_mul hx t1 g
  rw [show D.idx5 (g * _) x = D.idx5 g x by rw [Datum2.idx5, ← mul_assoc, H.G, g1, Datum2.idx5]] at k2
  rw [k2, norm_mul, mul_pow] at g2
  rw [ofReal_one, mul_one] at k1_2
  refine le_of_mul_le_mul_right ?_ (mul_pos (pow_pos (norm_pos_iff.2 (H.matrixPointMap_ne_zero hx t1)) 2) (pow_pos (norm_pos_iff.2 (H.flowFactor_ne_zero hx t1)) 2))
  rw [← mul_assoc, g2, mul_mul_mul_comm, H.finiteness_branch_of_auxiliary_results hx t1, H.gram_mul_norm_sq_eq hx t1, mul_left_comm, ← sq]
  exact mul_le_mul_of_nonneg_left k1_2 (blockMinGram_pos hx).le

theorem cusp_factor_counting_bound_holds (inner_frame_apply_eq_matrix_sum : ModularFunctionBounds.BoundedThetaSetupExists) (nu : NumericalBounds) (hKernel7 : boundedIntegralKernelStatement) (hDescent6 : cellEigenspaceBounds) (scaleChain : poincareSeriesConvergence) (n : ℕ) : ∃ c k : ℕ, 0 < k ∧ ∀ D : Datum2, D.n ≤ n → isIrreducibleDatum D →
    ∃ Φ : ℕ → Vec2 D.n ℝ → ℝ, ∀ T M y x h, CellAssignment D T 1 y x h → 3 ∣ M → T ^ c ≤ M → ∃ E, D.IsAutomorphicForm M k E ∧
      1 ≤ 2 * (norm2 D k E y * √(SubdataAndModularForms.rho2 D y x ^ k)) ∧ ∀ u ∈ D.X, ‖E u‖ ≤ Φ T u := by
  obtain ⟨c₁, -, hDescent6⟩ := hDescent6 n
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (n + 1) ^ n := ⟨_, rfl⟩
  obtain ⟨c₂, hCTwoSpec⟩ := exists_bounded_kernel_basis hKernel7 n ν c₁
  obtain ⟨a, e, co⟩ := exists_exponents_int_matrix_entriesBounded nu n ν c₂
  obtain ⟨c₀, -, nu⟩ := nu n
  obtain ⟨ζ, xs2⟩ := exists_lattice_sum_bound
  obtain ⟨c', hc⟩ : ∃ c', c' = (2 * (1 * n * 2 + c₀) + 2) * ((e + 1) * (ν * ν) + 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (e + 1) * (2 * (ν * ν) + (c' + 1)) := ⟨_, rfl⟩
  have m1 : 2 * (ν * ν) + (c' + 1) ≤ m := hm ▸ Nat.le_mul_of_pos_left _ e.succ_pos
  have hExponentProductLeM : (e + 1) * (2 * (ν * ν) + 1) ≤ m := hm ▸ Nat.mul_le_mul_left _ (by omega)
  refine ⟨(a + 1 * n * 2) * m + ζ * (ν * ν) + 1 + 1, 2 * m, by omega, fun D l sp => ?_⟩
  obtain ⟨C₀, C1, hCZeroBound⟩ := exists_quadratic_bound D
  refine ⟨fun T u => (T ^ a * ((C₀ * (1 + ‖u‖) ^ 2) ^ (1 * n)) ^ 2 / blockMinGram D u) ^ m * 2 ^ (ζ * (ν * ν)), fun T M y x h S hSSpec hTPowLeM => ?_⟩
  obtain ⟨P, -, -, -, K, -⟩ := exists_reduction_data2 S
  have hx := K.1
  have t := K.2.1
  obtain ⟨s, τ, κ, Y, hScaleSpec, hEigen9, t1, t2⟩ := H.uniform_genus_bound_of_auxiliaries hx S.pt.2.2.1
  obtain ⟨b, b1, hBSpec⟩ := (hDescent6 D l T 1 y x h s τ κ one_pos S hScaleSpec).2.2.1
  obtain ⟨p1, p2⟩ := mem_traceOrthogonalCenter_and_ad_mem one_pos S hScaleSpec
  obtain ⟨g, N, hNBound, g1, g2, hRest11⟩ := change_support_weight_bound cayley_param_bijection lie_domain_chart_structure H.idealUnit dist_sq_le_of_segment D b x _ b1
  have N2 := hNBound.trans l
  have hFunCardLeNu : Fintype.card (Fin N → Fin D.n) ≤ ν := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hν]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right n.succ_pos N2)
  obtain ⟨d, W, hWidthBound, hDistBound, hWeights, hScaleLe, hAddBound⟩ := hCTwoSpec D T N _ x P b.N l N2 hFunCardLeNu K hBSpec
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
  have hEqOfZEq : ∀ γ γ' Q : IntGL D.n, W * rho2 (Fin N) γ.1 * rho2 (Fin N) Q.1 = W * rho2 (Fin N) γ'.1 * rho2 (Fin N) Q.1 →
      D.idx5 (g * domainActionMatrix D γ) = D.idx5 (g * domainActionMatrix D γ') := fun γ γ' Q e => funext fun u => (hWeightBound _ _ 1 (by
    have := congrArg (·.map (Int.castRingHom ℂ) * rho2 (Fin N) (Q⁻¹.1.map (Int.castRingHom ℂ))) e
    simp only [Matrix.map_mul, map_rho2, Matrix.mul_assoc, rho_mul_rho_inv3, mul_one] at this
    exact this.trans (one_smul _ _).symm) u).trans (one_mul _)
  have hAuxEstimate := fun u (mu : u ∈ D.X) γ ia => (exists_simultaneous_diagonalization4 (T := 0) (hodgeMetric_posDef2 (mem_periods_of_mem_domain mu)) (by simp)).elim fun F q => q.elim fun F' q =>
    q.elim fun _ q => pt u mu F 1 _ _ γ ia (form_basis_eq_one q.1 q.2.1) (tensor_power_entry_bound (hCZeroBound u mu).1.2.1 N2 (entriesBounded_frame_mul (hCZeroBound u mu).1 q.2.1)) (by positivity)
      (by rw [← tensorPow_mul2, ← mul_assoc, q.1, one_mul])
  have T1 : (1 : ℝ) ≤ T := by linarith
  obtain ⟨ι, γ, i₁, hGammaAux, invGamma, hTrace, hGammaBounds⟩ := tensorEval dist_sq_le_of_segment scaleChain M (k := 2 * m) (degreeBoundCondition_of_intMatrix_entriesBounded _ hProdCardLeNuSq (fun _ _ => hEqOfZEq _ _ 1) (r := 2 * (1 * n * 2 + c₀))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := a) T1) (one_le_pow₀ (n := 1 * n * 2 + c₀) C1)) fun u mu => ⟨_, by
      have hK6 := (nu D l u mu _ base_point_mem_domain).2.2.1
      rw [SubdataAndModularForms.rho2, A.point_map_basepoint_one dist_sq_le_of_segment mu, block_min_gram_base_point dist_sq_le_of_segment, norm_one, one_pow, div_one, mul_one] at hK6
      refine (div_le_iff₀ (blockMinGram_pos mu)).2 ((le_mul_of_one_le_right (by positivity) (hK6.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg zero_le_one ((domainPairMatrix_eq_quadForm _ _).ge.trans' ((height_bound_of_offdiag base_point_mem_domain).nonneg8 _))) (hCZeroBound u mu).2 _) (blockMinGram_pos mu).le))).trans_eq ?_)
      generalize 1 + ‖u‖ = s
      ring, fun γ ia => (hAuxEstimate u mu γ ia).imp_left T1.trans⟩) (by omega)
  have bounds_pull : ∀ Q : IntGL D.n, Function.Injective fun i (p : Fin d × (Fin N → Fin D.n)) =>
      (W * rho2 (Fin N) (γ i).1 * rho2 (Fin N) Q.1) p.1 p.2 := fun Q i j q => invGamma i j (hEqOfZEq _ _ Q (Matrix.ext fun a b => congrFun q (a, b)))
  refine ⟨_, hTrace, ?_, fun u mu => ?_⟩
  swap
  · have q := fun i => hAuxEstimate u mu _ (isAut_of_mem_congruence (hGammaAux i))
    have o := fun i => one_le_pow₀ (n := e + 1) (T1.trans (q i).1)
    exact xs2 _ _ _ _ _ _ _ hProdCardLeNuSq (bounds_pull 1) (pow_nonneg (div_nonneg (mul_nonneg (pow_nonneg T.cast_nonneg _) (sq_nonneg _)) (blockMinGram_pos mu).le) _)
      fun i => ⟨o i, fun p => (q i).2 p.1 p.2,
      (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (o i)) _)) (o i)).trans (translateWitt t (q i).1 hExponentProductLeM)⟩
  clear hAuxEstimate hCZeroBound nu co hCTwoSpec hDescent6 hRest11 hDistBound hWeights hScaleLe hAddBound hTrace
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
  have hTailEst := hermitianDomain2 (xs2 _ _ _ _ · · · hProdCardLeNuSq (bounds_pull P)) t (hGammaBounds y hy).2.of_norm (fun i => ⟨(sp i).1, fun p => ⟨(sp i).2 p.1 p.2,
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun ((cg i₁).trans (cg i).symm) p.1) p.2)⟩⟩) (bounds_pull P) k2 hExponentProductLeM
      (by exact_mod_cast hTPowLeM)
  have hRatioNonneg : 0 ≤ SubdataAndModularForms.rho2 D y x := div_nonneg (mul_pos gy (blockMinGram_pos hx)).le (sq_nonneg _)
  have hNormSqPos : 0 < ‖D.idx5 g y‖ ^ 2 := k1_2 ▸ mul_pos (pow_pos (Real.exp_pos χ) 2) gy
  rw [norm2, mul_comm 2 m, pow_mul (blockMinGram D y), pow_mul (SubdataAndModularForms.rho2 D y x), Real.sqrt_sq (pow_nonneg gy.le _), Real.sqrt_sq (pow_nonneg hRatioNonneg _), mul_assoc,
    ← mul_pow, ← mul_assoc, mul_comm m 2]
  refine le_trans ?_ (mul_le_mul hTailEst (pow_le_pow_left₀ hNormSqPos.le (upperRay b1 hEigen9 t1 t2 g1 g2) m)
    (pow_nonneg hNormSqPos.le _) ((norm_nonneg _).trans hTailEst))
  rw [(hGammaBounds y hy).1, norm_div, norm_one, norm_pow, pow_mul, one_div_mul_cancel (pow_pos hNormSqPos m).ne']

end PureShimura2.EntrywiseAnalyticAt.G.I
