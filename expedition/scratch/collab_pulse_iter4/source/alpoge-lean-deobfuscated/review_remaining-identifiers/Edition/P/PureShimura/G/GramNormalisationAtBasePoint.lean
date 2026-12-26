/- Reading edition
Shows the block minimum Gram quantity equals one at the base point and that the translated
distance function agrees with it, then assembles integral kernel normalisations.
-/

import P.PureShimura.T.TensorSumsAndPairingAnnihilators

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.G.I
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.U Filter Topology
open W (FrameworkConditions norm2 isIrreducibleDatum)
open NormedSpace (exp)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm expAdLinear)
open scoped N.NilpotentOrbitDegeneration
open Complex hiding exp
theorem block_min_gram_base_point (cn : ProjectiveThetaImageInvariance) {D : Datum2} : blockMinGram D D.y₀ = 1 := by rw [blockMinGram, A.point_map_basepoint_one cn P.base_point_mem_domain, norm_one]
theorem rho_translate_eq_blockMinGram (cn : ProjectiveThetaImageInvariance) {D : Datum2} {g u} (a : hasFamilySizeWithAdvice D g) (m : u ∈ D.X) : SubdataAndModularForms.rho2 D (g *ᵥ u) (g *ᵥ D.y₀) = blockMinGram D u := by
  have k := congrArg norm (A.point_map_tensor_equivariant a m P.base_point_mem_domain)
  have hNormM := A.norm_sq_scaledPeriod_mul_gram a m
  have hNormP := A.norm_sq_scaledPeriod_mul_gram a P.base_point_mem_domain
  rw [A.point_map_basepoint_one cn m, norm_mul, norm_mul, norm_star, norm_one] at k
  rw [block_min_gram_base_point cn] at hNormP
  rw [SubdataAndModularForms.rho2, div_eq_iff (pow_ne_zero _ fun z => by simp [z] at k), ← hNormM]
  generalize ‖D.idx5 _ (g *ᵥ u)‖ = j, ‖realScaledPeriod D g u‖ = a, ‖realScaledPeriod D g D.y₀‖ = b, blockMinGram D (g *ᵥ u) = p, blockMinGram D (g *ᵥ D.y₀) = q at k hNormP ⊢
  linear_combination (-p * q * (j * a * b + 1)) * k + p * j ^ 2 * a ^ 2 * hNormP

theorem change_support_weight_bound (hc : Lie.Comparison2) (coe : Lie.PeriodDomainCompatibility) (aut : N.domainAutomorphismProperties) (cone : ProjectiveThetaImageInvariance) (D : Datum2) (b : D.NilpotentConeData) (x h : Vec2 D.n ℝ)
    (hP : CuspDirectionData b x h) : ∃ (g : SquareMatrix D.n ℂ) (N : ℕ), N ≤ D.n ∧ (∀ z, D.bracket2 D.y₀ * g * D.e2 (b.coordVal z) = D.bracket2 D.y₀ * g) ∧
      ‖D.idx5 g x‖ ^ 2 = blockMinGram D x ∧ ∀ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ),
      (∀ e : Fin b.m × Vec2 D.n ℤ, W * killingTensorPairing D.L (Fin N) ℤ (b.N e.1) e.2 = 0) → Function.Injective (W.map (Int.castRingHom ℂ)).vecMul →
      (∀ w, (∀ e : Fin b.m × Vec2 D.n ℤ, w ᵥ* (killingTensorPairing D.L (Fin N) ℤ (b.N e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ)) → d ≠ 0 ∧ W.map (Int.castRingHom ℝ) ∈ pairingAnnihilator h (Fin d) (Fin N) ∧
      (∀ m m' (s : ℂ), W.map (Int.castRingHom ℂ) * rho2 (Fin N) m = s • (W.map (Int.castRingHom ℂ) * rho2 (Fin N) m') →
        ∀ y, D.idx5 (g * m) y = s * D.idx5 (g * m') y) ∧
      ∀ y ∈ D.X, ∀ γ, IsAut2 D.L D.y₀ γ → ∃ (σ : ℝ) (p k : SquareMatrix D.n ℝ) (R : Matrix (Fin d) (Fin d) ℂ), 0 < σ ∧ hasFamilySizeWithAdvice D p ∧
        hasFamilySizeWithAdvice D k ∧ k *ᵥ y = x ∧ R.det ^ 2 = 1 ∧
        (W * rho2 (Fin N) γ.1).map (Int.castRingHom ℝ) = σ • (W.map (Int.castRingHom ℝ) * rho2 (Fin N) p) ∧
        (W * rho2 (Fin N) γ.1).map (Int.castRingHom ℂ) = (σ : ℂ) • (R * (W.map (Int.castRingHom ℝ) * rho2 (Fin N) k).map ofRealHom) ∧
        ‖D.idx5 (g * domainActionMatrix D γ) y‖ ^ 2 * SubdataAndModularForms.rho2 D (p *ᵥ y) x = σ ^ 2 * blockMinGram D y := by
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hx : x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hP.mem.1
  have t : IsSplitGadget D.L x h := ⟨hx, by
    obtain ⟨v, rfl⟩ := hP.mem.2
    rw [mulVecLin_apply, mulVec_mulVec, involution_mul_ad hx.1, neg_mulVec], hP.degree_blockSum_ge, hP.binaryValuation⟩
  have hX := (coe D x hP.mem.1).1
  have hExpRepr : ∀ x ∈ periodPoints2 D.L, ∀ y ∈ hermitianDomain2 D.L x, ∃ Y, twistMatrix D.L x *ᵥ Y = -Y ∧ y = exp (ad D.L ℝ Y) *ᵥ x := fun x hx y hy => by
    obtain ⟨Y, h1, -, h2⟩ := (hc _ D.L x hx).2.2.2.2.2.1 y hy
    have h3 : (1 + ad D.L ℝ x ^ 2) *ᵥ Y = 0 := h1
    rw [add_mulVec, one_mulVec] at h3
    refine ⟨Y, ?_, h2⟩
    rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec]
    linear_combination (norm := module) (2 : ℝ) • h3
  obtain ⟨g₀, g₁, hG0Mem, r1, hG0MulG1, e0⟩ : ∃ g₀ g₁, hasFamilySizeWithAdvice D g₀ ∧ hasFamilySizeWithAdvice D g₁ ∧ g₀ * g₁ = 1 ∧ g₀ *ᵥ x = D.y₀ := by
    obtain ⟨Y, -, h1⟩ := hExpRepr x hx _ (hX ▸ ho)
    exact ⟨_, _, exp_ad_preserves_domain D Y, exp_ad_preserves_domain D (-Y), by rw [ad_neg, exp_mul_exp_neg], h1.symm⟩
  have hG1MulG0 := mul_eq_one_comm.1 hG0MulG1
  have e1 : g₁ *ᵥ D.y₀ = x := by rw [← e0, mulVec_mulVec, hG1MulG0, one_mulVec]
  obtain ⟨η, hEtaMem, n1, hEtaSpec, hEtaEq⟩ := exists_uniform_bound8 aut D t
  have hMulEqOne := e2_neg_mul_self D hEtaMem
  have ee' := mul_eq_one_comm.1 hMulEqOne
  have hp : harm D.L (D.e2 η) := ((aut D).1 η hEtaMem).2
  obtain ⟨T, hT⟩ : ∃ T, T = D.e2 η *ᵥ permutationTags x := ⟨_, rfl⟩
  rw [← hT] at hEtaEq
  have hAdCube : ad D.L ℂ T ^ 3 = -ad D.L ℂ T := by
    rw [hT, hp.ad_mulVec_eq_conj hMulEqOne, ← neg_mul, ← mul_neg, ← ad_complex_cube hx]
    simp only [pow_three, mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), ee', one_mul]
  have hE : D.bracket2 D.y₀ * D.bracket2 D.y₀ = D.bracket2 D.y₀ := mul_eq_self_of_eigen I_sq (projection_eigen_mul (ad_complex_cube D.mem) I_sq).2
  obtain ⟨N, A, B, hBA, hAB, hRepr⟩ := exists_idempotent_factorization _ hE
  obtain ⟨G, hG⟩ : ∃ G : SquareMatrix D.n ℂ, G = g₀.map ofRealHom * D.e2 (-η) := ⟨_, rfl⟩
  have hProdEqOne : D.e2 η * g₁.map ofRealHom * G = 1 := by rw [hG, mul_assoc, ← mul_assoc _ _ (D.e2 _), map_ofReal_mul_eq_one hG1MulG0, one_mul, hMulEqOne]
  have hConj : G * blockProjectionMatrix I (ad D.L ℂ T) = D.bracket2 D.y₀ * G := by
    rw [hG, hom_mul_blockProjection_ad ((preservesLie_complexify hG0Mem.1.2).mul (hp.inv2 hMulEqOne)), ← mulVec_mulVec, hT, mulVec_mulVec (permutationTags x), ee', one_mulVec,
      show g₀.map ofRealHom *ᵥ permutationTags x = _ from (complexify_mulVec2 _ _).symm, e0]
    rfl
  have a1 : D.e2 η * g₁.map ofRealHom * B * (A * G) = blockProjectionMatrix I (ad D.L ℂ T) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBA, ← hConj, ← mul_assoc, hProdEqOne, one_mul]
  have a2 : A * G * blockProjectionMatrix I (ad D.L ℂ T) = A * G := by
    rw [Matrix.mul_assoc, hConj, ← hBA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  have hEvalFormula : ∀ m y, D.idx5 (G * m) y = (minorDet2 (A * G) ᵥ* rho2 (Fin N) m ᵥ* rho2 (Fin N) (D.e2 (D.co D.y₀ y) * B)) id := fun m y => by
    rw [minors_vecMul_tensorPow, minors_vecMul_tensorPow, Datum2.idx5, mul_assoc (D.bracket2 _), hRepr]
    simp only [minorDet2, submatrix_id_id, Matrix.mul_assoc]
  have hN : ∀ j, Int.castRingHom ℝ ∘ b.N j = countable_algebraicClosure_rat (matrixCentralizer (b.N j)) ∧
      Int.castRingHom ℂ ∘ b.N j = permutationTags (countable_algebraicClosure_rat (matrixCentralizer (b.N j))) ∧ countable_algebraicClosure_rat (matrixCentralizer (b.N j)) ∈ LaurentPoly D.L h 1 := fun j =>
    ⟨funext fun i => by simp [countable_algebraicClosure_rat, matrixCentralizer], funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer],
      mem_eigenspace_iff3.2 (((hP.top _).2 (Submodule.subset_span ⟨j, rfl⟩)).trans (one_smul _ _).symm)⟩
  have hU : ∀ u, ad D.L ℂ T *ᵥ u = -I • u → ad D.L ℂ T * ad D.L ℂ u - ad D.L ℂ u * ad D.L ℂ T = -I • ad D.L ℂ u :=
    fun u hu => by rw [← ad_bracket_eq_commutator, hu, ad_smul]
  have hj : ∀ e k : SquareMatrix D.n ℝ, e.map ofRealHom * D.e2 (-η) = D.e2 (-η) * e.map ofRealHom → hasFamilySizeWithAdvice D k → k *ᵥ D.y₀ = D.y₀ →
      D.idx5 (G * (e * (g₁ * k)).map ofRealHom) D.y₀ = D.idx5 ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀ := fun e k c2 rk hk => by
    have h4 : D.e2 (D.co D.y₀ D.y₀) = 1 := by
      simp only [Datum2.co, Datum2.pm, Datum2.complexAdjoint, smul_mulVec, sub_mulVec, sq, ← mulVec_mulVec, ad_mulVec_self, mulVec_zero, smul_zero,
        sub_zero, Datum2.e2, ad_zero, mul_zero, add_zero]
    have h5 : (g₁ * k).map ofRealHom * D.bracket2 D.y₀ = D.bracket2 x * (g₁ * k).map ofRealHom := by
      have := hom_mul_blockProjection_ad (preservesLie_complexify (hasFamilySizeWithAdvice.mul r1 rk).1.2) I (permutationTags D.y₀)
      rwa [show (g₁ * k).map ofRealHom *ᵥ permutationTags D.y₀ = _ from (complexify_mulVec2 _ _).symm, ← mulVec_mulVec, hk, e1] at this
    unfold Datum2.idx5
    rw [h4, hG, Matrix.map_mul (L := g₀), Matrix.map_mul (L := e)]
    simp only [mul_one, mul_assoc, h5]
    rw [← mul_assoc (D.e2 _), ← c2, mul_assoc, ← mul_assoc (D.e2 _), n1]
  refine ⟨G, N, by simpa [hAB] using (rank_mul_le_left A B).trans A.rank_le_width, fun z => ?_, ?_, fun d W hWFirst hWSecond hWs => ?_⟩
  · have h1 := (shift_mul_projection_zero hAdCube (by rw [neg_sq, I_sq]) (hU (b.coordVal z) (by
      rw [Datum2.NilpotentConeData.coordVal, mulVec_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [mulVec_smul, show (fun i => (b.N j i : ℂ)) = _ from (hN j).2.1, hEtaEq _ (hN j).2.2, smul_comm]))).2
    rw [neg_neg] at h1
    rw [← hConj, mul_assoc, Datum2.e2, mul_add (blockProjectionMatrix _ _), mul_add (blockProjectionMatrix _ _), mul_one, sq, mul_smul_comm, ← mul_assoc (blockProjectionMatrix _ _), h1]
    simp
  · have hOne : hasFamilySizeWithAdvice D 1 := hG0MulG1 ▸ hasFamilySizeWithAdvice.mul hG0Mem r1
    have h1 := hj 1 1 (by simp) hOne (one_mulVec _)
    obtain ⟨h2, h3⟩ := hasFamilySizeWithAdvice.norm2 cone r1
    have h4 := (hasFamilySizeWithAdvice.norm2 cone hOne).1
    rw [one_mul, mul_one, hG0MulG1, h3] at h1
    rw [← h1, one_mulVec, block_min_gram_base_point cone, norm_mul, e1] at h4
    rw [e1, block_min_gram_base_point cone] at h2
    linear_combination blockMinGram D x * h4 - ‖D.idx5 G x‖ ^ 2 * h2
  have hWMulZero : ∀ (R : Type) [CommRing R] j z, W.map (Int.castRingHom R) * killingTensorPairing D.L (Fin N) R (Int.castRingHom R ∘ b.N j) z = 0 :=
    fun R _ j => kills_all_of_kills_basis fun i => by
      have := congrArg (·.map (Int.castRingHom R)) (hWFirst (j, Pi.single i 1))
      simp only [Matrix.map_mul, map_killingTensorPairing, Matrix.map_zero _ (map_zero _)] at this
      rwa [show Int.castRingHom R ∘ Pi.single i 1 = Pi.single i 1 from funext fun k => by simp [Pi.single_apply]] at this
  obtain ⟨τ, hτ⟩ := hWs (minorDet2 (A * G)) fun e => by
    have h1 := hEtaEq _ (hN e.1).2.2
    rw [map_killingTensorPairing, (hN e.1).2.1]
    generalize Int.castRingHom ℂ ∘ e.2 = z
    generalize permutationTags _ = u at h1 ⊢
    have h2 := projection_commutator_invariant hAdCube (hU u h1) (scaled_pair_bound_of_family_equation hAdCube z) (scaled_pair_bound_of_coordinate_change hAdCube z)
    rw [← ad_bracket_eq_commutator] at h2
    have h3 := minors_vecMul_derivation (A := A * G) (x := ad D.L ℂ (ad D.L ℂ u *ᵥ z))
      (C := A * G * ad D.L ℂ (ad D.L ℂ u *ᵥ z) * (D.e2 η * g₁.map ofRealHom * B)) (by
        rw [Matrix.mul_assoc _ _ (A * G), a1, ← a2, Matrix.mul_assoc (A * G), Matrix.mul_assoc (A * G), ← h2])
    rw [trace_mul_comm, ← Matrix.mul_assoc, a1] at h3
    rw [killingTensorPairing, LinearMap.mk₂_apply, vecMul_add, vecMul_smul, vecMul_smul, h3, vecMul_one, smul_smul, ← add_smul,
      trace_projection_ad_killing hx h1, zero_smul]
  set wC := W.map (Int.castRingHom ℂ) with hValid3
  set wR := W.map (Int.castRingHom ℝ) with hWr
  have hMapCastComm : ∀ {p q : Type} (M : Matrix p q ℤ), (M.map (Int.castRingHom ℝ)).map ofRealHom = M.map (Int.castRingHom ℂ) :=
    fun M => Matrix.ext fun _ _ => ofReal_intCast _
  have rep : ∀ p p' : SquareMatrix D.n ℂ, harm D.L p → p * p' = 1 → (∀ u ∈ LaurentPoly D.L h 1, ∃ s : ℂ, p *ᵥ permutationTags u = s • permutationTags u) →
      ∃ R : Matrix (Fin d) (Fin d) ℂ, wC * rho2 (Fin N) p = R * wC := fun p p' h1 h2 h3 => by
    choose R hR using fun k => hWs ((wC * rho2 (Fin N) p) k) fun e => by
      obtain ⟨s, hs⟩ := h3 _ (hN e.1).2.2
      refine congrFun (?_ : wC * rho2 (Fin N) p * (killingTensorPairing D.L (Fin N) ℤ (b.N e.1) e.2).map (Int.castRingHom ℂ) = 0) k
      rw [map_killingTensorPairing, Matrix.mul_assoc, tensor_pairing_equivariant h1 h2, (hN _).2.1, hs, map_smul, LinearMap.smul_apply, ← (hN _).2.1,
        ← Matrix.mul_assoc, Matrix.mul_smul, hWMulZero, smul_zero, Matrix.zero_mul]
    exact ⟨of R, funext hR⟩
  have hDetSqOne2 : ∀ (p : SquareMatrix D.n ℂ) (R : Matrix (Fin d) (Fin d) ℂ), p * p = 1 → wC * rho2 (Fin N) p = R * wC → R.det ^ 2 = 1 :=
    fun p R h1 h2 => by
      have h3 : R * R * wC = (1 : Matrix (Fin d) (Fin d) ℂ) * wC := by
        rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, ← tensorPow_mul2, h1, rho_one, Matrix.mul_one,
          Matrix.one_mul]
      rw [sq, ← det_mul, show R * R = 1 from funext fun k => hWSecond (congrFun h3 k), det_one]
  have hK : wR ∈ pairingAnnihilator h (Fin d) (Fin N) := fun u hu z => by
    obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((hP.top u).1 ((mem_eigenspace_iff3.1 hu).trans (one_smul _ _)))
    rw [map_sum, LinearMap.sum_apply, Matrix.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, LinearMap.smul_apply, Matrix.mul_smul, ← (hN j).1, hWMulZero, smul_zero]
  have hEigenScale : ∀ v ∈ traceOrthogonalCenter D.L h, ∃ σ : ℝ, 0 < σ ∧ wR * rho2 (Fin N) (exp (ad D.L ℝ v)) = σ • wR := fun v hvMem =>
    (annihilator_eigen_of_center hvMem).elim fun c h1 => ⟨_, Real.exp_pos c, funext fun k => vecMul_tensorPow_exp_of_eigen (congrFun (h1 _ hK) k)⟩
  have hProportional : ∀ m m' (s : ℂ), wC * rho2 (Fin N) m = s • (wC * rho2 (Fin N) m') → ∀ y, D.idx5 (G * m) y = s * D.idx5 (G * m') y :=
    fun m m' s e y => by rw [hEvalFormula, hEvalFormula, hτ, vecMul_vecMul τ, vecMul_vecMul τ wC, e, vecMul_smul, smul_vecMul]; rfl
  obtain ⟨repMatrix, hRepSpec⟩ := rep _ _ (isAut_involution hAdCube) (involution_mul_self hAdCube) fun u hu => ⟨-1, by
    rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, hEtaEq u hu, mulVec_smul, hEtaEq u hu]
    linear_combination (norm := module) (2 * I_sq) • permutationTags u⟩
  refine ⟨?_, hK, hProportional, fun y hy γ hγ => ?_⟩
  · rintro rfl
    have := congrFun (minors_vecMul_tensorPow (A * G) (D.e2 η * g₁.map ofRealHom * B)) id
    rw [hτ, Matrix.mul_assoc A, ← Matrix.mul_assoc G, mul_eq_one_comm.1 hProdEqOne, Matrix.one_mul, hAB] at this
    simp [minorDet2, vecMul, dotProduct] at this
  obtain ⟨q, hqMem, hq⟩ : ∃ q, hasFamilySizeWithAdvice D q ∧ q *ᵥ D.y₀ = y := (hExpRepr _ D.mem y hy).elim fun Y h1 => ⟨_, exp_ad_preserves_domain D Y, h1.2.symm⟩
  have hGammaMem : hasFamilySizeWithAdvice D (γ.1.map (Int.castRingHom ℝ)) := (cone D).2.2.1 γ hγ
  obtain ⟨v1, m1, v2, hv2Mem, v3, hv3Mem, Y, hYSpec, y2, hy2Spec, hRelation, hFinal28⟩ := t.exists_decomp4 (hExpRepr x hx) (hX ▸ hGammaMem.2 y hy)
  obtain ⟨z, σ, hzMem, hσ, hz, hFinal28⟩ : ∃ z, ∃ σ : ℝ, hasFamilySizeWithAdvice D z ∧ 0 < σ ∧ wR * rho2 (Fin N) z = σ • wR ∧
      γ.1.map (Int.castRingHom ℝ) *ᵥ y = (z * exp (ad D.L ℝ Y)) *ᵥ x := by
    obtain ⟨⟨s1, p1, h1⟩, ⟨s2, p2, h2⟩, sigmaThree, hSigmaThreePos, h3⟩ := And.intro (hEigenScale _ m1) (And.intro (hEigenScale _ hv2Mem) (hEigenScale _ hv3Mem))
    exact ⟨_, s1 * s2 * sigmaThree, hasFamilySizeWithAdvice.mul (hasFamilySizeWithAdvice.mul (exp_ad_preserves_domain D v1) (exp_ad_preserves_domain D v2)) (exp_ad_preserves_domain D v3), by positivity, by
      simp only [tensorPow_mul2, ← Matrix.mul_assoc, h1, h2, h3, Matrix.smul_mul, smul_smul], hFinal28⟩
  have re : hasFamilySizeWithAdvice D (exp (ad D.L ℝ Y)) := exp_ad_preserves_domain D Y
  have fx : ∀ u, ad D.L ℝ Y *ᵥ u = 0 → (exp (ad D.L ℝ Y)).map ofRealHom *ᵥ permutationTags u = permutationTags u := fun u hu =>
    (complexify_mulVec2 _ _).symm.trans (by rw [exp_mulVec_of_sq_nilpotent (by rw [hu, mulVec_zero]), hu, add_zero])
  have hYAux := involution_conj_exp_neg_ad hx hYSpec
  have hExpAdY := exp_mul_exp_neg (ad D.L ℝ Y)
  generalize exp (-ad D.L ℝ Y) = e' at hYAux hExpAdY
  generalize exp (ad D.L ℝ Y) = e at *
  have cm : ∀ s : ℂ, e.map ofRealHom * D.e2 (s • η) = D.e2 (s • η) * e.map ofRealHom := fun s => by
    have h1 : Commute (e.map ofRealHom) (ad D.L ℂ (s • η)) := by
      have := preservesLie_complexify re.1.2 (s • η)
      rwa [mulVec_smul, show e.map ofRealHom *ᵥ η = η by rw [hEtaSpec, mulVec_add, mulVec_smul, fx _ hy2Spec, fx _ hRelation]] at this
    exact ((Commute.one_right _).add_right h1).add_right ((h1.pow_right 2).smul_right _)
  have c1 := cm 1
  have c2 := cm (-1)
  rw [one_smul] at c1
  rw [neg_one_smul] at c2
  obtain ⟨R, hR⟩ := rep _ _ (preservesLie_complexify re.1.2) (map_ofReal_mul_eq_one hExpAdY) fun u hu => ⟨1, by rw [fx u (y2 u hu), one_smul]⟩
  have hDetSqOne : R.det ^ 2 = 1 := by
    have h1 := hDetSqOne2 (twistMatrix D.L T * e.map ofRealHom) (repMatrix * R) (by
      have h2 : twistMatrix D.L (permutationTags x) = (twistMatrix D.L x).map ofRealHom := by
        rw [twistMatrix, twistMatrix, ad_complexify, two_smul, two_smul, ← RingHom.mapMatrix_apply, map_add, map_add, map_one, map_pow]
        rfl
      have h3 : twistMatrix D.L x * e * (twistMatrix D.L x * e) = 1 := by
        nth_rw 1 [← hYAux]
        simp only [← mul_assoc, involution_mul_self hx.1, one_mul]
        rw [mul_assoc e', involution_mul_self hx.1, mul_one, mul_eq_one_comm.1 hExpAdY]
      rw [hT, hp.twistMatrix hMulEqOne, h2, mul_assoc _ (D.e2 (-η)), ← c2, ← mul_assoc _ (e.map _), mul_assoc (D.e2 η) _ (e.map _), ← Matrix.map_mul]
      simp only [mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), ee', one_mul]
      rw [← mul_assoc _ _ (D.e2 (-η)), map_ofReal_mul_eq_one h3, one_mul, hMulEqOne])
      (by rw [tensorPow_mul2, ← Matrix.mul_assoc, hRepSpec, Matrix.mul_assoc, hR, Matrix.mul_assoc])
    rwa [det_mul, mul_pow, hDetSqOne2 _ _ (involution_mul_self hAdCube) hRepSpec, one_mul] at h1
  have hProdMem := hasFamilySizeWithAdvice.mul hzMem re
  obtain ⟨k, rk, hk, eγ⟩ : ∃ k, hasFamilySizeWithAdvice D k ∧ k *ᵥ D.y₀ = D.y₀ ∧ γ.1.map (Int.castRingHom ℝ) * q = z * (e * (g₁ * k)) :=
    ⟨_, hasFamilySizeWithAdvice.mul hG0Mem (hasFamilySizeWithAdvice.mul ((cone D).2.1 _ hProdMem).1 (hasFamilySizeWithAdvice.mul hGammaMem hqMem)), by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hq, hFinal28, mulVec_mulVec x, nonsing_inv_mul _ hProdMem.1.1,
        one_mulVec, e0], by rw [← mul_assoc g₁, hG1MulG0, one_mul, ← mul_assoc z, mul_nonsing_inv_cancel_left _ _ hProdMem.1.1]⟩
  have hProdMem2 := hasFamilySizeWithAdvice.mul hG0Mem (hasFamilySizeWithAdvice.mul re (hasFamilySizeWithAdvice.mul r1 rk))
  have h1 : (W * rho2 (Fin N) γ.1).map (Int.castRingHom ℝ) = σ • (wR * rho2 (Fin N) e * rho2 (Fin N) (g₁ * k * q⁻¹)) := by
    rw [Matrix.map_mul, map_rho2, ← mul_nonsing_inv_cancel_right q (γ.1.map _) hqMem.1.1, eγ, mul_assoc, mul_assoc e, tensorPow_mul2,
      tensorPow_mul2, ← Matrix.mul_assoc, ← hWr, hz, Matrix.smul_mul, Matrix.mul_assoc wR]
  have hSmulMapComm : ∀ {p q : Type} (M : Matrix p q ℝ), (σ • M).map ofRealHom = (σ : ℂ) • M.map ofRealHom :=
    fun M => Matrix.ext fun _ _ => ofReal_mul _ _
  have hConeFact := ((cone D).2.1 _ hqMem).1
  have hInvY : q⁻¹ *ᵥ y = D.y₀ := by rw [← hq, mulVec_mulVec, nonsing_inv_mul _ hqMem.1.1, one_mulVec]
  refine ⟨σ, _, _, R, hσ, hasFamilySizeWithAdvice.mul (hasFamilySizeWithAdvice.mul r1 hProdMem2) hConeFact, hasFamilySizeWithAdvice.mul (hasFamilySizeWithAdvice.mul r1 rk) hConeFact, by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hInvY, hk, e1], hDetSqOne, ?_, ?_, ?_⟩
  · rw [h1, ← mul_assoc g₁, hG1MulG0, one_mul, mul_assoc e, tensorPow_mul2 e, Matrix.mul_assoc]
  · rw [← hMapCastComm, h1, hSmulMapComm, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hMapCastComm, map_rho2 _ e, hR, Matrix.mul_assoc R]
  rw [← mulVec_mulVec, ← mulVec_mulVec, hInvY, show SubdataAndModularForms.rho2 D _ x = _ from e1 ▸ rho_translate_eq_blockMinGram cone r1 (hProdMem2.2 _ ho)]
  have h2 : D.idx5 (G * (z.map ofRealHom * (e * (g₁ * k)).map ofRealHom)) D.y₀ =
      σ * D.idx5 ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀ := by
    have h3 := congrArg (·.map ofRealHom) hz
    simp only [Matrix.map_mul, map_rho2, hSmulMapComm, hWr, hMapCastComm] at h3
    rw [hProportional _ ((e * (g₁ * k)).map ofRealHom) σ (by rw [tensorPow_mul2, ← Matrix.mul_assoc, h3, Matrix.smul_mul]), hj e k c2 rk hk]
  obtain ⟨h3, h4⟩ := hasFamilySizeWithAdvice.norm2 cone hqMem
  have h5 := (hasFamilySizeWithAdvice.norm2 cone hProdMem2).1
  have hNormEq := congrArg norm (h4 (G * domainActionMatrix D γ))
  rw [hq] at h3 hNormEq
  rw [mul_assoc, show domainActionMatrix D γ = _ from (hMapCastComm γ.1).symm, ← Matrix.map_mul, eγ, Matrix.map_mul, h2, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hσ.le, hMapCastComm] at hNormEq
  obtain ⟨C, c, h7, -⟩ := (cone D).2.2.2.2
  refine mul_right_cancel₀ (h7 _ ho).1.ne' ?_
  change _ = ‖D.idx5 (G * domainActionMatrix D γ) y‖ * _ at hNormEq
  generalize ‖D.idx5 (G * domainActionMatrix D γ) y‖ = j at *
  generalize ‖D.idx5 (q.map ofRealHom) D.y₀‖ = det_ne_zero_of_equivariant at *
  generalize ‖D.idx5 ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀‖ = jp at *
  generalize blockMinGram D ((g₀ * (e * (g₁ * k))) *ᵥ D.y₀) = gp at *
  linear_combination (-j ^ 2 * gp) * h3 + σ ^ 2 * blockMinGram D y * h5 - gp * blockMinGram D y * (σ * jp + j * det_ne_zero_of_equivariant) * hNormEq

end PureShimura2.EntrywiseAnalyticAt.G.I
