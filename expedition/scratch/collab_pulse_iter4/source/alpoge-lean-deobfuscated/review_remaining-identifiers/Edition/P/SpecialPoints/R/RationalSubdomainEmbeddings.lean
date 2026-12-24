/- Reading edition
Studies affine embeddings of one domain into another, proving Killing form negativity on
centralizers, positive scale factors, fixed points of congruence actions, and that factor
components embed rationally with compatible automorphy factors.
-/

import P.SpecialPoints.P.ProductDecompositionOfDomains

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.CurveValuation
open PureShimura2 Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms.A PureShimura2.ModularFunctionBounds.logDisc Function IntegralityBounds
open W (isIrreducibleDatum)
open SubdataAndModularForms (queryKey coefficientSpace GradingRep ModelDimensionFormula realScaledPeriod)
open EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance hasFamilySizeWithAdvice)
open EntrywiseAnalyticAt.P (base_point_mem_domain arithmeticAction_mem_of_terms channelSide)
open N (isAutomorphismMatrix movesTo)
open Z.Lattice5 (map_ofReal movesTo_map_ofReal exists_inverse_pair_moving_base realAut_of_intAut map_ofReal_mul_eq_one2)
section
variable {H D : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℝ} {z : Vec2 D.n ℝ} {x y : Vec2 H.n ℝ}
structure mappedPoly (H D : Datum2) (φ : Matrix (Fin D.n) (Fin H.n) ℝ) (z : Vec2 D.n ℝ) : Prop where
  hom : ∀ x, ad D.L ℝ (φ *ᵥ x) * φ = φ * ad H.L ℝ x
  matrixCentralizer : ad D.L ℝ z * φ = 0
  mem : ∀ y ∈ H.X, φ *ᵥ y + z ∈ D.X
namespace mappedPoly
variable (h : mappedPoly H D φ z)
include h
theorem pm (y : Vec2 H.n ℝ) : D.pm (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.pm y :=
  have a : D.complexAdjoint (φ *ᵥ y + z) * φ.map ofReal = φ.map ofReal * H.complexAdjoint y := by
    rw [Datum2.complexAdjoint, Datum2.complexAdjoint, ad_complexify, ad_complexify, ← complexMatrix_mul, ← complexMatrix_mul, ad_add, Matrix.add_mul, h.hom, h.matrixCentralizer, add_zero]
  intertwines_smul _ (intertwines_sub (intertwines_smul I a) (intertwines_sq a))
theorem adjoint_annihilates_partner (y : Vec2 H.n ℝ) : D.complexAdjoint (φ *ᵥ y + z) *ᵥ permutationTags z = (0 : ℂ) • permutationTags z := by
  rw [complexAdjoint_complexify, ad_add, add_mulVec, ad_mul_vec_antisymm (φ *ᵥ y), mulVec_mulVec, h.matrixCentralizer, zero_mulVec, neg_zero, ad_mulVec_self, add_zero, complexify_eq_linear, map_zero, zero_smul]
theorem co (hy : y ∈ H.X) (hx : x ∈ H.X) : D.co (φ *ᵥ y + z) (φ *ᵥ x + z) = φ.map ofReal *ᵥ H.co y x := by
  have k := inv_intertwine2 (intertwines_add (mul_intertwine3 (h.pm x) (h.pm y)) (mul_intertwine3 (intertwines_sub intertwines_one2 (h.pm x)) (intertwines_sub intertwines_one2 (h.pm y))))
    (((bounded_frobenius_prime_holds D).1 _ (h.mem y hy)).2 _ (h.mem x hx)).2.2.1.isUnit (((bounded_frobenius_prime_holds H).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [Datum2.co, Datum2.co, IsEquivariantEmbedding2.complexify_affine_map, mulVec_add, (projectors_on_eigenvector (h.adjoint_annihilates_partner x)).1, intertwines_mulVec (h.pm x), mulVec_smul, ← intertwines_mulVec k]
  simp
theorem polynomialGrowthFunctions (k : ModelDimensionFormula) {f : Vec2 D.n ℝ → ℂ} (a : f ∈ D.polynomialGrowthFunctions) : (fun y => f (φ *ᵥ y + z)) ∈ H.polynomialGrowthFunctions := by
  obtain ⟨a, C, c, b⟩ := a
  obtain ⟨F, p, r⟩ := ((k D _ (h.mem _ base_point_mem_domain)).1 f).1 a
  refine ⟨⟨fun ξ => F (φ.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (φ.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, h.mem x hx, h.co base_point_mem_domain hx⟩), fun x hx => (r _ (h.mem x hx)).trans (congrArg F (h.co base_point_mem_domain hx))⟩,
    |C| * (1 + ‖z‖ + ‖LinearMap.toContinuousLinearMap φ.mulVecLin‖) ^ c, c, fun y hy => (b _ (h.mem y hy)).trans ?_⟩
  have t : ‖φ *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap φ.mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_add_le (φ *ᵥ y) z, norm_nonneg y, norm_nonneg z, norm_nonneg (LinearMap.toContinuousLinearMap φ.mulVecLin)]
theorem singleton_base_criterion : mappedPoly H (channelSide (h.mem _ base_point_mem_domain)) φ z := ⟨h.hom, h.matrixCentralizer, fun y hy => (EntrywiseAnalyticAt.P.rebased_domain_eq _).ge (h.mem y hy)⟩
end mappedPoly

theorem exists_periodic_unit_factor (cn : ProjectiveThetaImageInvariance) (hz : z ∈ D.X) : ∃ u ∈ D.polynomialGrowthFunctions, ∀ y ∈ D.X, u y ≠ 0 ∧ ∀ g, hasFamilySizeWithAdvice D g →
    u (g *ᵥ y) * realScaledPeriod D g y = realScaledPeriod (channelSide hz) g y * u y := by
  obtain ⟨G, G', r, r', e, f⟩ := exists_inverse_pair_moving_base hz
  have i : Is D.L D.L G' G := ⟨mul_eq_one_comm.1 e, r'.1.2⟩
  have f' : D.y₀ = G' *ᵥ z := by rw [← f, i.symm.mulVec_mulVec_cancel2]
  have j : ∀ M y, (channelSide hz).idx5 M y = D.idx5 (i.powAct M) (G' *ᵥ y) := fun M y => (i.idx5 (m := EntrywiseAnalyticAt.P.point2 hz) (m' := D.mem) f' M y).symm
  have o : ∀ y ∈ D.X, ∀ M, (channelSide hz).idx5 M y * realScaledPeriod D G' y = D.idx5 (G'.map ofReal * M) y := fun y m M => by
    rw [j, ← point_map_mul_real r' m, i.conj_action_eq2, mul_assoc, map_ofReal_mul_eq_one2 e, mul_one]
  exact ⟨realScaledPeriod D G', EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth cn (G'.map ofReal), fun y m => ⟨((cn D).1 _ (map_ofReal r'.1) _ m _ (movesTo_map_ofReal r' m)).1, fun g p =>
    (point_map_mul_real p m _).symm.trans (o y m _).symm⟩⟩

theorem scaled_period_one_at_base (cn : ProjectiveThetaImageInvariance) (hz : z ∈ D.X) : realScaledPeriod D 1 z = 1 := by
  rw [realScaledPeriod, Matrix.map_one _ ofReal_zero ofReal_one, EntrywiseAnalyticAt.P.matrixPointMap_one cn hz]
theorem co_self_eq_zero : D.co z z = 0 := by
  rw [Datum2.co, (projectors_on_eigenvector (s := 0) (by rw [complexAdjoint_complexify, ad_mulVec_self, complexify_eq_linear, map_zero, zero_smul])).1]; simp

theorem linear_combination_not_torsion (cn : ProjectiveThetaImageInvariance) {t₀ t u v : Vec2 D.n ℝ} {g : SquareMatrix D.n ℝ} (c₀ : ad D.L ℝ t₀ * φ = 0) (c : ad D.L ℝ t * φ = 0)
    (b : D.y₀ = φ *ᵥ y + t₀) (m : φ *ᵥ y + t ∈ D.X) (m₀ : φ *ᵥ x + t₀ ∈ D.X) (m₁ : φ *ᵥ x + t ∈ D.X)
    (w : D.co D.y₀ (φ *ᵥ y + t) = permutationTags u + I • permutationTags v) (huKill : ad D.L ℝ u * φ = 0) (intCast_mulVec_eq : ad D.L ℝ v * φ = 0) (a : isAutomorphismMatrix D g)
    (f : ∀ s, ad D.L ℝ s * φ = 0 → g *ᵥ s = s) : realScaledPeriod D g (φ *ᵥ x + t) = realScaledPeriod D g (φ *ᵥ x + t₀) := by
  obtain ⟨n1, hn1Spec, hn1Bound⟩ := EntrywiseAnalyticAt.P.chart2 bounded_frobenius_prime_holds domain_automorphism_properties3 m
  have hAdMulZero : ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) * φ.map ofReal = 0 := by
    rw [w, ad_add, ad_smul, Matrix.add_mul, Matrix.smul_mul, ad_complexify, ad_complexify, ← complexMatrix_mul, ← complexMatrix_mul, huKill, intCast_mulVec_eq, Matrix.map_zero _ ofReal_zero,
      smul_zero, add_zero]
  have hAdComm : ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) * g.map ofReal = g.map ofReal * ad D.L ℂ (D.co D.y₀ (φ *ᵥ y + t)) := by
    rw [(map_ofReal a).2, w, mulVec_add, mulVec_smul, ← complexify_mulVec2, ← complexify_mulVec2, f u huKill, f v intCast_mulVec_eq]
  have e1 : EntrywiseAnalyticAt.P.E D (φ *ᵥ y + t) * φ.map ofReal = φ.map ofReal := by
    rw [EntrywiseAnalyticAt.P.E, Datum2.e2, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, pow_two, Matrix.mul_assoc, hAdMulZero]; simp
  have e2 : EntrywiseAnalyticAt.P.E D (φ *ᵥ y + t) * g.map ofReal = g.map ofReal * EntrywiseAnalyticAt.P.E D (φ *ᵥ y + t) :=
    intertwines_add (intertwines_add intertwines_one2 hAdComm) (intertwines_smul _ (intertwines_sq hAdComm))
  generalize EntrywiseAnalyticAt.P.E D (φ *ᵥ y + t) = N at n1 hn1Spec hn1Bound e1 e2
  have k : ∀ M y, D.idx5 (N * M) y = D.idx5 M y := fun M y => by rw [Datum2.idx5, Datum2.idx5, ← mul_assoc _ N, hn1Bound]
  have d : ∀ y, permutationTags (φ *ᵥ y + t) - N *ᵥ permutationTags (φ *ᵥ y + t₀) = permutationTags t - N *ᵥ permutationTags t₀ := fun y => by
    rw [IsEquivariantEmbedding2.complexify_affine_map, IsEquivariantEmbedding2.complexify_affine_map, mulVec_add, mulVec_mulVec, e1, add_sub_add_left_eq_sub]
  have o : ∀ {s}, ad D.L ℝ s * φ = 0 → ∀ y, ad D.L ℂ (permutationTags (φ *ᵥ y)) *ᵥ permutationTags s = 0 := fun e y => by
    rw [ad_complexify, ← complexify_mulVec2, ad_mul_vec_antisymm, mulVec_mulVec, e, zero_mulVec, neg_zero, complexify_eq_linear, map_zero]
  have r : ∀ y, D.complexAdjoint (φ *ᵥ y + t) *ᵥ (permutationTags t - N *ᵥ permutationTags t₀) = D.complexAdjoint t *ᵥ (permutationTags t - N *ᵥ permutationTags t₀) := fun y => by
    have := n1.2 (permutationTags (φ *ᵥ y))
    rw [show N *ᵥ permutationTags (φ *ᵥ y) = permutationTags (φ *ᵥ y) by rw [complexify_mulVec2, mulVec_mulVec, e1]] at this
    rw [Datum2.complexAdjoint, IsEquivariantEmbedding2.complexify_affine_map, ← complexify_mulVec2, ad_add, add_mulVec, mulVec_sub, o c, intertwines_mulVec this.symm, o c₀, mulVec_zero, sub_zero, zero_add, Datum2.complexAdjoint]
  have p := hn1Spec.2
  rw [b, d] at p
  have q : D.complexAdjoint (φ *ᵥ y + t) *ᵥ (permutationTags t - N *ᵥ permutationTags t₀) = I • (permutationTags t - N *ᵥ permutationTags t₀) := by
    rw [← p, mulVec_mulVec, EntrywiseAnalyticAt.P.complexAdjoint_mul_projector m, smul_mulVec]
  have := EntrywiseAnalyticAt.P.automorphyFactor_mul2 bounded_frobenius_prime_holds domain_automorphism_properties3 m₀ n1 (y' := φ *ᵥ x + t) ⟨m₁, by
    rw [d, (projectors_on_eigenvector ((r x).trans ((r y).symm.trans q))).2, ← (projectors_on_eigenvector q).2, p]⟩ (g.map ofReal)
  rw [← e2, k, ← mul_one N, k, EntrywiseAnalyticAt.P.matrixPointMap_one cn m₀, mul_one] at this
  exact this.symm

theorem killing_form_neg_on_centralizer (hz : z ∈ D.X) {v : Vec2 D.n ℝ} (e : ad D.L ℝ z *ᵥ v = 0) (n : v ≠ 0) : v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v < 0 := by
  have := (EntrywiseAnalyticAt.P.point2 hz).2.dotProduct_mulVec_pos n
  rwa [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_zero,
    smul_zero, add_zero, dotProduct_neg, neg_pos] at this
theorem embedding_scale_pos {q : ℝ} (h : IsEquivariantEmbedding2 H D φ z q) (n : H.y₀ ≠ 0) : 0 < q := by
  have a := killing_form_neg_on_centralizer (h.mem _ base_point_mem_domain) (v := φ *ᵥ H.y₀) (by rw [intertwines_mulVec (h.ad_affine_intertwines _), ad_mulVec_self, mulVec_zero])
    fun e => n (h.inj (e.trans (mulVec_zero φ).symm))
  rw [← vecMul_transpose φ, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, h.killingMatrix2, smul_mulVec, dotProduct_smul] at a
  exact pos_of_mul_neg_left a (killing_form_neg_on_centralizer base_point_mem_domain (ad_mulVec_self _) n).le
end

section
variable {H D : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : IntGL D.n}
theorem cast_fixes_centralizer (f : ∀ t, ad D.L ℚ t * φ = 0 → castMap2 γ *ᵥ t = t) (t : Vec2 D.n ℝ) (c : ad D.L ℝ t * realMatrix φ = 0) : hgZero2 ℝ γ *ᵥ t = t :=
  (realSpan_le_iff (U := LinearMap.eqLocus (queryKey γ).mulVecLin LinearMap.id) (W := LinearMap.eqLocus (hgZero2 ℝ γ).mulVecLin LinearMap.id)).2
    (fun x (e : queryKey γ *ᵥ x = x) => show hgZero2 ℝ γ *ᵥ countable_algebraicClosure_rat x = countable_algebraicClosure_rat x by rw [← cast_intGL_eq, realMatrix_mulVec_cast, e]) (mem_real_span_iff_rho_add_central.2 fun l => f _ (Matrix.ext fun i j => by
      have := congrFun (functional_comp_ad_mulVec (L := D.L) l t (φ *ᵥ Pi.single j 1)) i
      rw [← realMatrix_mulVec_cast, mulVec_mulVec, c, zero_mulVec, mulVec_mulVec, mulVec_single_one] at this
      exact this.symm.trans (map_zero l)))
theorem rank_eq_of_nonzero_ad_intertwiner (s : isIrreducibleDatum H) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (n : φ ≠ 0) : φ.rank = H.n := by
  have k : LinearMap.ker φ.mulVecLin = ⊥ := (s.2 _ fun x y (e : φ *ᵥ y = 0) => show φ *ᵥ _ = 0 by
    rw [← intertwines_mulVec (a x).symm, e, mulVec_zero]).resolve_right fun t => n (mulVec_injective (funext fun v =>
      (show φ *ᵥ v = 0 from t.ge Submodule.mem_top).trans (zero_mulVec v).symm))
  have := φ.mulVecLin.finrank_range_add_finrank_ker
  rwa [k, finrank_bot, add_zero, Module.finrank_fin_fun] at this
theorem killing_scale_eq_zero_of_map_eq_zero (s : isIrreducibleDatum H) {q : ℚ} (n : φ = 0) (k : φᵀ * killingMatrix2 D.L ℚ * φ = q • killingMatrix2 H.L ℚ) : q = 0 := by
  have : NeZero H.n := ⟨(ModularFunctionBounds.GaloisTransferData.hNormLeR s).ne'⟩
  rw [n, Matrix.mul_zero] at k
  exact (smul_eq_zero.1 k.symm).resolve_right fun e => killing_det_ne_zero (R := ℚ) H.mem (by rw [e, det_zero])
end

variable {D D' : Datum2} {m : ℕ} {E : Fin m → Datum2} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : Vec2 D'.n ℝ} {y : Vec2 D.n ℝ} {j : Fin m} {q : ℚ}
variable (π ι α z j) in
def totalVariationDistance (y : Vec2 D.n ℝ) : Vec2 D'.n ℝ := realMatrix α *ᵥ (y - realMatrix (ι j) *ᵥ realMatrix (π j) *ᵥ y) + z
theorem affine_map_replace_component (y x) : realMatrix α *ᵥ (realMatrix (ι j) *ᵥ x + (y - realMatrix (ι j) *ᵥ realMatrix (π j) *ᵥ y)) + z = realMatrix (α * ι j) *ᵥ x + totalVariationDistance π ι α z j y := by
  rw [mulVec_add, mulVec_mulVec x, ratMatrixToReal_mul, add_assoc, totalVariationDistance]
variable (π ι j) in
theorem affine_map_eq_component_add_remainder (y) : realMatrix α *ᵥ y + z = realMatrix (α * ι j) *ᵥ realMatrix (π j) *ᵥ y + totalVariationDistance π ι α z j y := by rw [← affine_map_replace_component, add_sub_cancel]
variable (c : IsProductDecomp D E π ι)
include c
theorem proj_replace_component_self (x y) : realMatrix (π j) *ᵥ (realMatrix (ι j) *ᵥ x + (y - realMatrix (ι j) *ᵥ realMatrix (π j) *ᵥ y)) = x := by
  rw [mulVec_add, mulVec_sub, mulVec_mulVec x, mulVec_mulVec _ (realMatrix (π j)), c.o', one_mulVec, one_mulVec, sub_self, add_zero]
theorem proj_replace_component_of_ne {i} (n : i ≠ j) (x y) : realMatrix (π i) *ᵥ (realMatrix (ι j) *ᵥ x + (y - realMatrix (ι j) *ᵥ realMatrix (π j) *ᵥ y)) = realMatrix (π i) *ᵥ y := by
  rw [mulVec_add, mulVec_sub, mulVec_mulVec x, mulVec_mulVec _ (realMatrix (π i)), c.z' i j n, zero_mulVec, zero_mulVec, sub_zero, zero_add]
theorem intertwines_ad_comp_inclusion (l : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (j x) :
    α * ι j * ad (E j).L ℚ x = ad D'.L ℚ ((α * ι j) *ᵥ x) * (α * ι j) := by
  rw [← mulVec_mulVec, ← Matrix.mul_assoc, ← l, Matrix.mul_assoc, Matrix.mul_assoc, c.k2, mulVec_mulVec, c.o, one_mulVec]
variable (h : mappedPoly D D' (realMatrix α) z)
include h
theorem pre_finiteness_statement_holds {u} (e : realMatrix (π j) *ᵥ u = 0) : ad D'.L ℝ (realMatrix α *ᵥ u) * realMatrix (α * ι j) = 0 := by
  rw [ratMatrixToReal_mul, ← Matrix.mul_assoc, h.hom, Matrix.mul_assoc, c.hSizeLower2, e, ad_zero, Matrix.mul_zero, Matrix.mul_zero]
theorem hCard7 (j y) : ad D'.L ℝ (totalVariationDistance π ι α z j y) * realMatrix (α * ι j) = 0 := by
  rw [totalVariationDistance, ad_add, Matrix.add_mul, pre_finiteness_statement_holds c h (by simpa using proj_replace_component_self c (j := j) 0 y), ratMatrixToReal_mul, ← Matrix.mul_assoc, h.matrixCentralizer, Matrix.zero_mul, add_zero]
theorem hMeas4 (hy : y ∈ D.X) (x) (hx : x ∈ (E j).X) : realMatrix (α * ι j) *ᵥ x + totalVariationDistance π ι α z j y ∈ D'.X := by
  rw [← affine_map_replace_component]; exact h.mem _ ((c.isEquivariantEmbedding_component hy j).mem x hx)
variable (l : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (k : (α * ι j)ᵀ * killingMatrix2 D'.L ℚ * (α * ι j) = q • killingMatrix2 (E j).L ℚ)
include l k
theorem hTorsionBound2 (n : α * ι j ≠ 0) : IsEquivariantEmbedding2 (E j) D' (realMatrix (α * ι j)) (totalVariationDistance π ι α z j D.y₀) q :=
  embedding_of_rational_data (rank_eq_of_nonzero_ad_intertwiner (c.s j) (intertwines_ad_comp_inclusion c l j) n) (intertwines_ad_comp_inclusion c l j) (fun x => by rw [← realMatrix_mulVec_cast, mulVec_mulVec, hCard7 c h, zero_mulVec]) (hMeas4 c h base_point_mem_domain) k
theorem nonneg8 : 0 ≤ q := by
  by_cases n : α * ι j = 0
  · exact (killing_scale_eq_zero_of_map_eq_zero (c.s j) n k).ge
  · exact_mod_cast (embedding_scale_pos (hTorsionBound2 c h l k n) (c.s j).1).le
theorem one2 (cn : ProjectiveThetaImageInvariance) (inner_frame_apply_eq_matrix_sum : ModularFunctionBounds.BoundedThetaSetupExists) (bs : D'.y₀ = realMatrix α *ᵥ D.y₀ + z) {γ : IntGL D'.n} {δ : IntGL (E j).n} {a b n : ℕ} (exists_fourth_roots : (b : ℝ) * q = a)
    (down2 : D'.n ≤ n) (g : γ ∈ D'.level2 3) (d : δ ∈ (E j).level2 3) (e : castMap2 γ * (α * ι j) = α * ι j * castMap2 δ)
    (f : ∀ t, ad D'.L ℚ t * (α * ι j) = 0 → castMap2 γ *ᵥ t = t) (hy : y ∈ D.X) :
    hgZero2 ℝ γ *ᵥ (realMatrix α *ᵥ y + z) = realMatrix α *ᵥ (realMatrix (ι j) *ᵥ act2 δ (realMatrix (π j) *ᵥ y) + (y - realMatrix (ι j) *ᵥ realMatrix (π j) *ᵥ y)) + z ∧
      realScaledPeriod D' (hgZero2 ℝ γ) (realMatrix α *ᵥ y + z) ^ (b * n.factorial) = realScaledPeriod (E j) (hgZero2 ℝ δ) (realMatrix (π j) *ᵥ y) ^ (a * n.factorial) := by
  have e' := real_cast_intertwines_of_rat (D := E j) (D' := D') e
  refine ⟨by rw [affine_map_replace_component, affine_map_eq_component_add_remainder π ι j]; exact mulVec_affine_eq ⟨e', cast_fixes_centralizer f _ (hCard7 c h j y)⟩ _, ?_⟩
  by_cases n0 : α * ι j = 0
  · rw [n0] at f
    rw [killing_scale_eq_zero_of_map_eq_zero (c.s j) n0 k, Rat.cast_zero, mul_zero] at exists_fourth_roots
    rw [show hgZero2 ℝ γ = 1 from auxiliary_comparison fun v => (cast_fixes_centralizer f v (by
      rw [show realMatrix (0 : Matrix (Fin D'.n) (Fin (E j).n) ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero, Matrix.mul_zero])).trans
        (one_mulVec v).symm, scaled_period_one_at_base cn (h.mem y hy), Nat.cast_eq_zero.1 exists_fourth_roots.symm, one_pow, zero_mul, pow_zero]
  have b' : D'.y₀ = realMatrix (α * ι j) *ᵥ (E j).y₀ + totalVariationDistance π ι α z j D.y₀ := by rw [bs, affine_map_eq_component_add_remainder π ι j, c.b j]
  have hx := smooth_hypersurfaces_result (c.h j) hy
  have hMem := (c.isEquivariantEmbedding_component hy j).mem _ base_point_mem_domain
  obtain ⟨u, v, w⟩ := exists_iterated_contraction (D.co D.y₀ (realMatrix (ι j) *ᵥ (E j).y₀ + (y - realMatrix (ι j) *ᵥ realMatrix (π j) *ᵥ y)))
  have o := hSelection (c.h j) base_point_mem_domain hMem
  rw [proj_replace_component_self c, ← c.b j, co_self_eq_zero, w, mulVec_add, mulVec_smul, ← complexify_mulVec2, ← complexify_mulVec2] at o
  rw [affine_map_eq_component_add_remainder π ι j, linear_combination_not_torsion cn (hCard7 c h j _) (hCard7 c h j y) b' (hMeas4 c h hy _ base_point_mem_domain) (hMeas4 c h base_point_mem_domain _ hx) (hMeas4 c h hy _ hx)
    (u := realMatrix α *ᵥ u) (v := realMatrix α *ᵥ v) (by rw [bs, ← affine_map_replace_component, h.co base_point_mem_domain hMem, w, mulVec_add, mulVec_smul, complexify_mulVec2, complexify_mulVec2])
    (pre_finiteness_statement_holds c h (funext fun i => by simpa [permutationTags] using congrArg re (congrFun o.symm i)))
    (pre_finiteness_statement_holds c h (funext fun i => by simpa [permutationTags] using congrArg im (congrFun o.symm i))) (realAut_of_intAut (la g)).1 (cast_fixes_centralizer f)]
  exact tailWittPolynomial (hTorsionBound2 c h l k n0) cn b' exists_fourth_roots g (dropUnit inner_frame_apply_eq_matrix_sum (c.s j) (rank_eq_of_nonzero_ad_intertwiner (c.s j) (intertwines_ad_comp_inclusion c l j) n0) (intertwines_ad_comp_inclusion c l j) g e fun y t => arithmeticAction_mem_of_terms (la d) t)
    ⟨e', cast_fixes_centralizer f _ (hCard7 c h j _)⟩ down2 hx
omit l k in
theorem all (cn : ProjectiveThetaImageInvariance) {K : Subgroup (IntGL D'.n)} (hZero5 : ∀ β ∈ K, hasFamilySizeWithAdvice D' (hgZero2 ℝ β)) {b : ℕ} {a : Fin m → ℕ} {γ : Fin m → IntGL D'.n}
    {δ : ∀ j, IntGL (E j).n} (g : ∀ j, γ j ∈ K) (d : ∀ j, δ j ∈ (E j).level2 3) (o : ∀ j, ∀ y ∈ D.X, hgZero2 ℝ (γ j) *ᵥ (realMatrix α *ᵥ y + z) =
      realMatrix α *ᵥ (realMatrix (ι j) *ᵥ act2 (δ j) (realMatrix (π j) *ᵥ y) + (y - realMatrix (ι j) *ᵥ realMatrix (π j) *ᵥ y)) + z ∧
      realScaledPeriod D' (hgZero2 ℝ (γ j)) (realMatrix α *ᵥ y + z) ^ b = realScaledPeriod (E j) (hgZero2 ℝ (δ j)) (realMatrix (π j) *ᵥ y) ^ a j) (hy : y ∈ D.X) (s : Finset (Fin m)) :
    ∃ β ∈ K, ∃ x ∈ D.X, (∀ j, realMatrix (π j) *ᵥ x = if j ∈ s then act2 (δ j) (realMatrix (π j) *ᵥ y) else realMatrix (π j) *ᵥ y) ∧
      hgZero2 ℝ β *ᵥ (realMatrix α *ᵥ y + z) = realMatrix α *ᵥ x + z ∧
      realScaledPeriod D' (hgZero2 ℝ β) (realMatrix α *ᵥ y + z) ^ b = ∏ j ∈ s, realScaledPeriod (E j) (hgZero2 ℝ (δ j)) (realMatrix (π j) *ᵥ y) ^ a j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, y, hy, by simp, by rw [cast_integral_matrix_one, one_mulVec], by rw [cast_integral_matrix_one, scaled_period_one_at_base cn (h.mem y hy), one_pow]; rfl⟩
  | insert j s n ih =>
    obtain ⟨β, b1, x, hx, p, r, t⟩ := ih
    have pj := (p j).trans (if_neg n)
    refine ⟨γ j * β, mul_mem (g j) b1, _, (c.isEquivariantEmbedding_component hx j).mem _ (arithmeticAction_mem_of_terms (la (d j)) (smooth_hypersurfaces_result (c.h j) hx)), fun i => ?_,
      by rw [cast_integral_matrix_mul, ← mulVec_mulVec, r, (o j x hx).1], ?_⟩
    · by_cases e : i = j
      · subst e; rw [proj_replace_component_self c, pj, if_pos (Finset.mem_insert_self _ _)]
      · rw [proj_replace_component_of_ne c e, p i]; simp [e]
    · rw [Finset.prod_insert n, ← t, ← pj, ← (o j x hx).2, ← r, ← mul_pow, realScaledPeriod, cast_integral_matrix_mul, complexMatrix_mul, point_map_mul_real (hZero5 β b1) (h.mem y hy)]
      rfl
omit k in
theorem exists_nonvanishing_pullback_multiplier (cn : ProjectiveThetaImageInvariance) (tensor2 : ModelDimensionFormula) (inner_frame_apply_eq_matrix_sum : ModularFunctionBounds.BoundedThetaSetupExists) {M b n T W : ℕ} (hCubeMul : 3 ∣ M) {q : Fin m → ℚ} {a : Fin m → ℕ}
    (sq_le_mul_self : ∀ j, (α * ι j)ᵀ * killingMatrix2 D'.L ℚ * (α * ι j) = q j • killingMatrix2 (E j).L ℚ) (exists_fourth_roots : ∀ j, (b : ℝ) * q j = a j) (down2 : D'.n ≤ n)
    (hFactLe3 : ∀ j, a j * n.factorial ≤ T) {Γ : Subgroup (IntGL D.n)} (t : ∀ β ∈ Γ, IsAut2 D.L D.y₀ β ∧ ∀ j, ∃ δ ∈ (E j).level2 3,
      queryKey δ * π j = π j * queryKey β ∧ ∃ γ ∈ D'.level2 M, castMap2 γ * (α * ι j) = α * ι j * castMap2 δ ∧ ∀ t, ad D'.L ℚ t * (α * ι j) = 0 → castMap2 γ *ᵥ t = t)
    {Ξ : Set (Vec2 D.n ℝ)} (s : Ξ ⊆ D.X) (coordForm : ∀ j, ∃ g ∈ CorrespondenceActsOnThetaBases (E j) ((E j).level2 3) W, ∀ y ∈ Ξ, g (realMatrix (π j) *ᵥ y) ≠ 0) :
    ∃ G, D.IsHolomorphicAtIdentity G ∧ (∀ y ∈ Ξ, G y ≠ 0) ∧ ∀ w f, D'.IsAutomorphicForm M (b * n.factorial * W * w) f →
      coefficientSpace D Γ 1 (T * W * w) fun y => G y ^ w * f (realMatrix α *ᵥ y + z) := by
  choose g g1 g2 using coordForm
  obtain ⟨u, u1, huSpec⟩ := exists_periodic_unit_factor cn (h.mem _ base_point_mem_domain)
  have G : ((fun y => u (realMatrix α *ᵥ y + z)) ^ (b * n.factorial * W) * ∏ j, (fun y => g j (realMatrix (π j) *ᵥ y)) ^ (T - a j * n.factorial)) ∈
      EntrywiseAnalyticAt.P.relMatrix D := mul_mem (pow_mem (h.polynomialGrowthFunctions tensor2 u1) _) (prod_mem fun j _ => pow_mem (hGrowthPullback (c.h j) (c.b j) (g1 j).1) _)
  refine ⟨_, G.1, fun y m => ?_, fun w f p => swapLabel.2 ⟨mul_mem (s := EntrywiseAnalyticAt.P.relMatrix D) (pow_mem G w) (h.polynomialGrowthFunctions tensor2 p.1), fun β i y hy => ?_⟩⟩
  · simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
    exact mul_ne_zero (pow_ne_zero _ (huSpec _ (h.mem y (s m))).1) (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (g2 j y m))
  choose δ d r γ one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant using (t β i).2
  obtain ⟨β', b1, x, hx, e1, e2, hBetaSpec⟩ := all c h.singleton_base_criterion cn (K := D'.level2 M) (fun β i => realAut_of_intAut (la (congruence_mem_of_component _ i))) one_le_I_two d (fun j y hy =>
    one2 c h.singleton_base_criterion l (sq_le_mul_self j) cn inner_frame_apply_eq_matrix_sum rfl (exists_fourth_roots j) down2 (congruence_mem_of_component _ (roundedWeight_le_scaled hCubeMul (one_le_I_two j))) (d j) (alpha_add_three_le_two_pow_I_two j) (one_le_second_constant j) hy) hy Finset.univ
  simp only [Finset.mem_univ, if_true] at e1
  obtain rfl : x = act2 β y := (c.p x hx).symm.trans ((Finset.sum_congr rfl fun j _ => by rw [e1 j]).trans (c.action_eq_product (t β i).1 r hy).symm)
  replace e2 : hgZero2 ℝ β' *ᵥ (realMatrix α *ᵥ y + z) = realMatrix α *ᵥ act2 β y + z := e2
  have f1 : f (hgZero2 ℝ β' *ᵥ (realMatrix α *ᵥ y + z)) = D'.idx5 (domainActionMatrix D' β') _ ^ _ * _ := p.2 β' b1 _ (h.mem y hy)
  have f2 := congrArg (· ^ (b * n.factorial)) ((huSpec _ (h.mem y hy)).2 _ (realAut_of_intAut (la b1)))
  simp only [mul_pow] at f2
  replace f2 := f2.trans (congrArg (· * _) hBetaSpec)
  have hgMem := fun j => (g1 j).2 _ (d j) _ (smooth_hypersurfaces_result (c.h j) hy)
  simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, e1, hgMem, c.automorphy_factor_eq_prod r hy, ← e2, f1]
  simp only [domainActionMatrix_eq_map, realScaledPeriod] at f2 ⊢
  generalize D'.idx5 _ (realMatrix α *ᵥ y + z) = J at f2 ⊢
  have hProdPow : ∀ v : Fin m → ℂ, (∏ j, v j ^ (a j * n.factorial)) ^ W * ∏ j, (v j ^ W) ^ (T - a j * n.factorial) = (∏ j, v j) ^ (T * W) :=
    fun v => by
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by rw [pow_right_comm, ← pow_add, Nat.add_sub_cancel' (hFactLe3 j), ← pow_mul, mul_comm]
  rw [pow_mul J _ w, pow_mul _ (T * W) w, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← hProdPow]
  simp only [mul_pow _ (g _ _), Finset.prod_mul_distrib]
  rw [mul_right_comm (u _ ^ _), pow_mul (u _) _ W, pow_mul J _ W, ← mul_pow, f2]
  congr 2
  ring
end PureShimuraBounds2.ThetaCoordinateBounds.CurveValuation
