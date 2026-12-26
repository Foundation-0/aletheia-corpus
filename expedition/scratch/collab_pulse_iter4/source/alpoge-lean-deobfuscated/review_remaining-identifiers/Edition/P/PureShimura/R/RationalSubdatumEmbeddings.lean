/- Reading edition
Builds real subdomain embeddings from rational intertwining data of full rank, proves the
Killing-form scale factor is positive, and transfers congruence membership and holomorphic
functions along such embeddings.
-/

import P.PureShimura.A.AutomorphismsAndCongruenceTransfer
import P.PureShimura.S.SiegelPeriodMatrixCoordinates

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.logDisc
open Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A
open W (FrameworkConditions isIrreducibleDatum IsTrivialOn realSquareMatrix reindexRat)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram ProjectiveThetaImageInvariance domainActionMatrix)
open EntrywiseAnalyticAt.P (base_point_mem_domain)
open Z.Lattice5 (realAut_of_intAut)

variable {H D : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : Vec2 D.n ℝ} {q : ℚ} {l : SquareMatrix D.n ℚ} {γ : IntGL D.n} {γ' : IntGL H.n}
theorem exists_leftInverse_of_rank_eq {a b : ℕ} {φ : Matrix (Fin a) (Fin b) ℚ} (r : φ.rank = b) : ∃ ψ : Matrix (Fin b) (Fin a) ℚ, ψ * φ = 1 := by
  obtain ⟨s, e⟩ := φ.mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := φ.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = b from r] at this
    omega))
  exact ⟨LinearMap.toMatrix' s, mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e v)⟩
theorem cast_killing (D : Datum2) : realMatrix (killingMatrix2 D.L ℚ) = killingMatrix2 D.L ℝ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem cast_intGL_eq {n : ℕ} (γ : IntGL n) : realMatrix (queryKey γ) = hgZero2 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem domainActionMatrix_eq_map (γ : IntGL D.n) : domainActionMatrix D γ = (hgZero2 ℝ γ).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
theorem congruence_mem_of_component {y : Vec2 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} (g : γ ∈ D.level2 M) : γ ∈ (EntrywiseAnalyticAt.P.channelSide hy).level2 M :=
  let p := ((canonical_heights_holds3 D M).1 γ).1 g
  Subgroup.subset_closure ⟨⟨p.1.1, (component_eq_domain hy).symm ▸ p.1.2⟩, p.2⟩
theorem embedding_of_rational_data (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (c : ∀ x, ad D.L ℝ z *ᵥ countable_algebraicClosure_rat (φ *ᵥ x) = 0)
    (m : ∀ y ∈ H.X, realMatrix φ *ᵥ y + z ∈ D.X) (k : φᵀ * killingMatrix2 D.L ℚ * φ = q • killingMatrix2 H.L ℚ) : IsEquivariantEmbedding2 H D (realMatrix φ) z q where
  hom x := by
    induction (mem_realSpan_top : x ∈ _) using Submodule.span_induction with
    | mem x b =>
      obtain ⟨x, -, rfl⟩ := b
      rw [realMatrix_mulVec_cast, ad_rat_cast_real, ad_rat_cast_real, ← ratMatrixToReal_mul, ← a, ratMatrixToReal_mul]
    | zero => simp [ad_zero]
    | add x z _ _ a b => rw [mulVec_add, ad_add, ad_add, intertwines_add a b]
    | smul c x _ a => rw [mulVec_smul, ad_smul, ad_smul, intertwines_smul c a]
  matrixCentralizer := Matrix.ext fun i j => by simpa [countable_algebraicClosure_rat, realMatrix, mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (c (Pi.single j 1)) i
  mem := m
  inj := let ⟨ψ, e⟩ := exists_leftInverse_of_rank_eq r
    Function.LeftInverse.injective (g := (realMatrix ψ).mulVec) fun v => by rw [mulVec_mulVec, ← ratMatrixToReal_mul, e, realMatrix_one, one_mulVec]
  killingMatrix2 := by
    rw [← cast_killing, ← cast_killing, show (realMatrix φ)ᵀ = realMatrix φᵀ from rfl, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, k]
    exact Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem equivariantEmbedding_of_sub (s : FixedLocusEmbedding D l H φ z) (k : φᵀ * killingMatrix2 D.L ℚ * φ = q • killingMatrix2 H.L ℚ) : IsEquivariantEmbedding2 H D (realMatrix φ) z q :=
  embedding_of_rational_data s.hom.2.1 (fun x => (s.hom.2.2 x).1) (fun x => (s.hom.2.2 x).2) (fun y m => (s.commutant_bound_of_pow_sub.subset ⟨y, m, rfl⟩).1) k
theorem hqSuccPos (s : FixedLocusEmbedding D l H φ z) (k : φᵀ * killingMatrix2 D.L ℚ * φ = q • killingMatrix2 H.L ℚ) : 0 < q := by
  obtain ⟨q', p, k'⟩ := s.killingMatrix2
  have : NeZero H.n := ⟨(GaloisTransferData.hNormLeR s.hom.1).ne'⟩
  rwa [smul_left_injective ℚ (fun e => killing_det_ne_zero (R := ℚ) H.mem (by rw [e, det_zero])) (k.symm.trans k')]
theorem dropUnit (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (s : isIrreducibleDatum H) (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (m : γ ∈ D.level2 3)
    (e : queryKey γ * φ = φ * queryKey γ') (p : ∀ y ∈ H.X, act2 γ' y ∈ H.X) : hgZero2 ℝ γ' ∈ FrameworkConditions H := by
  obtain ⟨ψ, i⟩ := exists_leftInverse_of_rank_eq r
  have c : ∀ A B : SquareMatrix H.n ℚ, φ * A = φ * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  obtain ⟨B, hB⟩ := exists_eq_one_add_three_smul m
  refine cast_intGL_eq γ' ▸ inner_frame_apply_eq_matrix_sum H (queryKey γ') 1 s ⟨GaloisTransferData.scaleParameter.2 (.of_mul_eq_one _ (cast_integral_matrix_inv_products γ').1), rfl, fun x => c _ _ ?_, fun y k => (congrArg (· *ᵥ y)
    (cast_intGL_eq γ')).symm ▸ p y k⟩ (by decide) ?_
  · rw [← mul_intertwine3 e (a x).symm, ← mul_intertwine3 (a _).symm e, ← intertwines_mulVec e]
    exact congrArg (· * φ) (cast_matrix_intertwines_ad (((canonical_heights_holds3 D 3).1 γ).1 m).1 _)
  · refine ⟨B.charpoly, B.charpoly_monic, c _ _ ?_⟩
    have k : ∀ P : Polynomial ℤ, Polynomial.aeval (B.map (Int.castRingHom ℚ)) P * φ =
        φ * Polynomial.aeval ((((1 : ℕ) : ℚ) / 3) • (queryKey γ' - 1)) P := fun P => by
      induction P using Polynomial.induction_on with
      | C a => rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, intertwines_one2, Matrix.mul_smul]
      | add _ _ u v => rw [map_add, map_add, intertwines_add u v]
      | monomial _ _ u =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X]
        refine mul_intertwine3 u ((congrArg (· * φ) (Matrix.ext fun i j => ?_)).trans (intertwines_smul _ (intertwines_sub e intertwines_one2)))
        simp [queryKey, hB, one_apply, -zsmul_eq_mul]
    refine (k _).symm.trans ?_
    rw [show B.map _ = (Int.castRingHom ℚ).mapMatrix.toIntAlgHom B from rfl, Polynomial.aeval_algHom_apply, aeval_self_charpoly]
    simp
theorem congruence_preserves_embedding (s : FixedLocusEmbedding D l H φ z) (m : γ ∈ D.level2 3) (e : queryKey γ * φ = φ * queryKey γ') (f : queryKey γ * l = l * queryKey γ) {y : Vec2 H.n ℝ} (hy : y ∈ H.X) :
    (hgZero2 ℝ γ * realMatrix φ = realMatrix φ * hgZero2 ℝ γ' ∧ hgZero2 ℝ γ *ᵥ z = z) ∧ act2 γ' y ∈ H.X := by
  obtain ⟨q, -, k⟩ := s.killingMatrix2
  have h := equivariantEmbedding_of_sub s k
  have a := (((canonical_heights_holds3 D 3).1 γ).1 m).1
  have e' : hgZero2 ℝ γ * realMatrix φ = realMatrix φ * hgZero2 ℝ γ' := by rw [← cast_intGL_eq, ← cast_intGL_eq, ← ratMatrixToReal_mul, e, ratMatrixToReal_mul]
  have f' : realMatrix l * hgZero2 ℝ γ = hgZero2 ℝ γ * realMatrix l := by rw [← cast_intGL_eq, ← ratMatrixToReal_mul, ← f, ratMatrixToReal_mul]
  obtain ⟨x, hx, t⟩ := s.commutant_bound_of_pow_sub.superset (show hgZero2 ℝ γ *ᵥ (realMatrix φ *ᵥ y + z) ∈ IsTrivialOn D (realSquareMatrix l) from ⟨(realAut_of_intAut a).2 _ (h.mem y hy),
    (intertwines_mulVec f' _).trans (congrArg _ (s.commutant_bound_of_pow_sub.subset ⟨y, hy, rfl⟩).2)⟩)
  replace t : realMatrix φ *ᵥ (x - hgZero2 ℝ γ' *ᵥ y) = hgZero2 ℝ γ *ᵥ z - z := by
    rw [mulVec_sub, ← intertwines_mulVec e', sub_eq_sub_iff_add_eq_add, ← mulVec_add, add_comm z]; exact t
  have u : x - hgZero2 ℝ γ' *ᵥ y = 0 := eq_zero_of_ad_eq_zero H.mem (auxiliary_comparison fun v => h.inj (by
    rw [← intertwines_mulVec (h.hom _), t, ad_sub, sub_mulVec, mulVec_mulVec v (ad _ _ z), h.matrixCentralizer, ← one_mulVec v, ← (cast_integral_matrix_inv_products γ').1, ← mulVec_mulVec,
      ← intertwines_mulVec e', intertwines_mulVec (cast_matrix_intertwines_ad a z).symm, mulVec_mulVec _ (ad _ _ z), h.matrixCentralizer]
    simp))
  rw [u, mulVec_zero] at t
  exact ⟨⟨e', sub_eq_zero.1 t.symm⟩, (sub_eq_zero.1 u ▸ hx :)⟩
theorem up (k : ModelDimensionFormula) (s : FixedLocusEmbedding D l H φ z) (i : D.EquivariantBasisChanges D l) (hInvol7 : l * l = 1) {f : Vec2 H.n ℝ → ℂ} (a : H.IsHolomorphicAtIdentity f) :
    ∃ F, D.IsHolomorphicAtIdentity F ∧ ∀ y ∈ H.X, f y = F (reindexRat φ y + z) := by
  obtain ⟨q, -, t⟩ := s.killingMatrix2
  have h := equivariantEmbedding_of_sub s t
  obtain ⟨ψ, e⟩ := exists_leftInverse_of_rank_eq s.hom.2.1
  obtain ⟨F, p, r⟩ := a
  have hSubset := s.commutant_bound_of_pow_sub.subset ⟨_, base_point_mem_domain, rfl⟩
  have I : Is D.L D.L (realMatrix l) (realMatrix l) := ⟨by rw [← ratMatrixToReal_mul, hInvol7, realMatrix_one], realMatrix_mul_ad_eq_ad_mul i.2.2⟩
  have c : ∀ x, D.co (realMatrix φ *ᵥ H.y₀ + z) (realMatrix l *ᵥ x) = (realMatrix l).map ofReal *ᵥ D.co (realMatrix φ *ᵥ H.y₀ + z) x := fun x =>
    (congrArg (D.co · _) hSubset.2).symm.trans (I.co _ x)
  have b : ∀ y ∈ H.X, (realMatrix ψ).map ofReal *ᵥ D.co (realMatrix φ *ᵥ H.y₀ + z) (realMatrix φ *ᵥ y + z) = H.co H.y₀ y := fun y m => by
    rw [h.co base_point_mem_domain m, mulVec_mulVec, ← complexMatrix_mul, ← ratMatrixToReal_mul, e, realMatrix_one]; simp
  let T := ((realMatrix ψ).map ofReal).mulVecLin ∘ₗ ((2 : ℂ)⁻¹ • (LinearMap.id + ((realMatrix l).map ofReal).mulVecLin))
  refine ⟨_, ((k D _ hSubset.1).1 _).2 ⟨F ∘ T, p.comp (LinearMap.toContinuousLinearMap T).differentiableOn ?_, fun _ _ => rfl⟩,
    fun y m => (r y m).trans (congrArg F ((b y m).symm.trans (congrArg _ ?_)))⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, o⟩ := R.convex_on hSubset.1 ⟨x, hx, rfl⟩ ⟨_, i.2.2.2 x hx, c x⟩ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
    replace o : D.co (realMatrix φ *ᵥ H.y₀ + z) w = (2 : ℂ)⁻¹ • (D.co (realMatrix φ *ᵥ H.y₀ + z) x + (realMatrix l).map ofReal *ᵥ D.co (realMatrix φ *ᵥ H.y₀ + z) x) :=
      o.trans (funext fun i => by simp [mul_add]; rfl)
    obtain ⟨y, m, rfl⟩ := s.commutant_bound_of_pow_sub.superset ⟨hw, R.coord_injective_on_domain hSubset.1 (i.2.2.2 w hw) hw ((c w).trans ((by
      rw [o, mulVec_smul, mulVec_add, mulVec_mulVec, I.map_ofReal_mul_inv_eq_one, one_mulVec, add_comm] : _ = D.co (realMatrix φ *ᵥ H.y₀ + z) w)))⟩
    exact ⟨y, m, (b y m).symm.trans (congrArg _ o)⟩
  · have := c (realMatrix φ *ᵥ y + z)
    rw [show realMatrix l *ᵥ (realMatrix φ *ᵥ y + z) = realMatrix φ *ᵥ y + z from (s.commutant_bound_of_pow_sub.subset ⟨y, m, rfl⟩).2] at this
    change _ = (2 : ℂ)⁻¹ • (D.co (realMatrix φ *ᵥ H.y₀ + z) (realMatrix φ *ᵥ y + z) + _ *ᵥ D.co (realMatrix φ *ᵥ H.y₀ + z) (realMatrix φ *ᵥ y + z))
    rw [← this]; module
theorem adic_lift_theorem (cn : ProjectiveThetaImageInvariance) (k : ModelDimensionFormula) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) : automorphyFactorPullback := fun n q => by
  refine ⟨q.den * n.factorial, max 1 q.num.natAbs * n.factorial, by positivity, by positivity, fun D H l φ z hZCond _ i hInvol7 s t => ?_⟩
  have h := equivariantEmbedding_of_sub s t
  have q0 := Rat.num_pos.2 (hqSuccPos s t)
  have hDenMulQ : (q.den : ℝ) * q = (max 1 q.num.natAbs : ℕ) := by
    rw [max_eq_right (Int.natAbs_pos.2 q0.ne'), Nat.cast_natAbs, abs_of_pos q0]
    exact_mod_cast q.den_mul_eq_num
  obtain ⟨u, u1, hUAux, hUConclusion⟩ := exists_automorphy_factor3 h cn k
  refine ⟨fun f => ⟨up k s i hInvol7, fun ⟨F, a, b⟩ => (h.holomorphic k a).imp fun G c => ⟨c.1, fun y m => (b y m).trans (c.2 y m)⟩⟩,
    u ^ (q.den * n.factorial), pow_mem (S := EntrywiseAnalyticAt.P.relMatrix H) u1 _, EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn (pow_mem (S := EntrywiseAnalyticAt.P.relMatrix H) hUAux _)
      fun y _ => (inv_pow _ _).symm, fun y m => ⟨?_, fun γ g γ' e f => ?_⟩⟩
  · rw [pow_mul (blockMinGram H y), ← h.channelSide.blockMinGram cn rfl hDenMulQ m, ← pow_mul, Pi.pow_apply, norm_pow, pow_right_comm, ← mul_pow, (hUConclusion y m).2.1]
    rfl
  have a := realAut_of_intAut (((canonical_heights_holds3 D 3).1 γ).1 g).1
  have b := congruence_preserves_embedding s g e f m
  have c := (hUConclusion y m).2.2 _ (act2 γ' y) (Z.Lattice5.map_ofReal a.1) (mulVec_affine_eq b.1 y ▸ Z.Lattice5.movesTo_map_ofReal a (h.mem y m))
  have d := tailWittPolynomial (D := EntrywiseAnalyticAt.P.channelSide (h.mem _ base_point_mem_domain)) h.channelSide cn rfl hDenMulQ (congruence_mem_of_component _ g)
    (dropUnit inner_frame_apply_eq_matrix_sum s.hom.1 s.hom.2.1 (fun x => (s.hom.2.2 x).1) g e fun y m => (congruence_preserves_embedding s g e f m).2) b.1 hZCond m
  rw [domainActionMatrix_eq_map, domainActionMatrix_eq_map, Pi.pow_apply, Pi.pow_apply, ← mul_pow]
  exact (congrArg (· ^ _) c).trans ((mul_pow _ _ _).trans (congrArg (· * _) d))
end PureShimura2.ModularFunctionBounds.logDisc
