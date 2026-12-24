/- Reading edition
Constructs a nonvanishing polynomially bounded factor transporting modular-type functions
from a subdomain to the ambient domain, intertwining congruence actions and slice
parametrizations with controlled growth.
-/

import P.PureShimura.R.RationalSubdomainCuspCovers
import P.PureShimura.P.PullbackFormTransfer
import P.PureShimura.L.LevelCongruenceCompatibility
import P.PureShimura.G.GradedAutomorphicFunctionAlgebra
import P.PureShimura.A.AlgebraicCoefficientsViaSpecialPoints
import P.PureShimura.A.AutomorphicFormsAndChartDerivations

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.logDisc
open Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A
open W (FrameworkConditions isIrreducibleDatum AdmissibleExtension reindexRat CoordinateRankEmbedding Int)
open EntrywiseAnalyticAt (ProjectiveThetaImageInvariance domainActionMatrix ActiveKeysBounded)
open EntrywiseAnalyticAt.P (base_point_mem_domain)
open N (isAutomorphismMatrix movesTo)
open Z.Lattice5 (realAut_of_intAut map_ofReal movesTo_map_ofReal)

theorem exists_const_bound_of_integral {A κ : Type} [Fintype κ] {Y : Set A} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} (h : Int Y Set.univ k a b) :
    ∃ C : ℝ, ∀ y ∈ Y, ‖a y‖ ≤ C * ‖b y‖ ^ k := by
  obtain ⟨P, m, p, e⟩ := h
  let c := 1 + ∑ i ∈ Finset.range P.natDegree, ∑ μ ∈ (P.coeff i).support, ‖(P.coeff i).coeff μ‖
  have c1 : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  refine ⟨_ * c, fun y hy => (W.estimates6.exists_root_of_pow_eq (Finset.range P.natDegree) id (fun i => MvPolynomial.eval (b y) (P.coeff i)) P.natDegree
    (c * ‖b y‖ ^ k) (a y) (by positivity) (fun _ => Finset.mem_range.1) (fun i hi => ?_) ?_).trans_eq (mul_assoc _ _ _).symm⟩
  · rw [MvPolynomial.eval_eq, mul_pow, ← pow_mul']
    refine (norm_sum_le_of_le _ (n := fun μ => ‖(P.coeff i).coeff μ‖ * ‖b y‖ ^ ((P.natDegree - i) * k)) fun μ t => ?_).trans ?_
    · rw [norm_mul, norm_prod, ← (p i).1 (MvPolynomial.mem_support_iff.1 t), Finsupp.weight_apply, Finsupp.sum,
        ← Finset.prod_pow_eq_pow_sum]
      gcongr with j
      simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (b y) j) _
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (((Finset.single_le_sum (f := fun i => ∑ μ ∈ (P.coeff i).support, ‖(P.coeff i).coeff μ‖)
        (fun _ _ => by positivity) hi).trans (le_add_of_nonneg_left zero_le_one)).trans
          (le_self_pow₀ c1 (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)))) (by positivity)
  · rw [← e y hy, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, add_comm]; rfl
variable {H D : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {N X : ℕ}
theorem nilpotentSum_smul (a : D.NilpotentConeData) (t : ℂ) (z : Fin a.m → ℂ) : a.coordVal (t • z) = t • a.coordVal z := by
  simp only [Datum2.NilpotentConeData.coordVal, Finset.smul_sum, Pi.smul_apply, smul_assoc]
theorem e2_line_derivative (a : D.NilpotentConeData) (z : Fin a.m → ℂ) : placeDividesInt (fun t => D.e2 (a.coordVal ((t : ℂ) • z))) (ad D.L ℂ (a.coordVal z)) :=
  ⟨by simp [nilpotentSum_smul, EntrywiseAnalyticAt.Y.e2_zero3, -zero_smul, zero_smul ℂ (a.coordVal z)], fun s t => by simp only [ofReal_add, add_smul, exp_nilpotent_add], fun l => by
    convert (((hasDerivAt_id (0 : ℝ)).smul_const (l (ad D.L ℂ (a.coordVal z)))).const_add (l 1)).add ((hasDerivAt_pow 2 (0 : ℝ)).smul_const
      (l ((2 : ℂ)⁻¹ • ad D.L ℂ (a.coordVal z) ^ 2))) using 1
    · funext t
      dsimp only
      rw [nilpotentSum_smul, Datum2.e2, ad_smul, coe_smul, smul_pow, smul_comm, map_add, map_add, map_smul, map_smul]; rfl
    · simp⟩
abbrev pushforwardImage (φ : Matrix (Fin D.n) (Fin H.n) ℚ) : RationalSubspace D.n := (⊤ : RationalSubspace H.n).map φ.mulVecLin
variable (s' : isIrreducibleDatum H) (s : isIrreducibleDatum D) (b : AdmissibleExtension H D φ N X)
include s' s b
theorem lie_domain_eq_of_admissible : D.TorsionMatrixCompatibility (pushforwardImage φ) (realMatrix φ *ᵥ H.y₀) ∧ D.subspaceSlice (pushforwardImage φ) (realMatrix φ *ᵥ H.y₀) = (realMatrix φ).mulVec '' H.X := by
  obtain ⟨h, e, -⟩ := basis_change_eval_wronskian s' s b
  refine ⟨compatible_of_admissible ⟨b.2.2.2.1 _ base_point_mem_domain, by rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩; exact ⟨_, trivial, (intertwines_mulVec (b.2.2.1 u).symm v).symm⟩,
    map_real_span_mem φ ▸ ⟨_, mem_realSpan_top, rfl⟩⟩, Set.ext fun x => ⟨fun ⟨m, k⟩ => ?_, ?_⟩⟩
  · obtain ⟨v, -, k⟩ := (map_real_span_mem φ).le k
    obtain rfl : realMatrix φ *ᵥ (v + H.y₀) = x := (mulVec_add _ _ _).trans (add_eq_of_eq_sub k)
    exact ⟨_, h.eq_of_comp_equiv_symm_eq (by positivity) (by rwa [add_zero]), rfl⟩
  · rintro ⟨y, m, rfl⟩
    exact ⟨b.2.2.2.1 y m, map_real_span_mem φ ▸ ⟨y - H.y₀, mem_realSpan_top, map_sub _ _ _⟩⟩
theorem trace_transfer {Z : Vec2 H.n ℂ} {x y : Vec2 H.n ℝ} (m : y ∈ H.X) : D.IsAdjointDomainShift ((realMatrix φ).map ofReal *ᵥ Z) (realMatrix φ *ᵥ x) (realMatrix φ *ᵥ y) ↔ H.IsAdjointDomainShift Z x y := by
  have h := (basis_change_eval_wronskian s' s b).1
  simpa only [add_zero, movesTo, Datum2.IsAdjointDomainShift] using h.translateWitt (x := x) (h.e2 Z) (by rw [complexify_eq_linear, map_zero, mulVec_zero]) m
theorem pull (sl : EntrywiseAnalyticAt.localSliceParametrization) (a : D.NilpotentConeData) (n : ∀ j, matrixCentralizer (a.N j) ∈ pushforwardImage φ) : ∃ (a' : H.NilpotentConeData) (ζ : (Fin a.m → ℂ) → Fin a'.m → ℂ),
    ∀ z, (realMatrix φ).map ofReal *ᵥ a'.coordVal (ζ z) = a.coordVal z ∧ ((∀ j, 0 ≤ (z j).im) → ∀ j, 0 ≤ (ζ z j).im) := by
  choose v _ hWitness using n
  obtain ⟨d, d0, hd⟩ := combine_coordinate_and_torsion_bounds (of v)
  choose n hn using fun i j => Subring.mem_bot.1 (hd i j)
  obtain ⟨ψ, l⟩ := exists_leftInverse_of_rank_eq b.2.1
  have e : ∀ j, φ *ᵥ matrixCentralizer (n j) = matrixCentralizer ((d : ℤ) • a.N j) := fun j => by
    rw [show matrixCentralizer (n j) = (d : ℚ) • v j from funext (hn j), mulVec_smul, show φ *ᵥ v j = _ from hWitness j]
    exact funext fun i => by simp [matrixCentralizer]
  let f := fun k => (Int.castRingHom ℚ).mapMatrix (m := Fin k)
  have w : ∀ j, f _ ((d : ℤ) • ad D.L ℤ (a.N j)) * φ = φ * f _ (ad H.L ℤ (n j)) := fun j => by
    rw [← ad_smul, ← EntrywiseAnalyticAt.Y.ad_intCast3, ← EntrywiseAnalyticAt.Y.ad_intCast3]
    exact (congrArg (ad D.L ℚ · * φ) (e j)).symm.trans (b.2.2.1 _).symm
  have cm : ∀ k (A : SquareMatrix k ℤ) x, matrixCentralizer (A *ᵥ x) = f k A *ᵥ matrixCentralizer x := fun k A x => funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) A x i
  have hMulVecEq : ∀ z : Fin a.m → ℂ, (realMatrix φ).map ofReal *ᵥ (∑ j, z j • fun i => (n j i : ℂ)) = a.coordVal ((d : ℂ) • z) := fun z => by
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_smul, show (fun i => (n j i : ℂ)) = permutationTags (countable_algebraicClosure_rat (matrixCentralizer (n j))) from funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer], ← complexify_mulVec2, realMatrix_mulVec_cast, e]
    exact funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer, mul_left_comm, mul_assoc]
  refine ⟨⟨a.m, n, ∅, ⟨isCompact_empty, Set.empty_subset _⟩, Fintype.linearIndependent_iff.2 fun g t j => ?_, fun i j k => ⟨?_, ?_⟩,
    fun z p x m => ?_, ⟨0, fun _ _ _ => False.elim⟩⟩, fun z => (d : ℂ)⁻¹ • z, fun z => ⟨(hMulVecEq _).trans (by
      rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 d0.ne')]), fun p j => by simpa using mul_nonneg (by positivity) (p j)⟩⟩
  · have := hMulVecEq fun j => g j
    rw [show ∑ j, _ = (0 : Vec2 H.n ℂ) from funext fun i => by simpa using congrArg (Int.cast : ℤ → ℂ) (congrFun t i), mulVec_zero,
      nilpotentSum_smul, eq_comm, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 d0.ne')] at this
    exact Fintype.linearIndependent_iff.1 a.ind g (funext fun i => Int.cast_injective (α := ℂ) (by
      simpa [Datum2.NilpotentConeData.coordVal] using congrFun this i)) j
  · have := intertwines_mulVec (w i) (matrixCentralizer (n j))
    rw [e, ← cm, ← cm, smul_mulVec, mulVec_smul, (a.stabilizer_proj_eq_of_cond_indep i j k).1] at this
    replace this := congrArg (ψ *ᵥ ·) this
    simp only [mulVec_mulVec, l, one_mulVec, smul_zero, show matrixCentralizer (0 : Vec2 D.n ℤ) = 0 from funext fun _ => Int.cast_zero,
      mulVec_zero] at this
    exact funext fun i => Int.cast_eq_zero.1 (congrFun this.symm i)
  · have := congrArg (ψ * ·) (mul_intertwine3 (mul_intertwine3 (w i) (w j)) (w k))
    simp only [← map_mul, smul_mul_smul_comm, (a.stabilizer_proj_eq_of_cond_indep i j k).2, smul_zero, map_zero, ← Matrix.mul_assoc, l, Matrix.mul_zero,
      Matrix.zero_mul, one_mul] at this
    exact Matrix.ext fun i j => Int.cast_eq_zero.1 (congrFun₂ this.symm i j)
  · obtain ⟨y, t⟩ := a.pos ((d : ℂ) • z) (fun j => by simpa using mul_nonneg d.cast_nonneg (p j)) _ (b.2.2.2.1 x m)
    obtain ⟨-, -, -, -, k, -⟩ := sl D a _ _ (lie_domain_eq_of_admissible s' s b).1 fun j => ⟨v j, trivial, hWitness j⟩
    obtain ⟨y, m', rfl⟩ := (lie_domain_eq_of_admissible s' s b).2.le (k _ _ y ((lie_domain_eq_of_admissible s' s b).2.ge ⟨x, m, rfl⟩) t)
    exact ⟨y, (trace_transfer s' s b m').1 (by rw [hMulVecEq]; exact t)⟩
theorem exists_intertwining_automorphy_factor (cn : ProjectiveThetaImageInvariance) (k : ModelDimensionFormula) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) : ∃ u ∈ H.polynomialGrowthFunctions, (fun y => (u y)⁻¹) ∈ H.polynomialGrowthFunctions ∧ ∀ x ∈ H.X, u x ≠ 0 ∧
    (∀ γ ∈ D.level2 3, ∀ γ', IsAut2 H.L H.y₀ γ' → queryKey γ * φ = φ * queryKey γ' → act2 γ (realMatrix φ *ᵥ x) = realMatrix φ *ᵥ act2 γ' x ∧
      u (act2 γ' x) * D.idx5 (domainActionMatrix D γ) (realMatrix φ *ᵥ x) = H.idx5 (domainActionMatrix H γ') x ^ (D.n / H.n) * u x) ∧ ∀ (a : D.NilpotentConeData) (a' : H.NilpotentConeData) z z' y,
      (realMatrix φ).map ofReal *ᵥ a'.coordVal z' = a.coordVal z → (∀ j, 0 ≤ (z' j).im) → H.IsAdjointDomainShift (a'.coordVal z') x y →
        u y * D.idx5 (D.e2 (a.coordVal z)) (realMatrix φ *ᵥ x) = H.idx5 (H.e2 (a'.coordVal z')) x ^ (D.n / H.n) * u x := by
  obtain ⟨h, -, un⟩ := basis_change_eval_wronskian s' s b
  obtain ⟨u, u1, hLeMul3, hMemCover2⟩ := exists_automorphy_factor3 h cn k
  have hOneMul : ((1 : ℕ) : ℝ) * (D.n / H.n : ℕ) = (D.n / H.n : ℕ) := by simp
  refine ⟨u, u1, hLeMul3, fun x m => ⟨(hMemCover2 x m).1, fun γ g γ' g' e => ?_, fun a a' z z' y e p t => ?_⟩⟩
  · have a := ((canonical_heights_holds3 D 3).1 γ).1 g
    have i : hgZero2 ℝ γ * realMatrix φ = realMatrix φ * hgZero2 ℝ γ' := by rw [← cast_intGL_eq, ← cast_intGL_eq, ← ratMatrixToReal_mul, e, ratMatrixToReal_mul]
    obtain ⟨G, l⟩ := h.channelSide.lift cn rfl hOneMul (dropUnit inner_frame_apply_eq_matrix_sum s' b.2.1 b.2.2.1 g e fun _ => EntrywiseAnalyticAt.Y.arithmeticAction_mem2 g')
    obtain ⟨G', l'⟩ := (self_embedding_of_automorphism (isAut_of_mem_component one_mem_component)).lift (a := 1) (b := 1) cn (by simp) (by simp)
      (dropUnit (φ := 1) inner_frame_apply_eq_matrix_sum s (by simp) (by simp) g (by simp) fun _ => EntrywiseAnalyticAt.Y.arithmeticAction_mem2 a.1)
    obtain rfl : G' = hgZero2 ℝ γ := by simpa using l'.intertwines.1
    obtain rfl : G = hgZero2 ℝ γ := sub_eq_zero.1 (un _ (fun T t => intertwines_sub (l.cm T t) (l'.cm T t)) (by
      rw [Matrix.sub_mul, i]; exact sub_eq_zero.2 l.intertwines.1))
    have c := (hMemCover2 x m).2.2 _ (act2 γ' x) (map_ofReal l'.hZero5.1.1) (mulVec_affine_eq ⟨i, mulVec_zero _⟩ x ▸ movesTo_map_ofReal l'.hZero5.1 (h.mem x m))
    rw [domainActionMatrix_eq_map, domainActionMatrix_eq_map, ← add_zero (realMatrix φ *ᵥ x), c, add_zero]
    exact ⟨intertwines_mulVec i x, congrArg (· * _) ((pow_one _).symm.trans (add_zero (realMatrix φ *ᵥ x) ▸ l.j x m :))⟩
  · have r : ∀ (t : ℂ) y, H.IsAdjointDomainShift (a'.coordVal (t • z')) x y → movesTo D (D.e2 (a.coordVal (t • z))) (realMatrix φ *ᵥ x + 0) (realMatrix φ *ᵥ y + 0) := fun t y k => by
      rw [add_zero, add_zero, nilpotentSum_smul, ← e, ← mulVec_smul, ← nilpotentSum_smul]; exact (trace_transfer s' s b k.1).2 k
    have := h.channelSide.automorphy_factor_pow_eq cn rfl hOneMul (G := fun t => D.e2 (a.coordVal ((t : ℂ) • z))) (e ▸ e2_line_derivative a z :) (e2_line_derivative a' z') m fun t t0 =>
      ⟨EntrywiseAnalyticAt.Y.isAutomorphism_e2_shift (D := D) domain_automorphism_properties3 a _, EntrywiseAnalyticAt.Y.isAutomorphism_e2_shift domain_automorphism_properties3 a' _, (a'.pos ((t : ℂ) • z') (fun j => by
        simpa using mul_nonneg t0.1 (p j)) x m).imp fun y k => ⟨k, (EntrywiseAnalyticAt.P.rebased_domain_eq _).ge (r _ y k).1, (r _ y k).2⟩⟩
    have c := (hMemCover2 x m).2.2 _ y (EntrywiseAnalyticAt.Y.isAutomorphism_e2_shift domain_automorphism_properties3 a _) (r 1 y ((one_smul ℂ z').symm ▸ t))
    rw [ofReal_one, pow_one] at this
    simpa only [one_smul, add_zero] using c.trans (congrArg (· * _) this)
omit s' s b in
theorem exists_automorphy_factor2 (cn : ProjectiveThetaImageInvariance) (k : ModelDimensionFormula) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (red : AdaptedPolynomialBasis) (periodLinearMap : F.FiniteTranslatesMeetingReducedSet) (homogeneous4 : EntrywiseAnalyticAt.automorphicFormsClosure) (bp : EntrywiseAnalyticAt.finiteCover) (sl : EntrywiseAnalyticAt.localSliceParametrization) (guardedPhi : EntrywiseAnalyticAt.SideFactorFamily)
    (fg : ProjectiveEmbeddingFromForms) (congruence_level_transfer : LevelCongruenceCompatibility) (D H : Datum2) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (N X : ℕ) (s : isIrreducibleDatum D) (s' : isIrreducibleDatum H) (b : AdmissibleExtension H D φ N X) :
    ∃ j : Vec2 H.n ℝ → ℂ, (∀ y ∈ H.X, j y ≠ 0) ∧ H.IsHolomorphicAtIdentity j ∧ (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.level2 M', ∃ γ ∈ D.level2 M, queryKey γ * φ = φ * queryKey γ') →
      D.IsAutomorphicForm M w f → H.IsAutomorphicForm M' (D.n / H.n * w) fun y => j y ^ w * f (reindexRat φ y)) ∧ ∀ M w r (z : Vec2 D.n ℝ → Fin r → ℂ) Δ M' k f,
        CoordinateRankEmbedding D M w z Δ → 0 < M' → H.IsAutomorphicForm M' (D.n / H.n * w * k) f → Int H.X Set.univ k f fun y => j y ^ w • z (reindexRat φ y) := by
  obtain ⟨h, e0, -⟩ := basis_change_eval_wronskian s' s b
  obtain ⟨u, u1, ⟨-, boundConst, boundExp, hLeMul3⟩, hMemCover2⟩ := exists_intertwining_automorphy_factor s' s b cn k inner_frame_apply_eq_matrix_sum
  generalize D.n / H.n = e at *
  have lm : ∀ {M M' γ}, M ∣ M' → γ ∈ D.level2 M' → γ ∈ D.level2 M := fun d => by
    apply Subgroup.closure_mono fun γ h => ?_
    exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  have law : ∀ M w f, 3 ∣ M → D.IsAutomorphicForm M w f → ∀ γ ∈ D.level2 M, ∀ M', ∀ γ' ∈ H.level2 M', queryKey γ * φ = φ * queryKey γ' → ∀ y ∈ H.X,
      u (act2 γ' y) ^ w * f (realMatrix φ *ᵥ act2 γ' y) = H.idx5 (domainActionMatrix H γ') y ^ (e * w) * (u y ^ w * f (realMatrix φ *ᵥ y)) := fun M w f d a γ g M' γ' g' t y m => by
    obtain ⟨p, r⟩ := (hMemCover2 y m).2.1 γ (lm d g) γ' (((canonical_heights_holds3 H M').1 _).1 g').1 t
    rw [← p, a.2 γ g (realMatrix φ *ᵥ y) (b.2.2.2.1 y m), pow_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← r]; rfl
  have coordForm : ∀ M M' w f, 3 ∣ M → (∀ γ' ∈ H.level2 M', ∃ γ ∈ D.level2 M, queryKey γ * φ = φ * queryKey γ') → D.IsAutomorphicForm M w f →
      H.IsAutomorphicForm M' (e * w) fun y => u y ^ w * f (reindexRat φ y) := fun M M' w f d l a => ⟨EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn ((EntrywiseAnalyticAt.P.relMatrix H).mul_mem (pow_mem u1 w)
        (h.polynomialGrowthFunctions k a.1)) fun y _ => by simp [reindexRat, realMatrix], fun γ' g' y m => let ⟨γ, g, t⟩ := l γ' g'; law M w f d a γ g M' γ' g' t y m⟩
  refine ⟨u, fun y m => (hMemCover2 y m).1, u1.1, coordForm, fun M w r z Δ M' k f E M0 F => ?_⟩
  obtain ⟨-, hMPos, hAuxPos, hExtraPos, -⟩ := E.pos
  obtain ⟨c, congruence_level_transfer⟩ := congruence_level_transfer D.n
  obtain ⟨q, q0, -, congruence_level_transfer⟩ := congruence_level_transfer D H φ (N + X + (killingMatrix2 H.L ℤ).det.natAbs) le_rfl s s' ⟨GaloisTransferData.denomBound_mono b.1 (by omega), b.2.1, b.2.2.1,
    b.2.2.2.1, b.2.2.2.2.1.trans (by omega), b.2.2.2.2.2⟩ (by rw [Int.abs_eq_natAbs]; omega)
  refine (fg H _ _ (e * w) _ _ s' (SpecialPointAlgebraicity.grading_rep (mul_pos hMPos q0) (hAuxPos.mul_right q)) (mul_pos e0 hExtraPos) (fun i => GradedRelations.mem_coefficientSpace_iff2.2 (coordForm M _ w _ hAuxPos
    (fun γ' g => (congruence_level_transfer M γ' g).imp fun _ p => ⟨lm (dvd_mul_left _ _) p.1, p.2⟩) (E.coordForm i))) fun k f F => ?_).2 _ _ k f
      (SpecialPointAlgebraicity.grading_rep (mul_pos three_pos M0) (dvd_mul_right _ _)) (GradedRelations.mem_coefficientSpace_iff2.2 (ModelValuationsAndHeights.K.homogeneous_of_dvd_level F (dvd_mul_left _ _)))
  obtain ⟨K, K0, hK⟩ := exists_congruence_level_lift s' b.2.1 b.2.2.1
  obtain ⟨n, ws⟩ := lie_domain_eq_of_admissible s' s b
  obtain ⟨𝒞, f1, f2, hCover⟩ := EntrywiseAnalyticAt.Y.exists_finite_cusp_cover red periodLinearMap cn homogeneous4 bp D (M * K) _ _ (mul_pos hMPos K0) n
  rw [ws] at f2 hCover
  have key : ∀ a ∈ 𝒞, ∃ C : ℝ, ∀ y ∈ H.X, realMatrix φ *ᵥ y ∈ a.set → ‖f y‖ ≤ C * ‖u y ^ w • z (realMatrix φ *ᵥ y)‖ ^ k := fun a ha => by
    obtain ⟨a1, a2, k₀, G, hWPos, hGBound, ε, ε0, G2⟩ := hCover a ha
    obtain ⟨a', ζ, p⟩ := pull s' s b sl a a2
    have c1 : IsCompact ((realMatrix φ).mulVec ⁻¹' a.K) := (LinearMap.isClosedEmbedding_of_injective (f := (realMatrix φ).mulVecLin)
      (LinearMap.ker_eq_bot.2 h.inj)).isCompact_preimage a.hCompact2.1
    have c2 : (realMatrix φ).mulVec ⁻¹' a.K ⊆ H.X := fun x m => let ⟨y, t, r⟩ := a1 m; h.inj r ▸ t
    obtain ⟨η, hEtaPos, O, -, hModRel, -, hOProp⟩ := guardedPhi H 3 a' _ three_pos c1 c2
    obtain ⟨Θ, t1, t2, -⟩ := hOProp _ f F
    obtain ⟨T, hT⟩ := ((isCompact_closedBall 0 1).prod (c1.image_of_continuousOn (((bounded_frobenius_prime_holds H).1 _ base_point_mem_domain).1.mono
      c2))).exists_bound_of_continuousOn (t1.continuousOn.mono (Set.prod_mono (Metric.closedBall_subset_ball
        (Real.one_lt_exp_iff.2 (by positivity))) hModRel))
    obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := exists_const_bound_of_integral (E.int _ k₀ _ (mul_pos hMPos K0) (ModelValuationsAndHeights.K.homogeneous_pow3 hGBound w))
    refine ⟨|T| * ((|boundConst| * (1 + |R|) ^ boundExp) ^ w * (1 + |C| / ε ^ w)) ^ k, fun y m ⟨t, t0, x, x1, tr⟩ => ?_⟩
    obtain ⟨x, hXMem, rfl⟩ := a1 x1
    have i0 : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
    obtain ⟨p1, p2⟩ := p fun j => I * t j
    have hTrans := (trace_transfer s' s b m).1 (p1 ▸ tr :)
    have hGBoundApp := G2 _ x1 _ _ i0 tr
    have hNormEq := congrArg norm ((div_eq_iff (hMemCover2 x hXMem).1).2 ((hMemCover2 x hXMem).2.2 a a' _ _ y p1 (p2 i0) hTrans))
    have hInvNormLe : ‖(u x)⁻¹‖ ≤ |boundConst| * (1 + |R|) ^ boundExp := (hLeMul3 x hXMem).trans (by
      gcongr
      exacts [le_abs_self _, (hR x x1).trans (le_abs_self R)])
    have hCApp := hC _ tr.1
    rw [← t2 x hXMem (hModRel ⟨x, x1, rfl⟩) _ y (fun j => (neg_lt_zero.2 hEtaPos).trans_le (p2 i0 j)) hTrans, norm_mul, pow_mul, pow_mul, norm_pow,
      norm_pow, ← hNormEq, div_eq_mul_inv, norm_mul, norm_mul, mul_assoc |T|, ← mul_pow, norm_smul, norm_pow]
    have hNormNonneg := norm_nonneg (D.idx5 (D.e2 (a.coordVal fun j => I * t j)) (realMatrix φ *ᵥ x))
    generalize ‖D.idx5 _ _‖ = J at hGBoundApp hNormNonneg ⊢
    have hJPowLe : J ^ w ≤ (1 + |C| / ε ^ w) * ‖z (realMatrix φ *ᵥ y)‖ := le_of_pow_le_pow_left₀ hWPos.ne' (by positivity) (by
      rw [mul_pow, pow_right_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀
        (le_add_of_nonneg_right (by positivity)) hWPos.ne')) (by positivity))
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) hGBoundApp w).trans ((norm_pow _ _).ge.trans (hCApp.trans (by gcongr; exact le_abs_self C))))
    refine mul_le_mul ((hT _ ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), x, x1, rfl⟩).trans
      (le_abs_self T)) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg T)
    · dsimp only
      rw [Siegel2.ex, norm_exp, Real.exp_le_one_iff, show (2 * (3 : ℕ) : ℂ) = (6 : ℝ) by norm_num]
      simpa using mul_nonneg Real.two_pi_pos.le (div_nonneg (p2 i0 j) (by norm_num : (0 : ℝ) ≤ 6))
    · rw [mul_pow, mul_pow]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hJPowLe (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) hInvNormLe w) (by positivity)
        (by positivity)).trans_eq (by ring)
  choose! C hC using key
  obtain ⟨B, hB⟩ := (f1.image C).bddAbove
  refine ⟨B, fun y m => ?_⟩
  obtain ⟨γ, g, st, a, ha, t⟩ := f2 _ ⟨y, m, rfl⟩
  obtain ⟨γ', g', l⟩ := hK γ (lm (dvd_mul_left _ _) g) st
  have i := (((canonical_heights_holds3 H 3).1 _).1 g').1
  have := (hC a ha _ (EntrywiseAnalyticAt.Y.arithmeticAction_mem2 i m) (((hMemCover2 y m).2.1 γ (lm (hAuxPos.mul_right K) g) γ' i l).1 ▸ t)).trans
    (mul_le_mul_of_nonneg_right (hB ⟨a, ha, rfl⟩) (by positivity))
  rw [F.2 γ' g' y m, show u _ ^ w • z _ = H.idx5 (domainActionMatrix H γ') y ^ (e * w) • u y ^ w • z (realMatrix φ *ᵥ y) from funext fun j =>
    law M w _ hAuxPos (E.coordForm j) γ (lm (dvd_mul_right _ _) g) 3 γ' g' l y m, norm_smul, mul_pow, mul_left_comm, norm_mul, pow_mul,
    norm_pow] at this
  exact le_of_mul_le_mul_left this (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one cn i m).1)) k)
omit s' s b
variable (cn : ProjectiveThetaImageInvariance) (k : ModelDimensionFormula) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (red : AdaptedPolynomialBasis) (periodLinearMap : F.FiniteTranslatesMeetingReducedSet) (homogeneous4 : EntrywiseAnalyticAt.automorphicFormsClosure) (bp : EntrywiseAnalyticAt.finiteCover) (sl : EntrywiseAnalyticAt.localSliceParametrization) (guardedPhi : EntrywiseAnalyticAt.SideFactorFamily)
  (fg : ProjectiveEmbeddingFromForms) (congruence_level_transfer : LevelCongruenceCompatibility)
include cn k inner_frame_apply_eq_matrix_sum red periodLinearMap homogeneous4 bp sl guardedPhi fg congruence_level_transfer
theorem automorphy_transfer_holds : PullbackFormTransfer := fun D H φ N X s s' b => (exists_automorphy_factor2 cn k inner_frame_apply_eq_matrix_sum red periodLinearMap homogeneous4 bp sl guardedPhi fg congruence_level_transfer D H φ N X s s' b).imp fun _ => And.right
theorem exists_uniform_bound6 : ExistsBoundedModularForm := fun n => (congruence_level_transfer n).imp fun _ l D H φ N a s s' b d => by
  obtain ⟨q, q0, hQAux, t⟩ := l D H φ N a s s' b d
  obtain ⟨j, hFirstCond, hSum, hCubic, hEstimate⟩ := exists_automorphy_factor2 cn k inner_frame_apply_eq_matrix_sum red periodLinearMap homogeneous4 bp sl guardedPhi fg congruence_level_transfer D H φ N N s s' b
  exact ⟨q, j, q0, hQAux, hSum, hFirstCond, fun M w f F => hCubic _ _ w f (dvd_mul_right 3 M) (t M) (ModelValuationsAndHeights.K.homogeneous_of_dvd_level F (dvd_mul_left _ _)), hEstimate⟩
end PureShimura2.ModularFunctionBounds.logDisc
