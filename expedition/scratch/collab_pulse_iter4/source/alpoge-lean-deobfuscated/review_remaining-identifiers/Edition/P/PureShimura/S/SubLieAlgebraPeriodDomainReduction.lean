/- Reading edition
Reduces a period domain datum attached to a rational sub Lie algebra to a smaller lattice
Lie algebra, embedding its domain as a slice and scaling the Killing form by a positive
rational.
-/

import P.PureShimura.I.IntegralCastsAndPeriodPullback
import P.PureShimura.T.TruncatedExponentialOfNilpotentAd
import P.PureShimura.S.SlTwoWeightIntegrality
import P.PureShimura.C.CayleyParametrizationOfDomain

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.LT.A
open Matrix PureShimura2.L PureShimura2.Lie Complex
open NormedSpace (exp)
variable {n m r : ℕ} {L : LieLattice2 n} {L' : LieLattice2 m} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : Vec2 n ℝ}
  {J' : Vec2 m ℝ} {U : RationalSubspace n}

theorem ofReal_mem_rationalSpan_iff {y : Vec2 n ℝ} : permutationTags y ∈ degreeBlock U ↔ y ∈ project2 U :=
  ⟨fun a => mem_real_span_iff_rho_add_central.2 fun φ => mem_rationalSpan_iff_forall_functional.1 a (φ ∘ₗ reLm.restrictScalars ℚ),
    fun a => mem_rationalSpan_iff_forall_functional.2 fun φ => mem_real_span_iff_rho_add_central.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩
theorem galois_mem_rationalSpan (σ : IsIntegralAutomorph) : ∀ v ∈ degreeBlock U, S σ v ∈ degreeBlock U := fun _ u => Submodule.mem_comap.1 ((Submodule.span_le (p := (degreeBlock U).comap (S σ))).2
  (by rintro _ ⟨x, a, rfl⟩; exact Submodule.mem_comap.2 (Submodule.subset_span ⟨x, a, (galois_fixes_rat_cast σ x).symm⟩)) u)
open scoped Matrix.Norms.Operator in
theorem mul_exp_of_intertwine {φ : Matrix (Fin n) (Fin m) ℝ} {M : SquareMatrix m ℝ} {N : SquareMatrix n ℝ} (h : φ * M = N * φ) : φ * exp M = exp N * φ := by
  have p : ∀ s : ℕ, φ * M ^ s = N ^ s * φ := fun s => by
    induction s with
    | zero => simp
    | succ s a => rw [pow_succ, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h, pow_succ, Matrix.mul_assoc]
  have a := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map (Matrix.addMonoidHomMulLeft φ)
    (continuous_const.matrix_mul continuous_id)
  refine a.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) N).map (Matrix.addMonoidHomMulRight φ)
    (continuous_id.matrix_mul continuous_const) using 1
  exacts [funext fun s => by simp [p], rfl]

theorem complex_dimension_sl_two {Φ : Matrix (Fin n) (Fin m) ℝ} (h : J ∈ periodPoints2 L) (h' : J' ∈ periodPoints2 L') (inj : Function.Injective Φ.mulVec)
    (hr : ∀ x, Φ * ad L' ℝ x = ad L ℝ (Φ *ᵥ x) * Φ) (z : ad L ℝ (J - Φ *ᵥ J') * Φ = 0) {q : ℝ} (q0 : 0 < q)
    (k : Φᵀ * killingMatrix2 L ℝ * Φ = q • killingMatrix2 L' ℝ) {V : Submodule ℝ (Vec2 n ℝ)} (hMemV5 : ∀ x, x ∈ V ↔ ∃ y, Φ *ᵥ y = x) :
    (fun y => J + Φ *ᵥ (y - J')) '' hermitianDomain2 L' J' = {x ∈ hermitianDomain2 L J | x - J ∈ V} := by
  have hb : ∀ x y, Φ *ᵥ ad L' ℝ x *ᵥ y = ad L ℝ (Φ *ᵥ x) *ᵥ Φ *ᵥ y := fun x y => by rw [mulVec_mulVec, hr, mulVec_mulVec]
  have z' : ∀ x, ad L ℝ (Φ *ᵥ x) *ᵥ (J - Φ *ᵥ J') = 0 := fun x => by rw [ad_mul_vec_antisymm, mulVec_mulVec, z, zero_mulVec, neg_zero]
  have e : Φ * ad L' ℝ J' = ad L ℝ J * Φ := by rwa [ad_sub, Matrix.sub_mul, sub_eq_zero, ← hr, eq_comm] at z
  have hPhiIntertwines : Φ * twistMatrix L' J' = twistMatrix L J * Φ := by
    rw [twistMatrix, twistMatrix, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, e, Matrix.mul_assoc,
      e, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  refine Set.Subset.antisymm ?_ fun x ⟨a, b⟩ => ?_
  · rintro _ ⟨y, a, rfl⟩
    obtain ⟨b, c, rfl⟩ := (hermitianDomain_complexModel_eq_image h').1.le a
    obtain ⟨Y, -, d, -⟩ := cayley_eq_exp_ad h' c
    refine ⟨?_, (hMemV5 _).2 ⟨_, (add_sub_cancel_left _ _).symm⟩⟩
    have := exp_mulVec_of_eigenvector ((z' Y).trans (zero_smul ℝ _).symm)
    rw [Real.exp_zero, one_smul, mulVec_sub, mulVec_mulVec, ← mul_exp_of_intertwine (hr Y), ← mulVec_mulVec, ← d] at this
    convert exp_ad_mem_hermitianDomain (Φ *ᵥ Y) (mem_connectedComponentIn h : J ∈ hermitianDomain2 L J) using 1
    beta_reduce
    rw [mulVec_sub, eq_add_of_sub_eq this]; abel
  · obtain ⟨c, d, rfl⟩ := (hermitianDomain_complexModel_eq_image h).1.le a
    obtain ⟨c, rfl⟩ := (hMemV5 c).1 ((cayley_sub_mem_iff (D := ⟨n, L, J, h⟩) h d (fun u s v t => by
      obtain ⟨u, rfl⟩ := (hMemV5 u).1 s
      obtain ⟨v, rfl⟩ := (hMemV5 v).1 t
      exact (hMemV5 _).2 ⟨_, hb u v⟩) fun u s => by
      obtain ⟨u, rfl⟩ := (hMemV5 u).1 s
      exact (hMemV5 _).2 ⟨ad L' ℝ J' *ᵥ u, by rw [mulVec_mulVec, e, mulVec_mulVec]⟩).1 b)
    obtain ⟨w, hw⟩ := (hMemV5 _).1 b
    have m : c ∈ shiftedVertexProduct L' J' := ⟨inj (by rw [mulVec_mulVec, hPhiIntertwines, ← mulVec_mulVec, d.1, mulVec_neg]), by
      have := (d.2.conjTranspose_mul_mul_same inj).smul (inv_pos.2 q0)
      rwa [conjTranspose_eq_transpose_of_trivial, PureShimura2.L.extendModuli, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.sub_mul, ← hr, Matrix.one_mul,
        show Φ - Φ * ad L' ℝ c = Φ * (1 - ad L' ℝ c) by rw [Matrix.mul_sub, Matrix.mul_one], ← Matrix.mul_assoc _ Φ, Matrix.neg_mul,
        Matrix.mul_assoc _ _ Φ, ← hPhiIntertwines, ← Matrix.mul_assoc, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k, smul_mul_assoc,
        ← smul_neg, smul_mul_assoc, inv_smul_smul₀ q0.ne'] at this⟩
    refine ⟨J' + w, (hermitianDomain_complexModel_eq_image h').1.ge ⟨c, m, ((cayley_eq_iff m).2 (inj ?_)).symm⟩, by simp [hw]⟩
    have s := (cayley_eq_iff (z := J) d).1 rfl
    have t := z' c
    simp only [sub_mulVec, add_mulVec, one_mulVec, mulVec_add, mulVec_sub, hb, hw] at s t ⊢
    linear_combination (norm := module) s + (2 : ℝ) • t

theorem killing_galois_conj (σ : IsIntegralAutomorph) (x y : Vec2 n ℂ) : S σ x ⬝ᵥ killingMatrix2 L ℂ *ᵥ S σ y = σ (x ⬝ᵥ killingMatrix2 L ℂ *ᵥ y) :=
  show (σ ∘ x) ⬝ᵥ killingMatrix2 L ℂ *ᵥ (σ ∘ y) = _ by simp [killingMatrix2, mulVec, dotProduct]
theorem killing_real_cast (x y : Vec2 n ℝ) : ((x ⬝ᵥ killingMatrix2 L ℝ *ᵥ y : ℝ) : ℂ) = permutationTags x ⬝ᵥ killingMatrix2 L ℂ *ᵥ permutationTags y := by simp [permutationTags, killingMatrix2, mulVec, dotProduct]
theorem exists_pos_rat_smul_killing (P : RationalSlTwoFrame L' J' E A ⊤) {φ : Matrix (Fin n) (Fin m) ℤ} (inj : Function.Injective (intToComplex φ).mulVec)
    (hm : ∀ x y, intToComplex φ *ᵥ B L' x y = B L (intToComplex φ *ᵥ x) (intToComplex φ *ᵥ y)) : ∃ q : ℚ, 0 < q ∧ (graphPoint φ)ᵀ * killingMatrix2 L ℝ * graphPoint φ = q • killingMatrix2 L' ℝ := by
  have t := degree_blockSum_ge P
  let o : Fin r := ⟨0, P.isActiveSlot.2⟩
  have hf : B L' (B L' (P.e o) (P.f o)) (P.f o) = -(2 : ℂ) • P.f o := by rw [t.basisThreePointLimit, t.two]; simp
  obtain ⟨N', a⟩ := killing_self_eq_nat_add_four rfl (t.bracket_h_e_self o) hf (t.e0 o)
  obtain ⟨N, b⟩ := killing_self_eq_nat_add_four (hm (P.e o) (P.f o)).symm (by rw [← hm, t.bracket_h_e_self, mulVec_smul]) (by rw [← hm, hf, mulVec_smul])
    fun z => t.e0 o (inj (z.trans (mulVec_zero _).symm))
  obtain ⟨q, q0, hq⟩ : ∃ q : ℚ, 0 < q ∧ (q : ℂ) * (N' + 4 : ℕ) = (N + 4 : ℕ) := ⟨(N + 4 : ℕ) / (N' + 4 : ℕ), by positivity, by
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]⟩
  obtain ⟨β, hβ⟩ : ∃ β : Vec2 m ℂ →ₗ[ℂ] Vec2 m ℂ →ₗ[ℂ] ℂ, ∀ x y,
      β x y = (intToComplex φ *ᵥ x) ⬝ᵥ killingMatrix2 L ℂ *ᵥ intToComplex φ *ᵥ y - q * x ⬝ᵥ killingMatrix2 L' ℂ *ᵥ y :=
    ⟨toBilin' ((intToComplex φ)ᵀ * killingMatrix2 L ℂ * intToComplex φ - (q : ℂ) • killingMatrix2 L' ℂ), fun x y => by
      rw [toBilin'_apply', sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec x, vecMul_transpose, smul_eq_mul]⟩
  have := exists_const_smul_of_torsion_lifts (β := β) (fun x u v => by rw [hβ, hβ, hm, hm, bracket_apply, bracket_apply, bracket_apply, bracket_apply, killing_ad_mulVec_left, killing_ad_mulVec_left]; ring) P
    (fun x y => by rw [hβ, hβ, killing_symm, killing_symm x]) (fun σ x z => LinearMap.ext fun y => by
      rw [← galoisMap_galoisMap_symm σ y, hβ, ← galois_comm_int_matrix_mulVec, ← galois_comm_int_matrix_mulVec, killing_galois_conj, killing_galois_conj, ← map_ratCast σ q, ← map_mul, ← map_sub, ← hβ, z]; simp) (o := o)
    (by rw [hβ, a, b, hq, sub_self])
  refine ⟨q, q0, PureShimura2.L.matrix_ext_of_dot_mul_vec fun u v => ofReal_injective ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, smul_mulVec, dotProduct_smul, Rat.smul_def, ofReal_mul,
    killing_real_cast, killing_real_cast, real_cast_int_matrix_mulVec, real_cast_int_matrix_mulVec, ofReal_ratCast, ← sub_eq_zero, ← hβ, this, LinearMap.zero_apply]

theorem exists_sub_lattice_model (s : Lie.Sub L (degreeBlock U)) : ∃ (m : ℕ) (L' : LieLattice2 m) (φ : Matrix (Fin n) (Fin m) ℤ) (ψ : Vec2 n ℂ →ₗ[ℂ] Vec2 m ℂ),
    (∀ x y, intToComplex φ *ᵥ B L' x y = B L (intToComplex φ *ᵥ x) (intToComplex φ *ᵥ y)) ∧ (∀ x, matrixCentralizer x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧ (∀ x, intToComplex φ *ᵥ x ∈ degreeBlock U) ∧
      (∀ x, ψ (intToComplex φ *ᵥ x) = x) ∧ (∀ v ∈ degreeBlock U, intToComplex φ *ᵥ ψ v = v) ∧ (∀ σ v, S σ (ψ v) = ψ (S σ v)) ∧ ∀ v, Support2 E v → Support2 E (ψ v) := by
  let ι : Vec2 n ℤ →ₗ[ℤ] Vec2 n ℂ := ((Int.castAddHom ℂ).compLeft (Fin n)).toIntLinearMap
  have hMemDegreeBlockIff : ∀ x : Vec2 n ℤ, domainActionMatrix x ∈ degreeBlock U ↔ matrixCentralizer x ∈ U := fun x => by
    rw [← cast_mem_realSpan_iff, ← ofReal_mem_rationalSpan_iff, show permutationTags (countable_algebraicClosure_rat (matrixCentralizer x)) = domainActionMatrix x from funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer, domainActionMatrix]]
  obtain ⟨m, L', Θ, a, b, c⟩ := localShiftPoint (L' := L) (Λ := (((degreeBlock U).restrictScalars ℤ).comap ι).map ι)
    ((IsNoetherian.noetherian _).map _) (by
      rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
      exact ⟨_, show domainActionMatrix (ad L ℤ x *ᵥ y) ∈ degreeBlock U by rw [int_cast_ad_mulVec]; exact s _ u _ v, int_cast_ad_mulVec x y⟩)
  have d := fun j => (b _).2 ⟨_, congrArg (Θ *ᵥ ·) (domainActionMatrix_single j)⟩
  obtain ⟨φ, hφ⟩ := ofEntries (Θ := 1) Θ.mulVecLin fun j => (d j).imp fun x u => (one_mulVec _).trans u.2
  obtain rfl : intToComplex φ = Θ := ext_iff_mulVec.2 fun v => (one_mulVec _).symm.trans (hφ v)
  have isAutomorphism_of_congruence : Function.Injective (domainActionMatrix (n := n)) := fun _ _ e => funext fun i => Int.cast_injective (congrFun e i)
  have la : ∀ x, matrixCentralizer x ∈ U ↔ ∃ y, x = φ *ᵥ y := fun x => ⟨fun u => ((b _).1 ⟨x, (hMemDegreeBlockIff x).2 u, rfl⟩).imp fun y e =>
    isAutomorphism_of_congruence (e.symm.trans (action_mul6 φ y).symm), fun ⟨y, e⟩ => by
      obtain ⟨z, u, v⟩ := (b _).2 ⟨y, rfl⟩
      exact (hMemDegreeBlockIff x).1 (by rw [e, action_mul6, ← v]; exact u)⟩
  obtain ⟨ψ, hψ⟩ := (φ.map (Int.cast : ℤ → ℚ)).mulVecLin.exists_leftInverse_of_injective (eq_bot_iff.2 fun x (u : _ *ᵥ x = 0) => by
    obtain ⟨e, y, e0, theta_mem_projective_cone, y2⟩ := den x
    obtain rfl : y = 0 := a (show intToComplex φ *ᵥ domainActionMatrix y = intToComplex φ *ᵥ domainActionMatrix 0 by
      rw [y2, mulVec_smul, ← rat_cast_int_matrix_mulVec, u, ← action_mul6, mulVec_zero]; exact funext fun i => by simp [ratVecToComplex, domainActionMatrix])
    exact funext fun i => by simpa [matrixCentralizer, e0] using congrFun theta_mem_projective_cone i)
  have k : ∀ x, (LinearMap.toMatrix' ψ).map (Rat.castHom ℂ) *ᵥ intToComplex φ *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, show intToComplex φ = (φ.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℂ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm,
      ← Matrix.map_mul, ← LinearMap.toMatrix'_toLin' (φ.map _), ← LinearMap.toMatrix'_comp, toLin'_apply', hψ]
    simp
  refine ⟨m, L', φ, mulVecLin _, c, la, fun x => ?_, k, fun v u => ?_, fun σ v => (galoisMap_mulVec σ v _).trans
    (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast σ _)), fun v u i => show ∑ j, ((_ : ℚ) : ℂ) * v j ∈ E from
      sum_mem fun j _ => mul_mem (SubfieldClass.ratCast_mem E _) (u j)⟩
  · exact col_mem (fun j => (d j).elim fun _ u => Set.mem_of_eq_of_mem u.2.symm u.1) x
  · obtain ⟨x, rfl⟩ := (Submodule.span_le (p := LinearMap.range (intToComplex φ).mulVecLin)).2 (Set.image_subset_iff.2 fun x u => by
      obtain ⟨e, y, e0, theta_mem_projective_cone, y2⟩ := den x
      obtain ⟨z, rfl⟩ := (la y).1 (theta_mem_projective_cone ▸ U.smul_mem _ u)
      exact (Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 e0)).1 ⟨domainActionMatrix z, (action_mul6 φ z).symm.trans y2⟩) u
    exact congrArg _ (k x)

theorem exists_reduced_subdomain (h : J ∈ periodPoints2 L) (P : RationalSlTwoFrame L J E A U) : ∃ (m : ℕ) (L' : LieLattice2 m) (φ : Matrix (Fin n) (Fin m) ℤ), ∃ J' ∈ periodPoints2 L',
    (CoordinateRankEmbedding L L' φ ∧ ad L ℝ (J - graphPoint φ *ᵥ J') * graphPoint φ = 0 ∧ (∀ x, matrixCentralizer x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧
      (fun y => J + graphPoint φ *ᵥ (y - J')) '' hermitianDomain2 L' J' = {x ∈ hermitianDomain2 L J | x - J ∈ project2 U} ∧
      (∃ q : ℚ, 0 < q ∧ (graphPoint φ)ᵀ * killingMatrix2 L ℝ * graphPoint φ = q • killingMatrix2 L' ℝ) ∧ ∃ P' : RationalSlTwoFrame L' J' E A ⊤, P'.μ = P.μ ∧ (P.IsGaloisCompatible2 → P'.IsGaloisCompatible2)) ∧
    Function.Injective (intToComplex φ).mulVec ∧ (∀ x y, intToComplex φ *ᵥ B L' x y = B L (intToComplex φ *ᵥ x) (intToComplex φ *ᵥ y)) ∧
      (∀ y, intToComplex φ *ᵥ B L' (permutationTags J') y = B L (permutationTags J) (intToComplex φ *ᵥ y)) ∧ ∀ v, v ∈ degreeBlock U ↔ ∃ x, intToComplex φ *ᵥ x = v := by
  have t := degree_blockSum_ge P
  have s : Lie.Sub L (degreeBlock U) := P.gen.1.1
  have hMemSmul := fun σ i => galois_mem_rationalSpan σ _ (generated_le_block P (e_mem_generated i))
  have hMem54 := fun i => generated_le_block P (f_mem_generated i)
  have hDegreeBlockStable : ∀ w ∈ degreeBlock U, B L (permutationTags J) w ∈ degreeBlock U := fun w a => (gen P (shiftDerivation s s (permutationTags J)) (fun σ i => ⟨hMemSmul σ i,
    Submodule.mem_comap.2 (by rw [third_joint_of_generation_and_bounds]; exact Submodule.smul_mem _ _ (hMemSmul σ i))⟩) a).2
  have hBlockNondegenerate : ∀ w ∈ degreeBlock U, (∀ x ∈ degreeBlock U, B L w x = 0) → w = 0 := fun w a b => auxNode h (galois_mem_rationalSpan powAct) hDegreeBlockStable w a fun x c => by
    have k : ∀ x ∈ degreeBlock U, ∀ y, toBilin' (killingMatrix2 L ℂ) w (B L x y) = 0 := fun x c y => by
      rw [toBilin'_apply', bracket_apply, ← neg_eq_zero, ← killing_ad_mulVec_left, ← bracket_apply, bracket_antisymm, b x c, neg_zero, zero_dotProduct]
    refine (toBilin'_apply' _ _ _).symm.trans (gen P (W := degreeBlock U ⊓ LinearMap.ker (toBilin' (killingMatrix2 L ℂ) w))
      (fun u d v e => ⟨s u d.1 v e.1, k u d.1 v⟩) (fun σ i => ⟨hMemSmul σ i, ?_⟩) c).2
    have := k _ (galois_mem_rationalSpan σ _ (generated_le_block P (bracket_mem_generated (e_mem_generated i) (f_mem_generated i)))) (S σ (P.e i))
    rw [← galoisMap_bracket, t.bracket_h_e_self, galoisMap_smul, map_smul, map_ofNat] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  obtain ⟨u, u1, hUCond⟩ := exists_scaled_trace_projection h (galois_mem_rationalSpan powAct) hDegreeBlockStable s hDegreeBlockStable
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at hUCond
  obtain ⟨m, L', φ, ψ, hm, la, mU, hPhiCond, hPsiCond, hPsiAction, hPsiAux6⟩ := exists_sub_lattice_model (E := E) s
  have inj : Function.Injective (intToComplex φ).mulVec := Function.LeftInverse.injective hPhiCond
  obtain ⟨J', hJRel⟩ := real_ceiling_bound ((hPsiAction powAct u).trans (congrArg ψ (sub_eq_zero.1 (hBlockNondegenerate _ (sub_mem (galois_mem_rationalSpan powAct u u1) u1) fun x a => by
    rw [map_sub, LinearMap.sub_apply, ← hUCond x a, ← conjMap_conjMap x, ← galoisMap_bracket, ← hUCond _ (galois_mem_rationalSpan powAct x a), galoisMap_bracket, conjMap_ofReal, sub_self]))))
  have hj : ∀ y, intToComplex φ *ᵥ B L' (permutationTags J') y = B L (permutationTags J) (intToComplex φ *ᵥ y) := fun y => by rw [hm, hJRel, hPsiCond u u1, hUCond _ (mU y)]
  have h' : J' ∈ periodPoints2 L' := mem_periods_of_map {()} (Θ := fun _ => intToComplex φ) h (fun _ _ _ => star_intCast _) (fun _ => hm) (fun _ => hj)
    (fun x a => inj ((a _ (Finset.mem_singleton_self _)).trans (mulVec_zero _).symm)) fun x a => inj ((hBlockNondegenerate _ (mU x) fun v b => by
      rw [← hPsiCond v b, ← hm, a, mulVec_zero]).trans (mulVec_zero _).symm)
  have be : ∀ σ i, intToComplex φ *ᵥ S σ (ψ (P.e i)) = S σ (P.e i) := fun σ i => by rw [hPsiAction, hPsiCond _ (hMemSmul σ i)]
  have hMulVecPsiBasis : ∀ i, intToComplex φ *ᵥ ψ (P.e i) = P.e i := be (.refl ℂ)
  have hPsiBasis := fun i => hPsiCond _ (hMem54 i)
  have i0 : ∀ x, intToComplex φ *ᵥ x = 0 → x = 0 := fun x a => inj (a.trans (mulVec_zero _).symm)
  have hLieSubMap : ∀ W : Submodule ℂ (Vec2 m ℂ), Lie.Sub L' W → Lie.Sub L (W.map (intToComplex φ).mulVecLin) := by
    rintro W w _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, w x a y b, hm x y⟩
  have hMemOfMulVecMemMap : ∀ (W : Submodule ℂ (Vec2 m ℂ)) x, intToComplex φ *ᵥ x ∈ W.map (intToComplex φ).mulVecLin → x ∈ W := fun W x ⟨y, a, b⟩ => inj b ▸ a
  have hMemTop : ∀ x, x ∈ degreeBlock (⊤ : RationalSubspace m) := fun x => mem_rationalSpan_iff_forall_functional.2 fun _ => trivial
  let P' : RationalSlTwoFrame L' J' E A ⊤ := ⟨ψ ∘ P.e, ψ ∘ P.f, P.c, P.μ, P.isActiveSlot, fun i => ⟨fun z => t.e0 i ((hMulVecPsiBasis i).symm.trans
      ((congrArg _ z).trans (mulVec_zero _))), fun k => ⟨hPsiAux6 _ (t.hMemSmul i) k, hPsiAux6 _ (t.hMem54 i) k⟩,
      (hPsiAction powAct _).trans ((congrArg ψ (t.isFormula_set_eq i)).trans (map_smul _ _ _))⟩, fun i j => ⟨(inj (show _ *ᵥ B L' (B L' (ψ _) (ψ _)) (ψ _) = _ *ᵥ _ • ψ _ by
        rw [hm, hm, mulVec_smul, hMulVecPsiBasis, hMulVecPsiBasis, hPsiBasis, t.he])).trans (Int.cast_smul_eq_zsmul ℂ _ _),
      fun d => i0 (B L' (ψ _) (ψ _)) (by rw [hm, hMulVecPsiBasis, hPsiBasis, t.hEq6 i j d])⟩,
    fun σ i => inj (show _ *ᵥ B L' _ (S σ (ψ _)) = _ *ᵥ _ • S σ (ψ _) by rw [hj, mulVec_smul, be, third_joint_of_generation_and_bounds]),
    fun σ i j => i0 (B L' (S σ (B L' (ψ _) (ψ _))) (B L' (ψ _) (ψ _))) (by
      rw [hm, ← galois_comm_int_matrix_mulVec, hm, hm, hMulVecPsiBasis, hMulVecPsiBasis, hPsiBasis, hPsiBasis]; exact P.tor σ i j), ⟨⟨fun _ _ _ _ => hMemTop _, fun _ _ => hMemTop _⟩,
    fun W w x _ => hMemOfMulVecMemMap W x (gen P (hLieSubMap W w.1) (fun σ i => ⟨_, w.2 σ i, be σ i⟩) (mU x))⟩,
    fun W hWidthBound hWInjective σ i j => hMemOfMulVecMemMap W (B L' (S σ (ψ _)) (ψ _)) (by
      rw [hm, be, hMulVecPsiBasis]; exact P.defectIdeal _ (hLieSubMap W hWidthBound) (fun i => ⟨⟨_, (hWInjective i).1, hMulVecPsiBasis i⟩, _, (hWInjective i).2, hPsiBasis i⟩) σ i j)⟩
  obtain ⟨q, q0, hq⟩ := exists_pos_rat_smul_killing P' inj hm
  have isAutomorphism_of_congruence : ∀ k, Function.Injective (domainActionMatrix (n := k)) := fun _ _ _ e => funext fun i => Int.cast_injective (congrFun e i)
  have z : ad L ℝ (J - graphPoint φ *ᵥ J') * graphPoint φ = 0 := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, ad_sub, sub_mulVec, zero_mulVec, sub_eq_zero]
    exact ofReal_injective2 (by simp only [ofReal_ad_mulVec, real_cast_int_matrix_mulVec, ← hm, hj])
  refine ⟨m, L', φ, J', h', ?_, inj, hm, hj, fun v => ⟨fun a => ⟨_, hPsiCond v a⟩, fun ⟨x, a⟩ => by rw [← a]; exact mU x⟩⟩
  exact ⟨⟨(LinearMap.finrank_range_of_inj (f := φ.mulVecLin) fun x y e => isAutomorphism_of_congruence _ (inj ((action_mul6 φ x).symm.trans
    ((congrArg domainActionMatrix e).trans (action_mul6 φ y))))).trans (Module.finrank_fin_fun ℤ), fun x => ext_iff_mulVec.2 fun y => isAutomorphism_of_congruence _ (by
      simp only [← mulVec_mulVec, int_cast_ad_mulVec, action_mul6 φ, hm])⟩, z, la, complex_dimension_sl_two h h' (fun x y e => ofReal_injective2 (inj ((real_cast_int_matrix_mulVec φ x).symm.trans
    ((congrArg permutationTags e).trans (real_cast_int_matrix_mulVec φ y))))) (fun x => ext_iff_mulVec.2 fun y => ofReal_injective2 (by simp only [← mulVec_mulVec, ofReal_ad_mulVec, real_cast_int_matrix_mulVec, hm]))
    z (Rat.cast_pos.2 q0) (hq.trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm) fun x => ⟨fun a => (real_ceiling_bound ((hPsiAction powAct _).trans
      (congrArg ψ (conjMap_ofReal x)))).imp fun y e => ofReal_injective2 (by rw [real_cast_int_matrix_mulVec, e, hPsiCond _ (ofReal_mem_rationalSpan_iff.2 a)]), fun ⟨y, e⟩ => ofReal_mem_rationalSpan_iff.1 (by rw [← e, real_cast_int_matrix_mulVec]; exact mU _)⟩,
    ⟨q, q0, hq⟩, P', rfl, fun F σ => (F σ).imp_right fun a i j => ⟨i0 (B L' (S σ (ψ _)) (ψ _)) (by rw [hm, be, hMulVecPsiBasis]; exact (a i j).1),
      i0 (B L' (S σ (ψ _)) (ψ _)) (by rw [hm, be, hPsiBasis]; exact (a i j).2)⟩⟩
theorem statement_holds2 : SubDatumReduction := fun _ _ _ h _ _ _ _ P _ =>
  let ⟨m, L', φ, J', a, b, _⟩ := exists_reduced_subdomain h P
  ⟨m, L', φ, J', a, b⟩

end PureShimura2.LT.A
