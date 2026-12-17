/- Reading edition
Builds Killing-orthogonal integral projections onto rational subspaces and shows
Cayley-type parametrizations restrict to real-analytic functions along lines, combining
these to establish the polynomial perturbation bounds.
-/

import P.PureShimura.S.SpecialPointDensityCriterion
import P.PureShimura.C.ComplexStructureProjectors

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.L
open Matrix Module
open Complex Filter Topology
variable {D : Datum2} {U : RationalSubspace D.n} {x y b : Vec2 D.n ℝ}

theorem exists_killing_orthogonal_projection {n : ℕ} {L : LieLattice2 n} {R : Type} [Field R] (V : Submodule R (Vec2 n R))
    (h : ∀ w ∈ V, (∀ x ∈ V, w ⬝ᵥ killingMatrix2 L R *ᵥ x = 0) → w = 0) (z : Vec2 n R) :
    ∃ b ∈ V, ∀ x ∈ V, (z - b) ⬝ᵥ killingMatrix2 L R *ᵥ x = 0 := by
  obtain ⟨b, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm
    (f := (toBilin' (killingMatrix2 L R)).restrict V)).1 ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (h w w.2 fun x a =>
      (toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨x, a⟩))) (toBilin' (killingMatrix2 L R) z ∘ₗ V.subtype)
  refine ⟨b, b.2, fun x a => ?_⟩
  rw [sub_dotProduct, sub_eq_zero, ← toBilin'_apply', ← toBilin'_apply']
  exact (LinearMap.congr_fun e ⟨x, a⟩).symm
theorem killing_nondegenerate_on_real_span (h : D.TorsionMatrixCompatibility U y) : ∀ w ∈ project2 U, (∀ x ∈ project2 U, w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0) → w = 0 :=
  fun w a k => by_contra fun hNot => (twisted_killing_form_neg h.1 hNot).ne
    (k _ (add_mem a ((project2 U).smul_mem _ (ad_mulVec_mem_of_generators h.2.2 _ (ad_mulVec_mem_of_generators h.2.2 w a)))))
theorem killing_orthogonal_extends_to_real_span {w : Vec2 D.n ℚ} (h : ∀ x ∈ U, w ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0) : ∀ x ∈ project2 U, countable_algebraicClosure_rat w ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0 :=
  fun x a => (toBilin'_apply' _ _ _).symm.trans ((realSpan_le_iff (W := LinearMap.ker (toBilin' (killingMatrix2 D.L ℝ) (countable_algebraicClosure_rat w)))).2 (fun z c =>
    (toBilin'_apply' _ _ _).trans (by
      simpa [countable_algebraicClosure_rat, killingMatrix2, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) (h z c))) a)
theorem integral_projection_extends_linearly {n : ℕ} {K : Type} [Field K] (ι : ℤ →+* K) (v : SquareMatrix n ℤ) (N : K) (V : Submodule K (Vec2 n K))
    (κ : SquareMatrix n K) (h : ∀ i, (fun j => ι (v j i)) ∈ V ∧ ∀ x ∈ V, (N • Pi.single i (1 : K) - fun j => ι (v j i)) ⬝ᵥ κ *ᵥ x = 0)
    (z : Vec2 n K) : v.map ι *ᵥ z ∈ V ∧ ∀ x ∈ V, (N • z - v.map ι *ᵥ z) ⬝ᵥ κ *ᵥ x = 0 := by
  have e : v.map ι *ᵥ z = ∑ i, z i • fun j => ι (v j i) := funext fun j => by simp [mulVec, dotProduct, mul_comm]
  refine ⟨e ▸ sum_mem fun i _ => V.smul_mem _ (h i).1, fun x a => ?_⟩
  rw [e, congrArg (N • ·) (pi_eq_sum_univ' z), Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, (h i).2 x a, smul_zero]
theorem cast_single_eq_single {n : ℕ} (i : Fin n) : matrixCentralizer (Pi.single i 1) = Pi.single i 1 :=
  funext fun j => by simp [matrixCentralizer, Pi.single_apply]
theorem isCellProjection_of_integral_vectors {N : ℕ} (hPos13 : 0 < N) (v : Fin D.n → Vec2 D.n ℤ)
    (h : ∀ i, matrixCentralizer (v i) ∈ U ∧ ∀ x ∈ U, ((N : ℚ) • Pi.single i (1 : ℚ) - matrixCentralizer (v i)) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0) :
    D.IsCellProjection U N (of v)ᵀ :=
  ⟨hPos13, fun a => (congrArg (fun b => b ∈ U ∧ ∀ x ∈ U, ((N : ℚ) • matrixCentralizer a - b) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0) (funext fun i =>
    (Int.castRingHom ℚ).map_mulVec _ a i)).mpr (integral_projection_extends_linearly (Int.castRingHom ℚ) (of v)ᵀ N U _ h (matrixCentralizer a))⟩
theorem exists_cell_projection2 (h : D.TorsionMatrixCompatibility U y) : ∃ N v, D.IsCellProjection U N v := by
  choose b b1 b2 using fun i => exists_killing_orthogonal_projection U (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (killing_nondegenerate_on_real_span h _ (cast_mem_realSpan a) (killing_orthogonal_extends_to_real_span k)) j)) (Pi.single i 1)
  obtain ⟨N, hPos13, hN⟩ : ∃ N : ℕ, 0 < N ∧ ∀ i j, (b i j).den ∣ N := ⟨∏ p : Fin D.n × Fin D.n, (b p.1 p.2).den,
    Finset.prod_pos fun _ _ => Rat.den_pos _, fun i j => Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))⟩
  choose c hc using hN
  refine ⟨N, _, isCellProjection_of_integral_vectors hPos13 (fun i j => c i j * (b i j).num) fun i => ?_⟩
  rw [show (matrixCentralizer fun j => c i j * (b i j).num) = (N : ℚ) • b i from funext fun j => by
    rw [hc i j]; simp [matrixCentralizer, mul_comm, ← mul_assoc], ← smul_sub]
  exact ⟨U.smul_mem _ (b1 i), fun x a => by rw [smul_dotProduct, b2 i x a, smul_zero]⟩
theorem projections_idempotent (h : y ∈ D.X) : D.pm y * D.pm y = D.pm y ∧ D.bracket2 y * D.bracket2 y = D.bracket2 y := by
  rw [pm_eq_lowerProj, upperProj_eq]
  exact projection_relation (tripotent_of_mem_period (connectedComponentIn_subset _ _ h)) (by rw [sub_self, sub_self])
theorem cancelsOnSteps_iff_compatible (idealUnit : N.domainAutomorphismProperties) (h : D.TorsionMatrixCompatibility U y) {N v} (p : D.IsCellProjection U N v) (a : x ∈ D.X) :
    D.PreservesPeriodFlag (v.map (Int.cast : ℤ → ℂ)) x ↔ D.TorsionMatrixCompatibility U x := by
  have k := integral_projection_extends_linearly (Int.castRingHom ℝ) v N (project2 U) (killingMatrix2 D.L ℝ) fun i => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single i 1)
    exact ⟨(congrArg (· ∈ project2 U) (funext fun j => by simp [countable_algebraicClosure_rat, matrixCentralizer])).mp (cast_mem_realSpan p1), fun z c => (congrArg (· ⬝ᵥ _)
      (funext fun j => by simp [countable_algebraicClosure_rat, matrixCentralizer, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)])).trans (killing_orthogonal_extends_to_real_span p2 z c)⟩
  rw [show v.map (Int.cast : ℤ → ℂ) = (v.map (Int.castRingHom ℝ)).map ofReal from
    Matrix.ext fun i j => (ofReal_intCast _).symm]
  generalize v.map (Int.castRingHom ℝ) = w at k
  refine ⟨fun c => ⟨a, h.2.1, fun z m => ?_⟩, fun c => ?_⟩
  · rw [← (project2 U).smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne' : (N : ℝ) ≠ 0), ← mulVec_smul, sub_eq_zero.1 (killing_nondegenerate_on_real_span h _
      (sub_mem ((project2 U).smul_mem _ (cast_mem_realSpan m)) (k _).1) (k _).2), mulVec_mulVec, ← ((idealUnit D).2.2 x a).2.2.1 w c,
      ← mulVec_mulVec]
    exact (k _).1
  have e : w * ad D.L ℝ x = ad D.L ℝ x * w := ext_iff_mulVec.2 fun z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    refine sub_eq_zero.1 (killing_nondegenerate_on_real_span h _ (sub_mem (k _).1 (ad_mulVec_mem_of_generators c.2.2 _ (k z).1)) fun u m => ?_)
    rw [← sub_sub_sub_cancel_left _ _ ((N : ℝ) • ad D.L ℝ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_smul,
      ← mulVec_sub, killing_ad_mulVec_left, (k z).2 _ (ad_mulVec_mem_of_generators c.2.2 u m), neg_zero, sub_zero]
  have e1 : Commute (w.map ofReal) (D.complexAdjoint x) := by
    rw [Datum2.complexAdjoint, ad_complexify]
    exact Commute.map e ofRealHom.mapMatrix
  have c1 : Commute _ (D.pm x) := ((e1.smul_right I).sub_right (e1.pow_right 2)).smul_right _
  have c2 : Commute _ (D.bracket2 x) := (((e1.smul_right I).add_right (e1.pow_right 2)).smul_right _).neg_right
  exact ⟨by rw [← c1.eq, mul_assoc, mul_sub, mul_one, (projections_idempotent a).1, sub_self, mul_zero], by
    rw [mul_assoc, c2.eq, ← mul_assoc, sub_mul, one_mul, (projections_idempotent a).2, sub_self, zero_mul]⟩
theorem complex_embedding_mem_block_iff (h : D.TorsionMatrixCompatibility U y) : Lie.residue_partition_sum_mem D.L y b ∈ degreeBlock U ↔ b ∈ project2 U := by
  have c : ∀ z ∈ project2 U, permutationTags z ∈ degreeBlock U := fun z a => mem_rationalSpan_iff_forall_functional.2 fun φ =>
    mem_real_span_iff_rho_add_central.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)
  exact ⟨fun a => mem_real_span_iff_rho_add_central.2 fun φ => (congrArg (· ∈ U) (funext fun i => congrArg φ (embedding_re_eq b i))).mp
    (mem_rationalSpan_iff_forall_functional.1 a (φ ∘ₗ reLm.restrictScalars ℚ)), fun a => add_mem (c b a) ((degreeBlock U).smul_mem I (c _ (ad_mulVec_mem_of_generators h.2.2 b a)))⟩
theorem finrank_slice_eq_periodCoordinate (h : D.TorsionMatrixCompatibility U y) : finrank ℂ (D.slice U y) = D.hFinMod U y := by
  have e : (project2 U ⊓ D.pp y).map (realToComplexEmbedding D y) = (D.slice U y).restrictScalars ℝ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun b a => ⟨(complex_embedding_mem_block_iff h).2 a.1, _, pm_fixes_embedded_vector h.1 a.2⟩) ?_
    rintro ξ ⟨a, η, c⟩
    have k : D.complexAdjoint y *ᵥ ξ = -I • ξ := by
      rw [← c, mulVecLin_apply, mulVec_mulVec, ← smul_mulVec, Datum2.pm, mul_smul_comm, mul_sub, ← pow_succ', Datum2.complexAdjoint,
        ad_complex_cube (connectedComponentIn_subset _ _ h.1), mul_smul_comm, ← pow_two]
      congr 1
      match_scalars <;> ring_nf
      simp
      norm_num
    obtain ⟨u, v, rfl⟩ : ∃ u v, ξ = permutationTags u + I • permutationTags v :=
      ⟨fun i => (ξ i).re, fun i => (ξ i).im, funext fun i => Complex.ext (by simp [permutationTags]) (by simp [permutationTags])⟩
    rw [complexAdjoint_mulVec_re_im] at k
    obtain rfl : ad D.L ℝ y *ᵥ u = v := funext fun i => by simpa [permutationTags] using congrArg re (congrFun k i)
    exact ⟨u, ⟨(complex_embedding_mem_block_iff h).1 a, -(ad D.L ℝ y *ᵥ u), funext fun i => by
      simpa [permutationTags, mulVec_neg, neg_eq_iff_eq_neg, -mulVec_mulVec] using congrArg im (congrFun k i)⟩, rfl⟩
  have := (Submodule.equivMapOfInjective (realToComplexEmbedding D y) embedding_injective2 (project2 U ⊓ D.pp y)).finrank_eq
  rw [e, finrank_inf_pp_eq_two_mul h] at this
  exact (Nat.eq_of_mul_eq_mul_left two_pos (this.trans (finrank_real_of_complex (D.slice U y)))).symm

section
open scoped Matrix.Norms.Operator
variable {n : ℕ} {L : LieLattice2 n} {t : ℂ}
theorem analyticAt_inv_mul_mulVec {A B : ℂ → SquareMatrix n ℂ} (a : AnalyticAt ℂ A t) (b : AnalyticAt ℂ B t) (h : (A t).det ≠ 0) (v : Vec2 n ℂ) :
    AnalyticAt ℂ (fun s => ((A s)⁻¹ * B s) *ᵥ v) t := by
  obtain ⟨u, e⟩ := (isUnit_iff_isUnit_det _).2 h.isUnit
  simp only [nonsing_inv_eq_ringInverse]
  exact ((LinearMap.applyₗ v ∘ₗ toLin'.toLinearMap).toContinuousLinearMap.analyticAt _).comp
    (((analyticAt_inverse u).comp_of_eq a e.symm).mul b)
theorem analyticAt_cayley_projection_formula (P : SquareMatrix n ℂ) (y₀ y b₀ b₁ : Vec2 n ℂ) {c : ℂ → Vec2 n ℂ} {p : ℂ → SquareMatrix n ℂ}
    (hc : c = fun s => ((1 - ad L ℂ (b₀ + s • b₁))⁻¹ * (1 + ad L ℂ (b₀ + s • b₁))) *ᵥ y)
    (hp : p = fun s => (2 : ℂ)⁻¹ • (I • ad L ℂ (c s) - ad L ℂ (c s) ^ 2)) (h : (1 - ad L ℂ (b₀ + t • b₁)).det ≠ 0)
    (h' : (p t * P + (1 - p t) * (1 - P)).det ≠ 0) :
    AnalyticAt ℂ (fun s => I • ((p s * P + (1 - p s) * (1 - P))⁻¹ *ᵥ p s *ᵥ y₀)) t := by
  have a : ∀ {c : ℂ → Vec2 n ℂ}, AnalyticAt ℂ c t → AnalyticAt ℂ (fun s => ad L ℂ (c s)) t := fun h =>
    ((adLinear L ℂ).toContinuousLinearMap.analyticAt _).comp h
  have a1 := a (c := fun s => b₀ + s • b₁) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have a2 := a (c := c) (hc ▸ analyticAt_inv_mul_mulVec (analyticAt_const.sub a1) (analyticAt_const.add a1) h y)
  have a3 : AnalyticAt ℂ p t := hp ▸ ((a2.const_smul (c := I)).sub (a2.pow 2)).const_smul (c := (2 : ℂ)⁻¹)
  simp only [mulVec_mulVec]
  exact (analyticAt_inv_mul_mulVec ((a3.mul analyticAt_const).add ((analyticAt_const.sub a3).mul analyticAt_const)) a3 h'
    y₀).const_smul (c := I)
end

theorem cayley_det_ne_zero_and_eq (m : b ∈ Lie.boundedDomain D.L y) : (1 - ad D.L ℂ (permutationTags b)).det ≠ 0 ∧
    ((1 - ad D.L ℂ (permutationTags b))⁻¹ * (1 + ad D.L ℂ (permutationTags b))) *ᵥ permutationTags y = permutationTags (Lie.constrainedValue D.L y b) := by
  have u := m.2.det_pos.ne'
  rw [show 1 - ad D.L ℝ b ^ 2 = (1 + ad D.L ℝ b) * (1 - ad D.L ℝ b) by noncomm_ring, det_mul, det_mul] at u
  have e0 : ad D.L ℂ (permutationTags b) = ofRealHom.mapMatrix (ad D.L ℝ b) := ad_complexify b
  have e1 := congrArg ofRealHom.mapMatrix (mul_nonsing_inv _ (right_ne_zero_of_mul (right_ne_zero_of_mul u)).isUnit)
  rw [map_mul, map_sub, map_one, ← e0] at e1
  refine ⟨det_ne_zero_of_right_inverse e1, ?_⟩
  rw [inv_eq_right_inv e1, e0, ← map_one ofRealHom.mapMatrix, ← map_add, ← map_mul]
  exact (complexify_mulVec2 _ _).symm
theorem analyticAt_real_comp_of_holomorphic {n : ℕ} {φ : Vec2 n ℂ → ℂ} {S} {r : ℂ → Vec2 n ℂ} {t : ℝ} (f : DifferentiableOn ℂ φ S) (a : AnalyticAt ℂ r t)
    (v : ∀ᶠ s in 𝓝 (t : ℂ), r s ∈ S) : AnalyticAt ℝ (fun t : ℝ => φ (r t)) t :=
  (((f.comp (s := {s | r s ∈ S ∧ AnalyticAt ℂ r s}) (fun _ h => h.2.differentiableAt.differentiableWithinAt)
    fun _ h => h.1).analyticAt (v.and a.eventually_analyticAt)).restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt t)
theorem exists_analytic_restriction_on_line (ch : N.BoundedFrobeniusPrime) {f} (hf : D.IsHolomorphicAtIdentity f) {b₀ b₁ : Vec2 D.n ℝ} : ∃ g : ℝ → ℂ, ∀ t, b₀ + t • b₁ ∈ Lie.boundedDomain D.L y →
    Lie.constrainedValue D.L y (b₀ + t • b₁) ∈ D.X → AnalyticAt ℝ g t ∧ g t = f (Lie.constrainedValue D.L y (b₀ + t • b₁)) := by
  obtain ⟨φ, f1, f2⟩ := hf
  have hBaseMemX : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨c, hc⟩ : ∃ c : ℂ → Vec2 D.n ℂ, c = fun s =>
    ((1 - ad D.L ℂ (permutationTags b₀ + s • permutationTags b₁))⁻¹ * (1 + ad D.L ℂ (permutationTags b₀ + s • permutationTags b₁))) *ᵥ permutationTags y := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℂ → SquareMatrix D.n ℂ, p = fun s => (2 : ℂ)⁻¹ • (I • ad D.L ℂ (c s) - ad D.L ℂ (c s) ^ 2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℂ → Vec2 D.n ℂ, r = fun s =>
    I • ((p s * D.pm D.y₀ + (1 - p s) * (1 - D.pm D.y₀))⁻¹ *ᵥ p s *ᵥ permutationTags D.y₀) := ⟨_, rfl⟩
  refine ⟨fun t => φ (D.pm D.y₀ *ᵥ r t), fun t m x => ?_⟩
  obtain ⟨k1_2, -, k2, hLower8⟩ := ((ch D).1 _ hBaseMemX).2 _ x
  obtain ⟨e0, e1⟩ := cayley_det_ne_zero_and_eq m
  rw [show permutationTags (b₀ + t • b₁) = permutationTags b₀ + (t : ℂ) • permutationTags b₁ from funext fun i => by simp [permutationTags]] at e0 e1
  generalize Lie.constrainedValue D.L y (b₀ + t • b₁) = z at *
  have e2 : p t = D.pm z := by simp only [hp, hc, e1, Datum2.pm, Datum2.complexAdjoint]
  have hPmEq : D.pm D.y₀ *ᵥ r t = D.co D.y₀ z := by rw [← k1_2, hr, Datum2.co, ← e2]
  have a := analyticAt_cayley_projection_formula _ (permutationTags D.y₀) _ _ _ hc hp e0 (by rwa [e2])
  rw [← hr] at a
  replace a : AnalyticAt ℂ (fun s => D.pm D.y₀ *ᵥ r s) t :=
    ((D.pm D.y₀).mulVecLin.toContinuousLinearMap.analyticAt _).comp a
  rw [← hPmEq] at hLower8
  exact ⟨analyticAt_real_comp_of_holomorphic f1 a ((tendsto_nhdsWithin_iff.2 ⟨a.continuousAt.tendsto, .of_forall fun s => by
    rw [Set.mem_setOf, mulVec_mulVec, (projections_idempotent hBaseMemX).1]⟩).eventually_mem (hLower8 _ self_mem_nhdsWithin)), by rw [f2 _ x, ← hPmEq]⟩

theorem polynomial_perturbation_bounds_hold (hc : Lie.Comparison2) (co : Lie.PeriodDomainCompatibility) (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) : F.SpecialLieStructure := by
  intro D U y h
  obtain ⟨k1_2, hLower8, -, -, -, -, k2⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h.1)
  obtain ⟨c1, c2, hCo⟩ := co D y h.1
  replace k2 := fun b a => (k2 b a).2.2 _ (realSpan_isSub h.2.1) (ad_mulVec_mem_of_generators h.2.2)
  have d : ∀ N v, D.IsCellProjection U N v → D.PrimePowerOrbitLocalSpec U N := fun N v p => ⟨p.1, fun a => ⟨_, p.2 a⟩⟩
  refine ⟨(exists_cell_projection2 h).imp fun N p => p.elim (d N), fun N => ⟨fun p => ?_, fun p => p.elim (d N)⟩,
    (exists_killing_orthogonal_projection _ (killing_nondegenerate_on_real_span h) y).imp fun a p => ⟨p.1, mem_realSpan_centralizer_iff.2 fun x m => killing_nondegenerate_on_real_span h _ ?_ fun z c => ?_⟩, compatible_lieCenter h, admissible_minimal_subspace h.1,
    fun x a => ?_, finrank_slice_eq_periodCoordinate h, fun f f' a a' e => by_contra fun k => ?_, fun N v p x => cancelsOnSteps_iff_compatible idealUnit h p⟩
  · choose v hWitness using fun i => p.2 (Pi.single i 1)
    exact ⟨_, isCellProjection_of_integral_vectors p.1 v (by simpa only [cast_single_eq_single] using hWitness)⟩
  · rw [mulVec_sub, ad_mul_vec_antisymm]
    exact sub_mem (neg_mem (ad_mulVec_mem_of_generators h.2.2 x m)) (realSpan_isSub h.2.1 x m a p.1)
  · exact (killing_ad_mulVec_left _ _ _).trans (neg_eq_zero.2 (p.2 _ (realSpan_isSub h.2.1 x m z c)))
  · obtain ⟨b, b1, rfl⟩ := k1_2.surjOn (c1.ge a)
    rw [(hCo b b1).1]
    exact ⟨fun m => ⟨(complex_embedding_mem_block_iff h).2 ((k2 b b1).1 m.2), _, pm_fixes_embedded_vector h.1 (c2.le b1.1)⟩, fun m => ⟨a, (k2 b b1).2 ((complex_embedding_mem_block_iff h).1 m.1)⟩⟩
  push Not at k
  obtain ⟨⟨x, x1, hx⟩, z, hz, hzSpec⟩ := k
  obtain ⟨u, u1, rfl⟩ := k1_2.surjOn (c1.ge x1.1)
  obtain ⟨v, v1, rfl⟩ := k1_2.surjOn (c1.ge hz.1)
  obtain ⟨g, g1⟩ := exists_analytic_restriction_on_line (y := y) (b₀ := u) (b₁ := v - u) ch a
  obtain ⟨g', g2⟩ := exists_analytic_restriction_on_line (y := y) (b₀ := u) (b₁ := v - u) ch a'
  have m := fun t (i : t ∈ Set.Icc (0 : ℝ) 1) => hLower8.add_smul_sub_mem u1 v1 i
  replace g1 := fun t i => g1 t (m t i) (c1.le (k1_2.mapsTo (m t i)))
  replace g2 := fun t i => g2 t (m t i) (c1.le (k1_2.mapsTo (m t i)))
  refine (AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (fun t i => (g1 t i).1) (fun t i => (g2 t i).1) (fun t i => ?_)
    isPreconnected_Icc).elim (fun k => hx ?_) fun k => hzSpec ?_
  · rw [(g1 t i).2, (g2 t i).2]
    exact e _ ⟨c1.le (k1_2.mapsTo (m t i)), (k2 _ (m t i)).2 (add_mem ((k2 u u1).1 x1.2)
      ((project2 U).smul_mem t (sub_mem ((k2 v v1).1 hz.2) ((k2 u u1).1 x1.2))))⟩
  · simpa using (g1 0 (by simp)).2.symm.trans (k 0 (by simp))
  · simpa using (g2 1 (by simp)).2.symm.trans (k 1 (by simp))

end PureShimura2.L
