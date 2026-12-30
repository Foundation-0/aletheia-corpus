import ZilberPink.Shimura.HermitianDomains.SpecialPoints
import ZilberPink.Shimura.HermitianDomains.UnipotentAutomorphisms

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Module
open Complex Filter Topology
variable {D : LieLatticeDatum} {U : RationalSubspace₃ D.n} {x y b : CoordVector D.n ℝ}

theorem exists_killingForm_orthogonal_decomposition {n : ℕ} {L : LieLat n} {R : Type} [Field R] (V : Submodule R (CoordVector n R))
    (h : ∀ w ∈ V, (∀ x ∈ V, w ⬝ᵥ killingFormMatrix L R *ᵥ x = 0) → w = 0) (z : CoordVector n R) :
    ∃ b ∈ V, ∀ x ∈ V, (z - b) ⬝ᵥ killingFormMatrix L R *ᵥ x = 0 := by
  obtain ⟨b, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm
    (f := (toBilin' (killingFormMatrix L R)).restrict V)).1 ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (h w w.2 fun x a =>
      (toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨x, a⟩))) (toBilin' (killingFormMatrix L R) z ∘ₗ V.subtype)
  refine ⟨b, b.2, fun x a => ?_⟩
  rw [sub_dotProduct, sub_eq_zero, ← toBilin'_apply', ← toBilin'_apply']
  exact (LinearMap.congr_fun e ⟨x, a⟩).symm
theorem killingForm_nondegenerate_realSpan (h : D.Nor U y) : ∀ w ∈ rs U, (∀ x ∈ rs U, w ⬝ᵥ killingFormMatrix D.L ℝ *ᵥ x = 0) → w = 0 :=
  fun w a k => by_contra fun w0 => (killingForm_cartanInvolution_neg h.1 w0).ne
    (k _ (add_mem a ((rs U).smul_mem _ (bracket_mem_of_mem_realSpan h.2.2 _ (bracket_mem_of_mem_realSpan h.2.2 w a)))))
theorem killingForm_ratCast_eq_zero_on_realSpan {w : CoordVector D.n ℚ} (h : ∀ x ∈ U, w ⬝ᵥ killingFormMatrix D.L ℚ *ᵥ x = 0) : ∀ x ∈ rs U, cq w ⬝ᵥ killingFormMatrix D.L ℝ *ᵥ x = 0 :=
  fun x a => (toBilin'_apply' _ _ _).symm.trans ((realSpan_le_iff (W := LinearMap.ker (toBilin' (killingFormMatrix D.L ℝ) (cq w)))).2 (fun z c =>
    (toBilin'_apply' _ _ _).trans (by
      simpa [cq, killingFormMatrix, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) (h z c))) a)
theorem map_mulVec_mem_and_orthogonal {n : ℕ} {K : Type} [Field K] (ι : ℤ →+* K) (v : SquareMatrix₁₁ n ℤ) (N : K) (V : Submodule K (CoordVector n K))
    (κ : SquareMatrix₁₁ n K) (h : ∀ i, (fun j => ι (v j i)) ∈ V ∧ ∀ x ∈ V, (N • Pi.single i (1 : K) - fun j => ι (v j i)) ⬝ᵥ κ *ᵥ x = 0)
    (z : CoordVector n K) : v.map ι *ᵥ z ∈ V ∧ ∀ x ∈ V, (N • z - v.map ι *ᵥ z) ⬝ᵥ κ *ᵥ x = 0 := by
  have e : v.map ι *ᵥ z = ∑ i, z i • fun j => ι (v j i) := funext fun j => by simp [mulVec, dotProduct, mul_comm]
  refine ⟨e ▸ sum_mem fun i _ => V.smul_mem _ (h i).1, fun x a => ?_⟩
  rw [e, congrArg (N • ·) (pi_eq_sum_univ' z), Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, (h i).2 x a, smul_zero]
theorem cz_pi_single_one {n : ℕ} (i : Fin n) : cz (Pi.single i 1) = Pi.single i 1 :=
  funext fun j => by simp [cz, Pi.single_apply]
theorem isProj_transpose_of_orthogonal {N : ℕ} (N0 : 0 < N) (v : Fin D.n → CoordVector D.n ℤ)
    (h : ∀ i, cz (v i) ∈ U ∧ ∀ x ∈ U, ((N : ℚ) • Pi.single i (1 : ℚ) - cz (v i)) ⬝ᵥ killingFormMatrix D.L ℚ *ᵥ x = 0) :
    D.IsProj U N (of v)ᵀ :=
  ⟨N0, fun a => (congrArg (fun b => b ∈ U ∧ ∀ x ∈ U, ((N : ℚ) • cz a - b) ⬝ᵥ killingFormMatrix D.L ℚ *ᵥ x = 0) (funext fun i =>
    (Int.castRingHom ℚ).map_mulVec _ a i)).mpr (map_mulVec_mem_and_orthogonal (Int.castRingHom ℚ) (of v)ᵀ N U _ h (cz a))⟩
theorem exists_isProj_of_normalises (h : D.Nor U y) : ∃ N v, D.IsProj U N v := by
  choose b b1 b2 using fun i => exists_killingForm_orthogonal_decomposition U (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (killingForm_nondegenerate_realSpan h _ (ratCast_mem_realSpan_of_mem a) (killingForm_ratCast_eq_zero_on_realSpan k)) j)) (Pi.single i 1)
  obtain ⟨N, N0, hN⟩ : ∃ N : ℕ, 0 < N ∧ ∀ i j, (b i j).den ∣ N := ⟨∏ p : Fin D.n × Fin D.n, (b p.1 p.2).den,
    Finset.prod_pos fun _ _ => Rat.den_pos _, fun i j => Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))⟩
  choose c hc using hN
  refine ⟨N, _, isProj_transpose_of_orthogonal N0 (fun i j => c i j * (b i j).num) fun i => ?_⟩
  rw [show (cz fun j => c i j * (b i j).num) = (N : ℚ) • b i from funext fun j => by
    rw [hc i j]; simp [cz, mul_comm, ← mul_assoc], ← smul_sub]
  exact ⟨U.smul_mem _ (b1 i), fun x a => by rw [smul_dotProduct, b2 i x a, smul_zero]⟩
theorem projMinus_projPlus_idempotent (h : y ∈ D.X) : D.pm y * D.pm y = D.pm y ∧ D.pl y * D.pl y = D.pl y := by
  rw [projMinus_eq_gradingProjector, pl_eq_plH_hc]
  exact fil (isCubeEqSelfElement_of_mem_pts (connectedComponentIn_subset _ _ h)) (by rw [sub_self, sub_self])
theorem keeps_projector_iff_normalises (au : N.ExponentialAutomorphisms) (h : D.Nor U y) {N v} (p : D.IsProj U N v) (a : x ∈ D.X) :
    D.Keeps (v.map (Int.cast : ℤ → ℂ)) x ↔ D.Nor U x := by
  have k := map_mulVec_mem_and_orthogonal (Int.castRingHom ℝ) v N (rs U) (killingFormMatrix D.L ℝ) fun i => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single i 1)
    exact ⟨(congrArg (· ∈ rs U) (funext fun j => by simp [cq, cz])).mp (ratCast_mem_realSpan_of_mem p1), fun z c => (congrArg (· ⬝ᵥ _)
      (funext fun j => by simp [cq, cz, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)])).trans (killingForm_ratCast_eq_zero_on_realSpan p2 z c)⟩
  rw [show v.map (Int.cast : ℤ → ℂ) = (v.map (Int.castRingHom ℝ)).map ofReal from
    Matrix.ext fun i j => (ofReal_intCast _).symm]
  generalize v.map (Int.castRingHom ℝ) = w at k
  refine ⟨fun c => ⟨a, h.2.1, fun z m => ?_⟩, fun c => ?_⟩
  · rw [← (rs U).smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne' : (N : ℝ) ≠ 0), ← mulVec_smul, sub_eq_zero.1 (killingForm_nondegenerate_realSpan h _
      (sub_mem ((rs U).smul_mem _ (ratCast_mem_realSpan_of_mem m)) (k _).1) (k _).2), mulVec_mulVec, ← ((au D).2.2 x a).2.2.1 w c,
      ← mulVec_mulVec]
    exact (k _).1
  have e : w * ad D.L ℝ x = ad D.L ℝ x * w := ext_iff_mulVec.2 fun z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    refine sub_eq_zero.1 (killingForm_nondegenerate_realSpan h _ (sub_mem (k _).1 (bracket_mem_of_mem_realSpan c.2.2 _ (k z).1)) fun u m => ?_)
    rw [← sub_sub_sub_cancel_left _ _ ((N : ℝ) • ad D.L ℝ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_smul,
      ← mulVec_sub, killingForm_invariant, (k z).2 _ (bracket_mem_of_mem_realSpan c.2.2 u m), neg_zero, sub_zero]
  have e1 : Commute (w.map ofReal) (D.aC x) := by
    rw [LieLatticeDatum.aC, ad_cc]
    exact Commute.map e ofRealHom.mapMatrix
  have c1 : Commute _ (D.pm x) := ((e1.smul_right I).sub_right (e1.pow_right 2)).smul_right _
  have c2 : Commute _ (D.pl x) := (((e1.smul_right I).add_right (e1.pow_right 2)).smul_right _).neg_right
  exact ⟨by rw [← c1.eq, mul_assoc, mul_sub, mul_one, (projMinus_projPlus_idempotent a).1, sub_self, mul_zero], by
    rw [mul_assoc, c2.eq, ← mul_assoc, sub_mul, one_mul, (projMinus_projPlus_idempotent a).2, sub_self, zero_mul]⟩
theorem xi_mem_complexSpan_iff (h : D.Nor U y) : Lie.xi D.L y b ∈ cs U ↔ b ∈ rs U := by
  have c : ∀ z ∈ rs U, cc z ∈ cs U := fun z a => mem_cs.2 fun φ =>
    mem_realSpan_iff.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)
  exact ⟨fun a => mem_realSpan_iff.2 fun φ => (congrArg (· ∈ U) (funext fun i => congrArg φ (xi_re₂ b i))).mp
    (mem_cs.1 a (φ ∘ₗ reLm.restrictScalars ℚ)), fun a => add_mem (c b a) ((cs U).smul_mem I (c _ (bracket_mem_of_mem_realSpan h.2.2 b a)))⟩
theorem finrank_slice_of_normalises (h : D.Nor U y) : finrank ℂ (D.slice U y) = D.md U y := by
  have e : (rs U ⊓ D.pp y).map (xiLinearMap D y) = (D.slice U y).restrictScalars ℝ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun b a => ⟨(xi_mem_complexSpan_iff h).2 a.1, _, pm_mulVec_xi_eq_self h.1 a.2⟩) ?_
    rintro ξ ⟨a, η, c⟩
    have k : D.aC y *ᵥ ξ = -I • ξ := by
      rw [← c, mulVecLin_apply, mulVec_mulVec, ← smul_mulVec, LieLatticeDatum.pm, mul_smul_comm, mul_sub, ← pow_succ', LieLatticeDatum.aC,
        cube_c (connectedComponentIn_subset _ _ h.1), mul_smul_comm, ← pow_two]
      congr 1
      match_scalars <;> ring_nf
      simp
      norm_num
    obtain ⟨u, v, rfl⟩ : ∃ u v, ξ = cc u + I • cc v :=
      ⟨fun i => (ξ i).re, fun i => (ξ i).im, funext fun i => Complex.ext (by simp [cc]) (by simp [cc])⟩
    rw [adComplex_mulVec_add_I_smul] at k
    obtain rfl : ad D.L ℝ y *ᵥ u = v := funext fun i => by simpa [cc] using congrArg re (congrFun k i)
    exact ⟨u, ⟨(xi_mem_complexSpan_iff h).1 a, -(ad D.L ℝ y *ᵥ u), funext fun i => by
      simpa [cc, mulVec_neg, neg_eq_iff_eq_neg, -mulVec_mulVec] using congrArg im (congrFun k i)⟩, rfl⟩
  have := (Submodule.equivMapOfInjective (xiLinearMap D y) xi_injective (rs U ⊓ D.pp y)).finrank_eq
  rw [e, finrank_realSpan_inf_cartanComplement h] at this
  exact (Nat.eq_of_mul_eq_mul_left two_pos (this.trans (finrank_real_of_complex (D.slice U y)))).symm

section
open scoped Matrix.Norms.Operator
variable {n : ℕ} {L : LieLat n} {t : ℂ}
theorem analyticAt_inv_mul_mulVec {A B : ℂ → SquareMatrix₁₁ n ℂ} (a : AnalyticAt ℂ A t) (b : AnalyticAt ℂ B t) (h : (A t).det ≠ 0) (v : CoordVector n ℂ) :
    AnalyticAt ℂ (fun s => ((A s)⁻¹ * B s) *ᵥ v) t := by
  obtain ⟨u, e⟩ := (isUnit_iff_isUnit_det _).2 h.isUnit
  simp only [nonsing_inv_eq_ringInverse]
  exact ((LinearMap.applyₗ v ∘ₗ toLin'.toLinearMap).toContinuousLinearMap.analyticAt _).comp
    (((analyticAt_inverse u).comp_of_eq a e.symm).mul b)
theorem analyticAt_inv_mulVec_path (P : SquareMatrix₁₁ n ℂ) (y₀ y b₀ b₁ : CoordVector n ℂ) {c : ℂ → CoordVector n ℂ} {p : ℂ → SquareMatrix₁₁ n ℂ}
    (hc : c = fun s => ((1 - ad L ℂ (b₀ + s • b₁))⁻¹ * (1 + ad L ℂ (b₀ + s • b₁))) *ᵥ y)
    (hp : p = fun s => (2 : ℂ)⁻¹ • (I • ad L ℂ (c s) - ad L ℂ (c s) ^ 2)) (h : (1 - ad L ℂ (b₀ + t • b₁)).det ≠ 0)
    (h' : (p t * P + (1 - p t) * (1 - P)).det ≠ 0) :
    AnalyticAt ℂ (fun s => I • ((p s * P + (1 - p s) * (1 - P))⁻¹ *ᵥ p s *ᵥ y₀)) t := by
  have a : ∀ {c : ℂ → CoordVector n ℂ}, AnalyticAt ℂ c t → AnalyticAt ℂ (fun s => ad L ℂ (c s)) t := fun h =>
    ((adL L ℂ).toContinuousLinearMap.analyticAt _).comp h
  have a1 := a (c := fun s => b₀ + s • b₁) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have a2 := a (c := c) (hc ▸ analyticAt_inv_mul_mulVec (analyticAt_const.sub a1) (analyticAt_const.add a1) h y)
  have a3 : AnalyticAt ℂ p t := hp ▸ ((a2.const_smul (c := I)).sub (a2.pow 2)).const_smul (c := (2 : ℂ)⁻¹)
  simp only [mulVec_mulVec]
  exact (analyticAt_inv_mul_mulVec ((a3.mul analyticAt_const).add ((analyticAt_const.sub a3).mul analyticAt_const)) a3 h'
    y₀).const_smul (c := I)
end

theorem det_ne_zero_and_cayleyTransform_complexify (m : b ∈ Lie.ball D.L y) : (1 - ad D.L ℂ (cc b)).det ≠ 0 ∧
    ((1 - ad D.L ℂ (cc b))⁻¹ * (1 + ad D.L ℂ (cc b))) *ᵥ cc y = cc (Lie.Phi D.L y b) := by
  have u := m.2.det_pos.ne'
  rw [show 1 - ad D.L ℝ b ^ 2 = (1 + ad D.L ℝ b) * (1 - ad D.L ℝ b) by noncomm_ring, det_mul, det_mul] at u
  have e0 : ad D.L ℂ (cc b) = ofRealHom.mapMatrix (ad D.L ℝ b) := ad_cc b
  have e1 := congrArg ofRealHom.mapMatrix (mul_nonsing_inv _ (right_ne_zero_of_mul (right_ne_zero_of_mul u)).isUnit)
  rw [map_mul, map_sub, map_one, ← e0] at e1
  refine ⟨det_ne_zero_of_right_inverse e1, ?_⟩
  rw [inv_eq_right_inv e1, e0, ← map_one ofRealHom.mapMatrix, ← map_add, ← map_mul]
  exact (cc_mul _ _).symm
theorem analyticAt_real_comp_of_differentiableOn {n : ℕ} {φ : CoordVector n ℂ → ℂ} {S} {r : ℂ → CoordVector n ℂ} {t : ℝ} (f : DifferentiableOn ℂ φ S) (a : AnalyticAt ℂ r t)
    (v : ∀ᶠ s in 𝓝 (t : ℂ), r s ∈ S) : AnalyticAt ℝ (fun t : ℝ => φ (r t)) t :=
  (((f.comp (s := {s | r s ∈ S ∧ AnalyticAt ℂ r s}) (fun _ h => h.2.differentiableAt.differentiableWithinAt)
    fun _ h => h.1).analyticAt (v.and a.eventually_analyticAt)).restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt t)
theorem exists_analyticAt_along_line (ch : N.ChartAndRealFlows) {f} (hf : D.Hol f) {b₀ b₁ : CoordVector D.n ℝ} : ∃ g : ℝ → ℂ, ∀ t, b₀ + t • b₁ ∈ Lie.ball D.L y →
    Lie.Phi D.L y (b₀ + t • b₁) ∈ D.X → AnalyticAt ℝ g t ∧ g t = f (Lie.Phi D.L y (b₀ + t • b₁)) := by
  obtain ⟨φ, f1, f2⟩ := hf
  have y0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨c, hc⟩ : ∃ c : ℂ → CoordVector D.n ℂ, c = fun s =>
    ((1 - ad D.L ℂ (cc b₀ + s • cc b₁))⁻¹ * (1 + ad D.L ℂ (cc b₀ + s • cc b₁))) *ᵥ cc y := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℂ → SquareMatrix₁₁ D.n ℂ, p = fun s => (2 : ℂ)⁻¹ • (I • ad D.L ℂ (c s) - ad D.L ℂ (c s) ^ 2) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℂ → CoordVector D.n ℂ, r = fun s =>
    I • ((p s * D.pm D.y₀ + (1 - p s) * (1 - D.pm D.y₀))⁻¹ *ᵥ p s *ᵥ cc D.y₀) := ⟨_, rfl⟩
  refine ⟨fun t => φ (D.pm D.y₀ *ᵥ r t), fun t m x => ?_⟩
  obtain ⟨k1, -, k2, k3⟩ := ((ch D).1 _ y0).2 _ x
  obtain ⟨e0, e1⟩ := det_ne_zero_and_cayleyTransform_complexify m
  rw [show cc (b₀ + t • b₁) = cc b₀ + (t : ℂ) • cc b₁ from funext fun i => by simp [cc]] at e0 e1
  generalize Lie.Phi D.L y (b₀ + t • b₁) = z at *
  have e2 : p t = D.pm z := by simp only [hp, hc, e1, LieLatticeDatum.pm, LieLatticeDatum.aC]
  have e3 : D.pm D.y₀ *ᵥ r t = D.co D.y₀ z := by rw [← k1, hr, LieLatticeDatum.co, ← e2]
  have a := analyticAt_inv_mulVec_path _ (cc D.y₀) _ _ _ hc hp e0 (by rwa [e2])
  rw [← hr] at a
  replace a : AnalyticAt ℂ (fun s => D.pm D.y₀ *ᵥ r s) t :=
    ((D.pm D.y₀).mulVecLin.toContinuousLinearMap.analyticAt _).comp a
  rw [← e3] at k3
  exact ⟨analyticAt_real_comp_of_differentiableOn f1 a ((tendsto_nhdsWithin_iff.2 ⟨a.continuousAt.tendsto, .of_forall fun s => by
    rw [Set.mem_setOf, mulVec_mulVec, (projMinus_projPlus_idempotent y0).1]⟩).eventually_mem (k3 _ self_mem_nhdsWithin)), by rw [f2 _ x, ← e3]⟩

theorem slices_irreducibility_of_domainChartAgreement (hc : Lie.HarishChandraEmbedding) (co : Lie.DomainChartAgreement) (ch : N.ChartAndRealFlows) (au : N.ExponentialAutomorphisms) : F.L5 := by
  intro D U y h
  obtain ⟨k1, k3, -, -, -, -, k2⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h.1)
  obtain ⟨c1, c2, c3⟩ := co D y h.1
  replace k2 := fun b a => (k2 b a).2.2 _ (subalgebra_realSpan h.2.1) (bracket_mem_of_mem_realSpan h.2.2)
  have d : ∀ N v, D.IsProj U N v → D.Den U N := fun N v p => ⟨p.1, fun a => ⟨_, p.2 a⟩⟩
  refine ⟨(exists_isProj_of_normalises h).imp fun N p => p.elim (d N), fun N => ⟨fun p => ?_, fun p => p.elim (d N)⟩,
    (exists_killingForm_orthogonal_decomposition _ (killingForm_nondegenerate_realSpan h) y).imp fun a p => ⟨p.1, mem_realSpan_centraliser.2 fun x m => killingForm_nondegenerate_realSpan h _ ?_ fun z c => ?_⟩, normalises_centraliser h, admissible_mumfordTate h.1,
    fun x a => ?_, finrank_slice_of_normalises h, fun f f' a a' e => by_contra fun k => ?_, fun N v p x => keeps_projector_iff_normalises au h p⟩
  · choose v hv using fun i => p.2 (Pi.single i 1)
    exact ⟨_, isProj_transpose_of_orthogonal p.1 v (by simpa only [cz_pi_single_one] using hv)⟩
  · rw [mulVec_sub, ad_alt]
    exact sub_mem (neg_mem (bracket_mem_of_mem_realSpan h.2.2 x m)) (subalgebra_realSpan h.2.1 x m a p.1)
  · exact (killingForm_invariant _ _ _).trans (neg_eq_zero.2 (p.2 _ (subalgebra_realSpan h.2.1 x m z c)))
  · obtain ⟨b, b1, rfl⟩ := k1.surjOn (c1.ge a)
    rw [(c3 b b1).1]
    exact ⟨fun m => ⟨(xi_mem_complexSpan_iff h).2 ((k2 b b1).1 m.2), _, pm_mulVec_xi_eq_self h.1 (c2.le b1.1)⟩, fun m => ⟨a, (k2 b b1).2 ((xi_mem_complexSpan_iff h).1 m.1)⟩⟩
  push Not at k
  obtain ⟨⟨x, x1, x2⟩, z, z1, z2⟩ := k
  obtain ⟨u, u1, rfl⟩ := k1.surjOn (c1.ge x1.1)
  obtain ⟨v, v1, rfl⟩ := k1.surjOn (c1.ge z1.1)
  obtain ⟨g, g1⟩ := exists_analyticAt_along_line (y := y) (b₀ := u) (b₁ := v - u) ch a
  obtain ⟨g', g2⟩ := exists_analyticAt_along_line (y := y) (b₀ := u) (b₁ := v - u) ch a'
  have m := fun t (i : t ∈ Set.Icc (0 : ℝ) 1) => k3.add_smul_sub_mem u1 v1 i
  replace g1 := fun t i => g1 t (m t i) (c1.le (k1.mapsTo (m t i)))
  replace g2 := fun t i => g2 t (m t i) (c1.le (k1.mapsTo (m t i)))
  refine (AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (fun t i => (g1 t i).1) (fun t i => (g2 t i).1) (fun t i => ?_)
    isPreconnected_Icc).elim (fun k => x2 ?_) fun k => z2 ?_
  · rw [(g1 t i).2, (g2 t i).2]
    exact e _ ⟨c1.le (k1.mapsTo (m t i)), (k2 _ (m t i)).2 (add_mem ((k2 u u1).1 x1.2)
      ((rs U).smul_mem t (sub_mem ((k2 v v1).1 z1.2) ((k2 u u1).1 x1.2))))⟩
  · simpa using (g1 0 (by simp)).2.symm.trans (k 0 (by simp))
  · simpa using (g2 1 (by simp)).2.symm.trans (k 1 (by simp))

end ShimuraZilberPink.L
