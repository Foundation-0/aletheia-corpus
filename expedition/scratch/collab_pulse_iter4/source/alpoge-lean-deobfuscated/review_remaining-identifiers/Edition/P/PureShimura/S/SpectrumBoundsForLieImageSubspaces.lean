/- Reading edition
Bounds spectral cardinalities for images of Galois-type groups in an ℓ-adic extension,
establishing semicontinuity and Galois rigidity of vanishing vectors, then assembles many
hypotheses into the existence of a local setup.
-/

import P.PureShimura.Z.ZariskiClosureTorusConstruction
import P.PureShimura.C.CellProjectionsAndSlTwoFrames
import P.PureShimura.I.IntegralCastsAndPeriodPullback

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix Complex PureShimura2.L PureShimura2.GeometricPointStabilizers PureShimura2.E.Estimates31 PureShimura2.Top.U Module Filter Topology PureShimura2.LinearGroup MvPolynomial
open PureShimura2.E.TorsionApproximation hiding ad_map_ringHom mapMatrix_mulVec
open scoped PureShimura2.E.TorsionApproximation
open E (ComplexSubfield absoluteGaloisGroup FormAlgebra toPadicSquareMatrix UniformResiduesBelowDepth)
open scoped IntermediateField
variable {l : ℕ} [Fact l.Prime] {D : Datum2} {x y : Vec2 D.n ℝ} {k : ComplexSubfield} {S : Scheme2} {C : D.ThetaFamilyData} {U 𝔱 : RationalSubspace D.n} {ε : SquareMatrix D.n (isPrimrecApproximation l)}
  {g : SquareMatrix D.n ℚ_[l]}
omit [Fact l.Prime] in
theorem operatorModel_of_centralizer_fixed (c : D.lieCenter 𝔱 = 𝔱) {z} (u : z ∈ project2 𝔱) : ∀ a ∈ 𝔱, IsKilledByAd D z a := fun a v =>
  mem_realSpan_centralizer_iff.1 (c.symm ▸ cast_mem_realSpan v : countable_algebraicClosure_rat a ∈ project2 (D.lieCenter 𝔱)) z u
omit [Fact l.Prime] in
theorem fixed_point_iff_eq_of_admissible (energyBounds : F.SubvarietyBasicProperties) {δ : SquareMatrix D.n ℚ} (h : D.IsAdmissibleExtension 𝔱 x) (c : D.lieCenter 𝔱 = 𝔱) (f : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) :
    ∀ z ∈ D.X, W.reindexRat δ z = z ↔ z = x := by
  have a : ∀ z, W.reindexRat δ z = z ↔ z ∈ project2 𝔱 := fun z => ⟨fun e => mem_real_span_iff_rho_add_central.2 fun φ => (f _).2 ((functional_comp_realMatrix_mulVec φ δ z).symm.trans
    (congrArg _ e)), fun u => (realSpan_le_iff (W := LinearMap.eqLocus (realMatrix δ).mulVecLin LinearMap.id)).2 (fun b v =>
      (realMatrix_mulVec_cast δ b).trans (congrArg countable_algebraicClosure_rat ((f b).1 v))) u⟩
  have b : ∀ z ∈ project2 𝔱, LinearGroup.RationalSlTwoFrame D 𝔱 0 z := fun z u => ⟨cast_zero4 ▸ zero_mem _, fun c' v _ => operatorModel_of_centralizer_fixed c u c' v⟩
  exact fun z u => (a z).trans ⟨fun v => EffectiveHeightBounds4.frame_point_unique energyBounds (compatible_of_admissible h) ⟨u, sub_mem v h.2.2⟩ (b z v) (b x h.2.2), fun e => e ▸ h.2.2⟩
theorem uniformization_commutes_centralizer (h : CommutesWithGenerators D g) {X} (c : X ∈ adCentralizer D.L (isPrimrecApproximation l)) : g.map (padicAlgebraMap l) * X = X * g.map (padicAlgebraMap l) := commute_of_commute_rational (fun ω w => by
  rw [← map_ratCastMatrix (padicAlgebraMap l), ← Matrix.map_mul, ← Matrix.map_mul]
  exact congrArg (·.map (padicAlgebraMap l)) (h ω (mem_centralizer_iff3.1 w))) c
theorem extended_mem_span_of_mem_span {V : Set (Vec2 D.n ℚ_[l])} {a} (h : a ∈ Submodule.span ℚ_[l] V) : ε *ᵥ (padicAlgebraMap l ∘ a) ∈ matrixImageSpan ε V :=
  (Submodule.span_le (p := ((matrixImageSpan ε V).restrictScalars ℚ_[l]).comap (ε.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
    (Algebra.linearMap ℚ_[l] (isPrimrecApproximation l)).compLeft _))).2 (fun _ => mem_scalarSpan_of_mem) h
omit [Fact l.Prime] in
theorem eq_zero_of_galois_conjugates_killed (a2 : Siegel2.F.GaloisTransitivity) (s : W.isIrreducibleDatum D) {K : Type} [Field K] [CharZero K] {ε : SquareMatrix D.n K} (c : ε ∈ adCentralizer D.L K) (z : ε ≠ 0)
    (σ₀ : ℂ ≃+* K) {v : Vec2 D.n ℂ} (h : ∀ σ : ℂ ≃+* K, ε *ᵥ (σ ∘ v) = 0) : v = 0 := by
  have c' := map_mem_centralizer σ₀.symm.toRingHom c
  let f := (ε.map σ₀.symm).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℂ).compLeft (Fin D.n)
  have q : ∀ x, f (matrixCentralizer x) = ε.map σ₀.symm *ᵥ LT.A.domainActionMatrix x := fun x => congrArg _ (funext fun _ => Rat.cast_intCast _)
  refine LT.A.dual_apply_sum_mul_eval a2 (Θ := ε.map σ₀.symm) (fun a b e => intCastVec_injective (LinearMap.ker_eq_bot (f := f).1 ((s.2 _ fun a b (u : _ *ᵥ padicVal ℂ b = 0) =>
    show _ *ᵥ padicVal ℂ _ = 0 from ?_).resolve_right fun t => z (Matrix.map_injective σ₀.symm.injective ?_))
      ((q a).trans (e.trans (q b).symm)))) v fun σ => ?_
  · rw [← ratCastMatrix_mulVec, ← ad_ratCast_eq_ratCastMatrix_ad]
    exact (mulVec_ad_comm c' _ _).trans ((congrArg _ u).trans (mulVec_zero _))
  · refine (ext_iff_mulVec.2 fun w => ?_).trans (Matrix.map_zero _ (map_zero _)).symm
    exact (mem_of_basis_mem2 (V := LinearMap.ker (ε.map σ₀.symm).mulVecLin) (fun v => t.ge (Submodule.mem_top (x := v))) w).trans (zero_mulVec w).symm
  · have := (mapMatrix_mulVec σ₀.symm.toRingHom _ _).symm.trans (congrArg _ (h (σ.trans σ₀)))
    exact (congrArg _ (funext fun i => (σ₀.symm_apply_apply _).symm)).trans (this.trans (funext fun _ => map_zero _))
variable (ε C k y) in
def CellAssignment : Set (SquareMatrix D.n (isPrimrecApproximation l)) := {s | ∃ g ∈ hImageMem4 l C k y, s = cornerExtend ε (g.map (padicAlgebraMap l))}
theorem hull2 (zariski_closure_is_submonoid : DefiningPrimeExistence) (spectrumCard_bound_of_tangent_limit : SpectrumCardTangentBound) (binaryEncode : SpectrumCardAlgebraic) (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) (ht : SourceHypotheses.UnipotentClosureVanishing S) (h : (S.C D).Support2 k y) (pr : HasExactLevel D ε)
    (coordForm : Top.CoordDual D (D.shiftDerivation (D.partner y))) {m : ℕ} (hm : ∀ s ∈ CellAssignment y k (S.C D) ε, (spectrum (isPrimrecApproximation l) s).ncard ≤ m) :
    ∃ subalg, matrixImageSpan ε (lAdicLieSpan l (S.C D) k y) ≤ subalg ∧ subalg ≤ LinearMap.range ε.mulVecLin ⊓ lieNormalizer D.L (matrixImageSpan ε (lAdicLieSpan l (S.C D) k y)) ∧ Lie.Sub D.L subalg ∧
      (∀ σ : ℂ ≃+* isPrimrecApproximation l, ∃ (s : ℕ) (Z : Fin s → Vec2 D.n ℂ) (b : _), (∀ i, ad D.L ℂ (Z i) ^ 3 = 0) ∧
        b = ε *ᵥ (σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • permutationTags y))) ∧ b ∈ subalg ∧ ad D.L _ b ^ 3 = ad D.L _ b) ∧
      ∀ b ∈ subalg, (spectrum (isPrimrecApproximation l) (ad D.L _ b)).ncard ≤ m := by
  have c := mem_centralizer_iff3.2 pr.2.1
  have i := pr.1
  have cm := fun g (u : g ∈ hImageMem4 l (S.C D) k y) => uniformization_commutes_centralizer (padicGaloisImage_commutes_centralizer eq_zero_of_posDef_conj u) c
  obtain ⟨𝒮, hSSpec⟩ := zariski_closure_is_submonoid (isPrimrecApproximation l) D.n ⟨⟨CellAssignment y k (S.C D) ε, by
    rintro _ _ ⟨g, u, rfl⟩ ⟨g', u', rfl⟩
    exact ⟨_, mul_mem_padicGaloisImage u u', by rw [Matrix.map_mul, cornerExtend_mul i (cm g u)]⟩⟩, 1, one_mem_padicGaloisImage h.1, by
      rw [Matrix.map_one _ (map_zero _) (map_one _), cornerExtend_one]⟩
  replace hSSpec : ∀ g, g ∈ 𝒮 ↔ IsInZariskiClosure (CellAssignment y k (S.C D) ε) g := hSSpec
  let 𝒢 : Submonoid (SquareMatrix D.n (isPrimrecApproximation l)) := ⟨⟨{s | harm D.L s ∧ s * ε = ε * s ∧ s ∈ 𝒮 ∧ ∃ s' ∈ 𝒮, s * s' = 1},
    fun {a b} ⟨a1, a2, a3, a', hMulLeftLe, hMulEqOne5⟩ ⟨b1, b2, first_index_card_le_two_pow_T, b', hbInvMem, hbMulInv⟩ => ⟨a1.mul b1, Commute.mul_left a2 b2, mul_mem a3 first_index_card_le_two_pow_T, _, mul_mem hbInvMem hMulLeftLe,
      by rw [mul_assoc, ← mul_assoc b, hbMulInv, one_mul, hMulEqOne5]⟩⟩, (autSubmonoid D.L).one_mem.2, Commute.one_left ε, one_mem _, 1, one_mem _, mul_one 1⟩
  let T : Set (Vec2 D.n (isPrimrecApproximation l)) := {b | ε *ᵥ b = b ∧ ∃ g : ℕ → _, (∀ j, g j ∈ 𝒢) ∧
    Tendsto (fun j => (padicAlgebraMap l (l ^ (j + 1)))⁻¹ • (g j - 1)) atTop (𝓝 (ad D.L _ b))}
  have hSpanLe : ∀ V : centralizerSet D.n (isPrimrecApproximation l), (∀ s ∈ 𝒢, ∀ v ∈ V, s *ᵥ v ∈ V) → Submodule.span _ T ≤ lieNormalizer D.L V := fun V e =>
    Submodule.span_le.2 fun b ⟨_, g, u, t⟩ => compat_iff.2 fun v w => limit_mulVec_mem_of_scaled_diff t fun j => sub_mem (e _ (u j) v w) w
  have g1 : ∀ g ∈ hImageMem4 l (S.C D) k y, cornerExtend ε (g.map (padicAlgebraMap l)) ∈ 𝒢 := fun g u => by
    obtain ⟨g', u', e⟩ := exists_inv_mem_padicGaloisImage u
    exact ⟨cornerExtend_isAut c i (isAut_map_ringHom (padicAlgebraMap l) (padicGaloisImage_preserves_bracket u)), (cornerExtend_mul_idem i (cm g u)).trans (idem_mul_cornerExtend i).symm, (hSSpec _).2 fun Q q => q _ ⟨g, u, rfl⟩, _,
      (hSSpec _).2 fun Q q => q _ ⟨g', u', rfl⟩, by
        rw [← cornerExtend_mul i (cm g u), ← Matrix.map_mul, mul_eq_one_comm.1 e, Matrix.map_one _ (map_zero _) (map_one _), cornerExtend_one]⟩
  refine ⟨Submodule.span _ T, scalarSpan_le_of_mem (galoisLieAlgebra_le_of_generators (V := ((Submodule.span _ T).restrictScalars ℚ_[l]).comap (ε.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
    (Algebra.linearMap ℚ_[l] (isPrimrecApproximation l)).compLeft _)) fun ω w g u a ⟨e, e0, t⟩ => show ε *ᵥ (padicAlgebraMap l ∘ _) ∈ Submodule.span _ T from ?_),
    le_inf (Submodule.span_le.2 fun b u => ⟨b, u.1⟩) (hSpanLe _ fun s u => ?_), fun a u => compat_iff.1 (hSpanLe _ (fun s u => ?_) u),
    fun σ => ?_, fun b u => ?_⟩
  · obtain ⟨z, q⟩ := idempotent_endo_scalar D.mem c i pr.2.2 (ratCastMatrix_mem_adCentralizer (mem_centralizer_iff3.2 w))
    rw [mapMatrix_mulVec, mulVec_mulVec, show (toPadicSquareMatrix ω).map _ = _ from map_ratCastMatrix _ ω, q, smul_mulVec]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨by rw [mulVec_mulVec, i], fun j => cornerExtend ε ((g ^ (e * l ^ (j + 1))).map (padicAlgebraMap l)),
      fun j => g1 _ (pow_mem (S := (⟨⟨hImageMem4 l (S.C D) k y, mul_mem_padicGaloisImage⟩, one_mem_padicGaloisImage h.1⟩ : Submonoid _)) u _), ?_⟩)
    rw [ad_mulVec_of_mem c, ← ad_map_ringHom]
    refine (tendsto_mul tendsto_const_nhds ((((continuous_id.matrix_map continuous5).tendsto _).comp t).comp (tendsto_add_atTop_nat 1))).congr fun j => ?_
    beta_reduce
    rw [cornerExtend, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg, ← mul_sub_one, ← mul_smul_comm]
    exact congrArg _ (Matrix.ext fun p q => by simp [one_apply, apply_ite (padicAlgebraMap l)])
  · refine show s ∈ E.LevelThreeApproximation.SymplecticGrowth _ _ from ((hSSpec s).1 u.2.2.1).ratio_scalar_descends ?_
    rintro _ ⟨g, u, rfl⟩
    refine fun v m => Submodule.mem_comap.1 (scalarSpan_le_of_mem (N := Submodule.comap (mulVecLin (cornerExtend ε (g.map (padicAlgebraMap l)))) _) (fun a w => ?_) m)
    rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, cornerExtend_mul_idem i (cm g u), ← mulVec_mulVec, ← mapMatrix_mulVec]
    exact mem_scalarSpan_of_mem (galoisLieAlgebra_image_stable eq_zero_of_posDef_conj u a w)
  · obtain ⟨a1, a2, a3, s', hMulLeftLe, hMulEqOne5⟩ := id u
    have hMulComm := mul_eq_one_comm.1 hMulEqOne5
    refine (Submodule.span_le (s := T) (p := Submodule.comap s.mulVecLin (Submodule.span _ T))).2 fun b ⟨e, g, v, t⟩ => Submodule.subset_span ⟨by
      rw [mulVecLin_apply, mulVec_mulVec, ← a2, ← mulVec_mulVec, e], fun j => s * g j * s', fun j => mul_mem (mul_mem u (v j))
        ⟨a1.inv2 hMulEqOne5, by rw [← mul_one (s' * ε), ← hMulEqOne5, ← mul_assoc, mul_assoc s', ← a2, ← mul_assoc, hMulComm, one_mul], hMulLeftLe, s, a3, hMulComm⟩, ?_⟩
    rw [mulVecLin_apply, a1.ad_mulVec_eq_conj hMulEqOne5]
    refine (tendsto_mul (tendsto_mul tendsto_const_nhds t) tendsto_const_nhds).congr fun j => ?_
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, hMulEqOne5]
  · obtain ⟨s, Z, b, hDataZ, e, first_index_card_le_two_pow_T, H⟩ := hStrictAtK ht h σ
    obtain ⟨A, A1, A2⟩ := pieceRange (D.shiftDerivation (D.partner y))
    choose f hf using fun j => mem_of_basis_mem2 (V := gatherAt D.L (hqMem3 (isPrimrecApproximation l) A)) (fun v => span_mem_of_forall (by
      rintro _ ⟨ω, w, a, u, rfl⟩
      rw [← A2 a u, ← ratCastMatrix_mulVec, ← ratCastMatrix_mulVec]
      exact mul_mulVec_mem_orbitSpan (ratCastMatrix_mem_adCentralizer (mem_centralizer_iff3.2 w)) _) v (coordForm.2 trivial)) (Pi.single j 1)
    let F := LinearMap.mulLeft _ ε ∘ₗ (transposeLinearEquiv _ _ (isPrimrecApproximation l) _).toLinearMap ∘ₗ (ofLinearEquiv (isPrimrecApproximation l)).toLinearMap ∘ₗ LinearMap.pi f
    have hF : ∀ g, (∀ X ∈ adCentralizer D.L (isPrimrecApproximation l), g * X = X * g) → F (g * hqMem3 _ A) + (1 - ε) = cornerExtend ε g := fun g q =>
      congrArg (ε * · + (1 - ε)) (Matrix.ext fun p j => (congrFun (hf j g q) p).trans (by simp))
    have hAdCube : ad D.L _ (ε *ᵥ b) ^ 3 = ad D.L _ (ε *ᵥ b) := by
      rw [ad_mulVec_of_mem c, Commute.mul_pow (mem_centralizer_iff3.1 c b), first_index_card_le_two_pow_T, pow_three, i, i]
    have m : ∀ z ≠ 0, segmentProfile (ad D.L _ (ε *ᵥ b)) z ∈ 𝒮 := fun z z0 => (hSSpec _).2 (by
      rw [ad_mulVec_of_mem c, ← cornerExtend_segmentProfile i (mem_centralizer_iff3.1 c b), ← hF _ fun X q => segmentProfile_commute (mem_centralizer_iff3.1 q b).symm]
      exact (H A A1 z z0).map F _ fun _ ⟨g, u, e⟩ => ⟨g, u, e ▸ hF _ fun X => uniformization_commutes_centralizer (padicGaloisImage_commutes_centralizer eq_zero_of_posDef_conj u)⟩)
    exact ⟨s, Z, _, fun i => (hDataZ i).2, congrArg _ e, Submodule.subset_span ⟨by rw [mulVec_mulVec, i], _, fun j => ⟨hasHomogeneousRepresentation_segmentProfile hAdCube (hTLeL j).2,
      segmentProfile_commute (mem_centralizer_iff3.1 c _).symm, m _ (hTLeL j).2, _, m _ (inv_ne_zero (hTLeL j).2), segmentProfile_mul_inv hAdCube (hTLeL j).2⟩, tendsto_segmentProfile_difference _ hTLeL tendsto_prime_pow_image_zero⟩, hAdCube⟩
  · obtain ⟨𝒬, q⟩ := binaryEncode D.n m
    refine spectrumCard_bound_of_tangent_limit _ _ m 𝒢 _ (fun j => (hTLeL j).1) tendsto_prime_pow_image_zero (fun s u => (q _ s).2 fun Q v => ?_) _
      (Submodule.span_mono (Set.image_subset_iff.2 fun _ u => u.2) (Submodule.apply_mem_span_image_of_mem_span (adLinear D.L _) u))
    simp only [aeval_def, eval₂_eq_eval_map] at q ⊢
    exact (hSSpec s).1 u.2.2.1 _ fun a w => (q _ a).1 (hm a w) Q v
theorem exists_nbhd_spectrumCard_le (binaryEncode : SpectrumCardAlgebraic) (g₀ : SquareMatrix D.n ℚ_[l]) : ∃ J, ∀ g : SquareMatrix D.n ℚ_[l], ‖g - g₀‖ ≤ ‖(l : ℚ_[l])‖ ^ J →
    (spectrum (isPrimrecApproximation l) (cornerExtend ε (g₀.map (padicAlgebraMap l)))).ncard ≤ (spectrum (isPrimrecApproximation l) (cornerExtend ε (g.map (padicAlgebraMap l)))).ncard := by
  rcases e : (spectrum (isPrimrecApproximation l) (cornerExtend ε (g₀.map (padicAlgebraMap l)))).ncard with _ | m
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩
  obtain ⟨𝒬, q⟩ := binaryEncode D.n m
  simp only [aeval_def, eval₂_eq_eval_map] at q
  obtain ⟨Q, u⟩ := not_forall.1 ((q _ _).not.1 (m.lt_succ_self.trans_eq e.symm).not_ge)
  obtain ⟨r, p, b⟩ := Metric.isOpen_iff.1 (isOpen_ne_fun ((continuous_eval (map (algebraMap ℤ (isPrimrecApproximation l)) Q)).comp (continuous_pi
    fun i : Fin D.n × Fin D.n => (((continuous_const (y := ε)).matrix_mul (continuous_id.matrix_map continuous5)).add
      (continuous_const (y := 1 - ε))).matrix_elem i.1 i.2)) (continuous_const (y := 0))) g₀ (Classical.not_imp.1 u).2
  obtain ⟨J, j⟩ := (eventually_norm_pow_mul_lt (l := l) 1 p).exists
  exact ⟨J, fun g d => not_le.1 fun w => b (mem_ball_iff_norm.2 (d.trans_lt (mul_one (‖(l : ℚ_[l])‖ ^ J) ▸ j)))
    ((q _ _).1 w Q (Classical.not_imp.1 u).1)⟩
theorem spectrumCard_le_of_fixed_vector (c : ε ∈ adCentralizer D.L (isPrimrecApproximation l)) (i : ε * ε = ε) {a v} (m : g ∈ Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] a}) (z : v ≠ 0)
    (e : g *ᵥ v = v) (e' : ad D.L ℚ_[l] a *ᵥ v = 0) :
    (spectrum (isPrimrecApproximation l) (cornerExtend ε (g.map (padicAlgebraMap l)))).ncard ≤ (spectrum (isPrimrecApproximation l) (ad D.L _ (ε *ᵥ (padicAlgebraMap l ∘ a)))).ncard := by
  obtain ⟨P, t, e1, e2⟩ : ∃ (P : Polynomial (isPrimrecApproximation l)) (t : ℚ_[l]), g *ᵥ v = t • v ∧
      ε * g.map (padicAlgebraMap l) + padicAlgebraMap l t • (1 - ε) = Polynomial.aeval (ε * ad D.L _ (padicAlgebraMap l ∘ a)) P ∧ g.map (padicAlgebraMap l) * ε = ε * g.map (padicAlgebraMap l) := by
    clear e
    induction m using Algebra.adjoin_induction with
    | mem g m => exact ⟨.X, 0, by rw [m, e', zero_smul], by rw [m, ad_map_ringHom, map_zero, zero_smul, add_zero, Polynomial.aeval_X],
        by rw [m, ad_map_ringHom, mem_centralizer_iff3.1 c]⟩
    | algebraMap t =>
      have : (algebraMap ℚ_[l] (SquareMatrix D.n ℚ_[l]) t).map (padicAlgebraMap l) = padicAlgebraMap l t • 1 := Matrix.ext fun p q => by
        rw [map_apply, algebraMap_matrix_apply, Matrix.smul_apply, one_apply]
        split_ifs
        exacts [(mul_one _).symm, (map_zero _).trans (mul_zero _).symm]
      exact ⟨Polynomial.C (padicAlgebraMap l t), t, by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec], by
        rw [this, Polynomial.aeval_C, mul_smul_comm, ← smul_add, mul_one, add_sub_cancel, Algebra.algebraMap_eq_smul_one (padicAlgebraMap l t)],
        by rw [this, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]⟩
    | add a b _ _ p q =>
      obtain ⟨P, t, p1, p2, hStep16⟩ := p
      obtain ⟨Q, s, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := q
      rw [Matrix.map_add _ (map_add _)]
      exact ⟨P + Q, t + s, by rw [add_mulVec, p1, cartanForm_map_one, add_smul], by rw [map_add, map_add, ← p2, ← complement_mul_add, mul_add, add_smul]; abel,
        by rw [add_mul, mul_add, hStep16, theta_structure_properties]⟩
    | mul a b _ _ p q =>
      obtain ⟨P, t, p1, p2, hStep16⟩ := p
      obtain ⟨Q, s, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := q
      have h : ε * a.map (padicAlgebraMap l) * ε = ε * a.map (padicAlgebraMap l) := by rw [mul_assoc, hStep16, ← mul_assoc, i]
      rw [Matrix.map_mul]
      refine ⟨P * Q, t * s, by rw [← mulVec_mulVec, cartanForm_map_one, mulVec_smul, p1, smul_smul, mul_comm], ?_, Commute.mul_left hStep16 theta_structure_properties⟩
      rw [map_mul, map_mul, ← p2, ← complement_mul_add]
      simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, h, i, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
      module
  obtain rfl : t = 1 := smul_left_injective _ z (e1.symm.trans (e.trans (one_smul _ v).symm))
  haveI : Nonempty (Fin D.n) := ⟨(Function.ne_iff.1 z).choose⟩
  rw [map_one, one_smul] at e2
  rw [cornerExtend, e2.1, ad_mulVec_of_mem c, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional _ _)]
  exact Set.ncard_image_le (finite_spectrum _)

theorem main_of_components4 (a2 : Siegel2.F.GaloisTransitivity) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) (zariski_closure_is_submonoid : DefiningPrimeExistence) (spectrumCard_bound_of_tangent_limit : SpectrumCardTangentBound) (binaryEncode : SpectrumCardAlgebraic) (size2 : LogarithmExistence)
    (compatibleVectors : ExistsTrivializingField) (fr : ReductionPlaceStatement) (hUniformPrime : SourceHypotheses.uniformPrimeForSubspacePoints) (hIgnore : PadicFrobeniusLift.uniformAuxiliaryPrimeGenerators S) (ht : SourceHypotheses.UnipotentClosureVanishing S) (hExists22 : E.unipotentGrowth S) (iso : LinearDescentOfTrivialTorsionFiber S) : LocalSetupExists S := by
  intro D U₀ y k l _ ε selectionMatrix cr mt generators hGenSpec pr targetSpace
  have c := mem_centralizer_iff3.2 pr.2.1
  have hlPrime : l.Prime := Fact.out
  obtain ⟨r₀, _, r2, hR0Spec⟩ := hUniformPrime D U₀ selectionMatrix
  obtain ⟨c₀, c', ζ, -, az, H⟩ := hIgnore D (let ⟨_, E, p, a, _⟩ := selectionMatrix; ⟨E, p, a⟩) r₀ r2
  have := hGenSpec.2.1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  obtain ⟨k₁, hk1Field, hk1Spec, n1⟩ := compatibleVectors D _ (k ⊔ ℚ⟮ζ⟯) y (r₀ * l ^ 2) (supported_on_mono hGenSpec le_sup_left inferInstance) (Nat.mul_pos (by omega) (integerLogHeight 2))
  obtain ⟨g₀, ⟨u₀, ⟨σ₀, f₀, m₀⟩, t₀⟩, e₀⟩ := Nat.sSup_mem (s := (fun g => (spectrum (isPrimrecApproximation l) (cornerExtend ε (g.map (padicAlgebraMap l)))).ncard) '' hImageMem4 l (S.C D) k₁ y)
    ⟨_, 1, one_mem_padicGaloisImage hGenSpec.1, rfl⟩ ⟨D.n, fun _ ⟨_, _, e⟩ => e ▸ ncard_spectrum_le _⟩
  obtain ⟨subalg, h1, h2, h3, h4, h5⟩ := hull2 zariski_closure_is_submonoid spectrumCard_bound_of_tangent_limit binaryEncode eq_zero_of_posDef_conj ht hk1Spec pr (by rw [mt, ((minLie D U₀ y).2 generators.1.1).2.1]; exact selectionMatrix.1)
    fun _ ⟨g, u, e⟩ => e₀.ge.trans' (le_csSup ⟨D.n, fun _ ⟨_, _, e⟩ => e ▸ ncard_spectrum_le _⟩ ⟨g, u, congrArg (fun s => (spectrum (isPrimrecApproximation l) s).ncard) e.symm⟩)
  obtain ⟨J, hJSpec⟩ := exists_nbhd_spectrumCard_le (ε := ε) binaryEncode g₀
  obtain ⟨k₂, hk2Field, hk2Spec, hk2Bound⟩ := compatibleVectors D _ k₁ y (l ^ J) hk1Spec (integerLogHeight J)
  obtain ⟨η, hη⟩ := exists_integralSize hk1Spec
  obtain ⟨r, hrPos, -, hg⟩ := (hExists22 D).choose_spec y k₁ η hk1Spec hη
  obtain ⟨p, v, cp, pd, hFrameSpec⟩ := fr k₂ σ₀ (r * (c'.factorial * (15 * l))) hk2Spec.2.1 (by have := hlPrime.pos; positivity)
  rw [v.hp.1.dvd_mul, v.hp.1.dvd_mul, not_or, not_or, v.hp.1.dvd_factorial, ← v.hp.1.coprime_iff_not_dvd (n := 15 * l)] at pd
  have fv1 : ∀ a ∈ k₁, v.σ a = a := fun a u => (hFrameSpec a (hk2Field u)).trans (f₀ a u)
  obtain ⟨γ, mγ⟩ := (zilber_pink_of_orthogonal_to_both D _ k₁ y hk1Spec).2.1 v.σ fv1
  obtain ⟨g, tg⟩ := exists_padic_limit_of_galois_action (l := l) mγ
  have gg : g ∈ hImageMem4 l (S.C D) k₁ y := ⟨γ, ⟨_, fv1, mγ⟩, tg⟩
  have hWfComponent := ((S.C D).wf _ _ _ _ mγ).2.2.2.1
  obtain ⟨E, e, x, w, 𝔱, δ₀, δ, L, -⟩ := H p v y γ cp (hR0Spec y hGenSpec.1 (mt ▸ (admissible_minimal_subspace hGenSpec.1).2.2)) (sameValueAt_trans (hWfComponent _ _ (Nat.mul_pos (by omega)
    (integerLogHeight 2)) (dvd_mul_right _ _)) (sameValueAt_of_dvd (dvd_mul_right _ _) (n1 γ ⟨_, fv1, mγ⟩))) (not_le.1 pd.2.1)
    (fv1 ζ (hk1Field (le_sup_right (a := k) (IntermediateField.mem_adjoin_simple_self ℚ ζ)))) (hg p v pd.1 fv1) mγ
  have hTorusFixed : D.lieCenter 𝔱 = 𝔱 := Submodule.ext fun b => mem_centralizer_iff2.trans (L.tor.2.1 b).symm
  have lv : ∀ i, Transfer4.logT p (15 ^ 3 * l ^ i) := fun i => ⟨Nat.mul_pos (by norm_num) (integerLogHeight i), Dvd.dvd.mul_right (by decide) _,
    Nat.Coprime.mul_left (pd.2.2.coprime_mul_right_right.symm.pow_left 3) (pd.2.2.coprime_mul_left_right.symm.pow_left i)⟩
  have hChainSteps : ∀ j, w (15 ^ 3 * l ^ j) ∈ D.level2 3 ∧ sameValueAt (l ^ j) (w (15 ^ 3 * l ^ j)).1 (w (15 ^ 3 * l ^ (j + 1))).1 := fun j =>
    ⟨(L.action_entry_compatible _ (lv j)).1, sameValueAt_of_dvd (dvd_mul_left _ _) ((L.action_entry_compatible _ (lv j)).2 _ (lv _) (mul_dvd_mul_left _ (pow_dvd_pow l j.le_succ)))⟩
  obtain ⟨W, hWLimit⟩ := exists_limit_of_successive_congr (l := l) fun j => (hChainSteps j).2
  have hLimitSpec := (integralAut_of_congruence_limit hChainSteps hWLimit).1
  obtain ⟨hSpecLeft, hSpecMid, hSpecRight⟩ := isAutomorphismMatrix_inv hLimitSpec
  obtain ⟨N, -, hRegN⟩ := L.reg.2
  obtain ⟨k₃, hk3Spec, -⟩ := (iso D cr).choose_spec x δ₀ N L.reg.1 hRegN L.tor.1.1 (fixed_point_iff_eq_of_admissible energyBounds L.tor.1 hTorusFixed L.tor.2.2)
  have := hk1Spec.2.1
  have := hk3Spec.2.1
  have le : ∀ k' : ComplexSubfield, FiniteDimensional ℚ k' → lAdicLieSpan l (S.C D) k' y = lAdicLieSpan l (S.C D) k y := fun k' f =>
    (galoisLieAlgebra_mono_of_finite_ext size2 hGenSpec.2.1).antisymm (galoisLieAlgebra_mono_of_finite_ext size2 f)
  rw [le k₁ hk1Spec.2.1] at h1 h2
  obtain ⟨⟨a, la⟩, lq⟩ := size2 _ D.L l g ⟨_, D.mem⟩ (padicGaloisImage_integral_automorphism gg)
  have fx : ∀ t ∈ 𝔱, g *ᵥ W *ᵥ indexMap2 t = W *ᵥ indexMap2 t := fun t u => (mulVec_mulVec _ _ _).trans (HasAdicLimit.on (HasAdicLimit.mul tg hWLimit) hWLimit (fun A q j i => by
    have := dvd_add (dvd_mulVec_sub (hWfComponent _ _ (lv j).1 (dvd_mul_left _ _)) ((w (15 ^ 3 * l ^ j)).1 *ᵥ A) i)
      ((Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans (L.fix _ (lv j) A q i))
    rwa [← Pi.add_apply, sub_add_sub_cancel, mulVec_mulVec] at this) u)
  obtain ⟨t, u, t0⟩ := (Submodule.ne_bot_iff 𝔱).1 fun z => generators.1.2 (eq_bot_iff.2 fun b _ => z.le ((L.tor.2.1 b).2 fun a u => by
    rw [(Submodule.mem_bot ℚ).1 (z.le u), ad_zero, zero_mulVec]))
  have hSpectrumCardLe : ∀ b ∈ subalg, (spectrum (isPrimrecApproximation l) (ad D.L _ b)).ncard ≤ (spectrum (isPrimrecApproximation l) (ad D.L _ (ε *ᵥ (padicAlgebraMap l ∘ a)))).ncard := fun b q => by
    obtain ⟨u', m', e'⟩ := (S.C D).inv _ _ _ _ m₀
    obtain ⟨g', t'⟩ := exists_padic_limit_of_galois_action (l := l) m'
    have i' := mul_eq_one_comm.1 (((HasAdicLimit.mul t' t₀).eq (.const 1) fun j => e' _ (integerLogHeight j)).trans castLinearMap_one)
    refine ((h5 b q).trans (hJSpec g ?_)).trans (spectrumCard_le_of_fixed_vector c pr.1 ((lq a la).2.2 (formAlgebra_of_norm_le (j := 0) (padicGaloisImage_close_to_one (fun u q =>
      ⟨_, Nat.mul_pos (by omega) (integerLogHeight 2), dvd_mul_left _ _, n1 u q⟩) gg))) (fun z => t0 (funext fun i => Rat.cast_eq_zero.1
        (congrFun (show indexMap2 (l := l) t = 0 by rw [← one_mulVec (indexMap2 t), ← hSpecMid, ← mulVec_mulVec, z, mulVec_zero]) i))) (fx t u)
          (ad_mulVec_eq_zero_of_fixed3 la (fx t u)))
    rw [show g - g₀ = g₀ * (g' * g - 1) by rw [mul_sub, ← mul_assoc, i', one_mul, mul_one]]
    exact (norm_mul_le_of_norm_le_one ((matrix_norm_le_iff zero_le_one).2 (HasAdicLimit.rowSchedule t₀)) _).trans ((matrix_norm_le_iff (by positivity)).2 (padicGaloisImage_close_to_one (fun u q => ⟨_, integerLogHeight J, dvd_rfl, hk2Bound u q⟩)
      ⟨_, ⟨v.σ.trans σ₀.symm, fun z q => σ₀.symm_apply_eq.2 (hFrameSpec z q), (S.C D).mul _ _ _ _ _ _ _ mγ m'⟩, HasAdicLimit.mul t' tg⟩))
  have a0 : ε *ᵥ (padicAlgebraMap l ∘ a) ∈ targetSpace := mem_scalarSpan_of_mem (le k₁ hk1Spec.2.1 ▸ lie_mem' gg la)
  refine ⟨k₁ ⊔ k₃, p, v, E, x, fun j => w (15 ^ 3 * l ^ j), 𝔱, W, subalg, _, ⟨a0, ?_⟩, ⟨⟨selectionMatrix, cr, mt, generators, pd.2.2⟩,
    ⟨supported_on_mono hk1Spec le_sup_left inferInstance, supported_on_mono hk3Spec le_sup_right inferInstance, L.tor.1, hTorusFixed⟩, fun j => ⟨(hChainSteps j).1, (hChainSteps j).2, by
      rw [mul_pow, ← pow_mul, mul_comm j]; exact (L.step _ (lv _)).2⟩, hWLimit.congr fun _ => (ratCast_intMap_eq_padicCast _).symm⟩, le _ inferInstance,
    fun z => ?_, h1, h2, h3, fun σ => let ⟨s, Z, _, a, b, c, _⟩ := h4 σ; ⟨s, Z, a, b ▸ c⟩, hSpectrumCardLe⟩
  · have := mem_span_centralizer_of_ad_zero (U := 𝔱) (y := W⁻¹ *ᵥ a) fun t u => by
      rw [← one_mulVec (padicVal _ t), ← hSpecMid, ← mulVec_mulVec, ← harm.monoElt hSpecRight.2, ad_mul_vec_antisymm, show _ *ᵥ W *ᵥ padicVal _ t = 0 from ad_mulVec_eq_zero_of_fixed3 la (fx t u),
        neg_zero, mulVec_zero]
    rw [← one_mulVec a, ← hSpecLeft, ← mulVec_mulVec]
    rw [hTorusFixed] at this
    generalize W⁻¹ *ᵥ a = b at this
    exact extended_mem_span_of_mem_span (Submodule.apply_mem_span_image_of_mem_span W.mulVecLin this)
  · rw [(Submodule.mem_bot _).1 (z.le a0), ad_zero] at hSpectrumCardLe
    haveI : Nonempty (Fin D.n) := ⟨(Function.ne_iff.1 t0).choose⟩
    rw [spectrum.zero_eq, Set.ncard_singleton] at hSpectrumCardLe
    have hCompat := eq_zero_of_galois_conjugates_killed a2 (isIrreducibleDatum_of_adicLift cr) c (fun z => pr.2.2.1.1 (by simp [z])) (PureShimura2.E.CompletionExtension.nonempty_ringEquiv_complex l).some (v := -I • permutationTags y) fun σ => by
      obtain ⟨s, Z, b, hDataZ, e, m, first_index_card_le_two_pow_T⟩ := h4 σ
      have hbZero : b = 0 := by_contra fun z => by
        have u : ∀ t : isPrimrecApproximation l, t ≠ 0 → IsUnit (algebraMap _ _ t - ad D.L _ b) := fun t t0 => by_contra fun q => t0
          ((Set.ncard_le_one (finite_spectrum _)).1 (hSpectrumCardLe b m) t q 0 (spectrum.zero_mem _ fun q => z
            ((mulVec_injective_iff_isUnit.2 q) ((ad_mulVec_self b).trans (mulVec_zero _).symm))))
        refine z (eq_zero_of_ad_eq_zero D.mem (((u 1 one_ne_zero).mul (u (-1) (by simp))).mul_right_eq_zero.1 ?_))
        rw [map_neg, map_one, ← sub_eq_zero.2 first_index_card_le_two_pow_T]
        noncomm_ring
      have q := prod_unipotent_mem hDataZ (P := autSubmonoid D.L ⊓ Submonoid.centralizer (adCentralizer D.L ℂ)) fun i a => ⟨a, fun X q => ((Commute.one_right X).add_right
        (mem_centralizer_iff3.1 q (Z i))).add_right ((Commute.pow_right (mem_centralizer_iff3.1 q (Z i)) 2).smul_right _)⟩
      have complement_mul_add := congrArg (·.map σ.toRingHom) (q.2 _ (map_mem_centralizer σ.symm.toRingHom c))
      simp only [Matrix.map_mul] at complement_mul_add
      rw [show (ε.map σ.symm.toRingHom).map σ.toRingHom = ε from Matrix.ext fun _ _ => σ.apply_symm_apply _] at complement_mul_add
      refine mulVec_injective_iff_isUnit.2 (isAutomorphismMatrix_map σ.toRingHom q.1).1 ?_
      rw [mulVec_zero, mulVec_mulVec, ← complement_mul_add, ← mulVec_mulVec, ← hbZero, e]
      exact congrArg _ (mapMatrix_mulVec σ.toRingHom _ _).symm
    refine generators.1.2 (mt ▸ le_bot_iff.1 (sInf_le ⟨(PrimeFiltrationFamily.bot_compatible hGenSpec.1).2.1, ?_⟩))
    rw [show y = 0 from funext fun i => by simpa [permutationTags] using congrFun hCompat i]
    exact zero_mem _
end PureShimura2.E7
