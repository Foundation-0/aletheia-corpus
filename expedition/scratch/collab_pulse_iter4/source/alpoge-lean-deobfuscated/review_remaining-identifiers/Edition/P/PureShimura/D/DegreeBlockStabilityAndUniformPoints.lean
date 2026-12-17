/- Reading edition
Proves stabilizer fixed points are algebraic over generators, that degree blocks are
closed under brackets and centralizer action, and that level coordinates land in uniform
sample points, assembling these into a scheme-level statement.
-/

import P.PureShimura.F.FixedVectorsAndCommutatorBlocks
import P.PureShimura.G.GaloisFixingSubgroupsAndLevels

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix Complex PureShimura2.L PureShimura2.LT PureShimura2.GeometricPointStabilizers PureShimura2.E PureShimura2.E.Estimates31 PureShimura2.Top.U Module PureShimura2.LinearGroup PureShimura2.GeometricPointStabilizers.R
open SubdataAndModularForms (hMem8)
open NormedSpace (exp)
variable {S : Scheme2} {D : Datum2} {k : ComplexSubfield} {y : Vec2 D.n ℝ} {U V W : RationalSubspace D.n} {e : SquareMatrix D.n ℂ}
theorem stabilizer_fixed_of_congruence_lift (c2 : F.hTwoLeC) (m0 : FrobeniusNorm) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) : ExistsTrivializingField := fun D C k y M h p => by
  obtain ⟨k₂, f, q⟩ := R.exists_finite_valuation_conditions canonical_heights_holds3 c2 m0 zilber_pink_of_orthogonal_to_both h (Nat.mul_pos three_pos p) (dvd_mul_right 3 M)
  have := h.2.1
  exact ⟨k ⊔ k₂, le_sup_left, E7.supported_on_mono h le_sup_left inferInstance, fun u ⟨σ, a, b⟩ => sameValueAt_trans ((C.wf _ _ _ _ b).2.2.2.1 _ _
    (Nat.mul_pos three_pos p) (dvd_mul_left M 3)) (sameValueAt_of_dvd (dvd_mul_left M 3) (q σ (mem_fixing_subgroup_iff2.2 fun z w => a z (le_sup_right (a := k) w)) u b))⟩
theorem pull {K : Type} [Field K] (f : ℂ →+* K) (N : centralizerSet D.n K) : ∃ M : centralizerSet D.n ℂ, ∀ v, v ∈ M ↔ f ∘ v ∈ N :=
  ⟨N.comap (⟨⟨(f ∘ ·), fun _ _ => funext fun _ => map_add f _ _⟩, fun _ _ => funext fun _ => map_mul f _ _⟩ : Vec2 D.n ℂ →ₛₗ[f] Vec2 D.n K),
    fun _ => .rfl⟩
theorem bracket_mem2 (h : ∀ a ∈ V, ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ W) : ∀ a ∈ degreeBlock (toFamily2 D V), ∀ b ∈ degreeBlock (toFamily2 D U), monoElt D.L a b ∈ degreeBlock (toFamily2 D W) :=
  bracket_mem_complexSpan fun a u b v => by
    rw [ad_mul_vec_antisymm]
    exact neg_mem (ad_maps_commutantSpan (fun a u => by rw [ad_mul_vec_antisymm]; exact neg_mem (ad_maps_commutantSpan (fun b v => le_commutantSpan (h a u b v)) b v)) a u)
theorem centralizer_preserves_degreeBlock {X : SquareMatrix D.n ℂ} (c : X ∈ adCentralizer D.L ℂ) : ∀ a ∈ degreeBlock (toFamily2 D U), X *ᵥ a ∈ degreeBlock (toFamily2 D U) := endo_preserves_of_rat_generators (fun _ w => complex_commutant_preserves_span w) c
theorem exists_fixed_nonzero (ty : TorusDecompositionFacts) (main_statement_of_component_inputs : BoundedDiagonalTorsion) (ex : IsMinimalFlat D U y) (s : hasBoundedSpanningSet D.L (degreeBlock (toFamily2 D U))) (h : RestIndex D.L (degreeBlock (toFamily2 D U)) e) {M : centralizerSet D.n ℂ}
    (n : ∀ a ∈ M, ∀ b ∈ degreeBlock (toFamily2 D U), monoElt D.L a b ∈ degreeBlock (toFamily2 D U)) (o : ∀ b, e *ᵥ b ∈ M.map e.mulVecLin)
    (c : ∀ X ∈ adCentralizer D.L ℂ, ∀ a ∈ M, X *ᵥ a ∈ M) (t : ∀ σ : ℂ ≃+* ℂ, ∃ g ∈ Algebra.adjoin ℂ (ad D.L ℂ '' (degreeBlock (D.partner y) : Set _)),
      Lie.isAutomorphismMatrix D.L g ∧ ∀ a ∈ M, monoElt D.L (σ ∘ (g *ᵥ (-I • permutationTags y))) a ∈ M) : ∃ x ∈ M, e *ᵥ x = x ∧ x ≠ 0 := by
  obtain ⟨hComponent, ty⟩ := ty D U y ex
  obtain ⟨V, x, 𝔱, v1, v2, v3, hInitialBound, hValBound, v6⟩ := main_statement_of_component_inputs D _ y (commutantSpan_preserves_admissible ex.1.1) hComponent
  obtain ⟨-, ε, σ, _, ν, i, -, hEntry, -, rfl, -, -, -, -, d, -⟩ := ty e V x 𝔱 (localRelation_iff_minimalProjector.2 h) v1 v2 v3 hInitialBound hValBound v6
  replace hEntry : ε ∈ adCentralizer D.L ℂ := (Submodule.span_le (p := Subalgebra.toSubmodule (adCentralizer D.L ℂ))).2
    (Set.image_subset_iff.2 fun _ w => ratCastMatrix_mem_adCentralizer (mem_centralizer_iff3.2 w)) hEntry
  obtain ⟨g, g1, g2, hGProp2⟩ := t σ
  obtain ⟨Y, hYFirst, hYSecond⟩ := (DomainOrbitGeometry.orbit_eq_exp_image D V y (compatible_of_admissible v1) x).1 v3
  obtain ⟨G, hGInLie, cg, hGProp⟩ : ∃ G, Lie.isAutomorphismMatrix D.L G ∧ (∀ X ∈ ({e, ε} : Set _), ∀ v, G *ᵥ X *ᵥ v = X *ᵥ G *ᵥ v) ∧
      G *ᵥ (σ ∘ (-I • permutationTags x)) = σ ∘ (g *ᵥ (-I • permutationTags y)) := by
    have hInvComm := mul_eq_one_comm.1 (exp_mul_exp_neg (ad D.L ℝ Y))
    rw [← ad_neg] at hInvComm
    refine ⟨(g * (exp (ad D.L ℝ (-Y))).map ofReal).map σ, isAutomorphismMatrix_map σ.toRingHom ((autSubmonoid D.L).mul_mem g2 (isAutomorphismMatrix_map ofRealHom
      ⟨.of_mul_eq_one _ hInvComm, exp_ad_intertwines_ad _⟩)), fun X u => forall_of_forall_conj σ fun v => ?_, by
        rw [← map_mulVec2, ← mulVec_mulVec, mulVec_smul _ _ (permutationTags x), ← complexify_mulVec2, hYSecond, mulVec_mulVec y, hInvComm, one_mulVec]⟩
    have q : ∀ a ∈ degreeBlock V, Commute (X.map σ.symm) (ad D.L ℂ a) := fun a w => by
      rcases u with rfl | rfl
      · exact ext_iff_mulVec.2 fun z => (mulVec_mulVec _ _ _).symm.trans (((h.map σ.symm fun τ _ => ringEquiv_mem_complexSpan τ).mul_eq_smul_one_of_reverse s
          (bracket_mem_complexSpan v2 a w) z).trans (mulVec_mulVec _ _ _))
      · exact mem_centralizer_iff3.1 (map_mem_centralizer σ.symm.toRingHom hEntry) a
    have r := (Algebra.commute_of_mem_adjoin_of_forall_mem_commute g1 fun _ ⟨a, w, z⟩ => z ▸ q a (degreeBlock_mono2 (partner_le2 v1) w)).mul_right
      (exists_pow_commutator_expansion (ad_complexify (L := D.L) (-Y) ▸ (q _ (complexify_mem_iff_mem_real (neg_mem hYFirst))).eq))
    rw [show X = (X.map σ.symm).map σ from Matrix.ext fun _ _ => (σ.apply_symm_apply _).symm, ← map_mulVec2, ← map_mulVec2, ← map_mulVec2, ← map_mulVec2,
      mulVec_mulVec, ← r.eq, mulVec_mulVec]
  have hInj := mulVec_injective_iff_isUnit.2 hGInLie.1
  have ce := cg e (.inl rfl)
  obtain ⟨m1, hMSecond⟩ := third_joint_of_generation_and_bounds hInitialBound.1 hInitialBound.2.2 σ
  generalize σ ∘ (-I • permutationTags x) = μ at d hGProp m1 hMSecond
  have ii : ∀ v, ε *ᵥ ε *ᵥ v = ε *ᵥ v := fun v => by rw [mulVec_mulVec, i]
  refine (exists_fixed_vector_of_rank_gap (W := M.comap G.mulVecLin) (fun v => ?_) (h.mul_eq_smul_one_of_reverse s fun b u => ?_) (fun v u => ?_) (fun v u => ?_) (fun b => ?_) d).elim
    fun x ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux, hNonzero⟩ => ⟨G *ᵥ x, x1, (ce x).symm.trans (congrArg _ scaled_C_zero_add_beta_le_C_zero_aux), fun z => hNonzero (hInj (z.trans (mulVec_zero G).symm))⟩
  · simp only [ad_mulVec_of_mem hEntry, ← mulVec_mulVec, ← mulVec_ad_comm hEntry, ii]
    exact congrArg _ (hMSecond v)
  · rw [monoElt, ad_mulVec_of_mem hEntry, ← mulVec_mulVec]
    exact centralizer_preserves_degreeBlock hEntry _ (bracket_mem_complexSpan v2 μ (degreeBlock_mono2 v6 m1) b u)
  · rw [Submodule.mem_comap, mulVecLin_apply, harm.monoElt hGInLie.2, cg ε (.inr rfl), hGProp, ad_mulVec_of_mem hEntry, ← mulVec_mulVec]
    exact c ε hEntry _ (hGProp2 _ u)
  · refine (Submodule.mem_iInf _).2 fun a => (Submodule.mem_iInf _).2 fun w => hInj (show G *ᵥ ad D.L ℂ a *ᵥ _ = G *ᵥ 0 from ?_)
    rw [harm.monoElt hGInLie.2, ad_mul_vec_antisymm, mulVec_sub, ce, ad_sub, sub_mulVec, mulVec_zero, neg_eq_zero, sub_eq_zero]
    exact h.act2 s (n _ u) ((ce a).symm.trans (congrArg _ ((mem_range_idempotent_iff h.id).1 w)))
  · obtain ⟨a, u, r⟩ := o (G *ᵥ b)
    have q : G *ᵥ G⁻¹ *ᵥ a = a := by rw [mulVec_mulVec, (isAutomorphismMatrix_inv hGInLie).1, one_mulVec]
    exact ⟨G⁻¹ *ᵥ a, Submodule.mem_comap.2 (Set.mem_of_eq_of_mem q u), hInj ((ce _).trans (((congrArg _ q).trans r).trans (ce b).symm))⟩
set_option maxHeartbeats 800000 in
theorem coord_mem_uniform_points (minLie : F.MinimalLieDomainProperties) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) (hGaloisTransport2 : GaloisTransportOfHomomorphisms) (t1 : StabilizerFixesCentralizerModLevel) (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (main_statement_of_component_inputs : BoundedDiagonalTorsion) (X : GeometricPointStabilizers.Ext S) (ty : TorusDecompositionFacts) (size2 : LogarithmExistence)
    (hModLoc : PrimitiveProjectionPairStatement) (shifted_power_root_bound : LieSpanFullOrReducible S) (hSupported13 : (S.C D).Support2 k y) (ex : IsMinimalFlat D U y) (minorDet3 : IsMinimalFlat2 D y U) (l : ℕ) [Fact l.Prime] :
    ∀ x ∈ U, padicVal ℚ_[l] x ∈ lAdicLieSpan l (S.C D) k y := by
  obtain ⟨D₁, φ, hHeight, hWBound, H⟩ := exists_lift_embedding (l := l) on hGaloisTransport2 zilber_pink_of_orthogonal_to_both hModLoc shifted_power_root_bound X size2 ex minorDet3 hSupported13
  obtain ⟨σ₀⟩ := CompletionExtension.nonempty_ringEquiv_complex l
  obtain ⟨𝔏, hInterpCriterion⟩ := pull σ₀.toRingHom (hIgnore l k y (S.C D))
  obtain ⟨κ, hκ⟩ : ∃ κ : ℚ_[l] →+* ℂ, ∀ a : Vec2 D.n ℚ_[l], σ₀.toRingHom ∘ κ ∘ a = padicAlgebraMap l ∘ a :=
    ⟨σ₀.symm.toRingHom.comp (padicAlgebraMap l), fun a => funext fun _ => σ₀.apply_symm_apply _⟩
  have s := semisimple_commutantSpan minLie ex.1
  have am := admissible_minimal_subspace hSupported13.1
  have lb : ∀ a ∈ 𝔏, ∀ b ∈ 𝔏, monoElt D.L a b ∈ 𝔏 := fun a u b v => (hInterpCriterion _).2 (by
    rw [mapMatrix_mulVec, ad_map_ringHom]; exact E7.compat_iff.1 (extendedLieAlgebra_le_idealizer eq_zero_of_posDef_conj ((hInterpCriterion a).1 u)) _ ((hInterpCriterion b).1 v))
  have dl : D.shiftDerivation (D.partner y) ≤ D.partner y := Submodule.span_le.2 fun _ ⟨a, u, b, v, r⟩ => r ▸ am.2.1 a u b v
  have n := bracket_mem2 fun a u => mem_commutatorPreimage_iff.1 (partner_le2 (commutatorPreimage_admissible ex.1.1) (dl u : a ∈ _))
  obtain ⟨T, -, T1, hTBound⟩ := s.exists_scaled_trace_projection
  refine fun x u => mem_of_algebraMap_mem_span (B := isPrimrecApproximation l) (Set.mem_of_eq_of_mem ((map_ratVec (padicAlgebraMap l) x).trans (map_ratVec σ₀.toRingHom x).symm) ((hInterpCriterion _).1 ?_))
  rw [← complexEmbed_eq_ratVec, ← hTBound _ (R.mem_degreeBlock2 (le_commutantSpan u))]
  refine sum_mem fun e m => ?_
  have h := (T1 e).1 m
  have hMapMem : ∀ b, e *ᵥ b ∈ (𝔏 ⊓ degreeBlock (commutatorPreimage D (D.partner y) (D.partner y) ⊓ D.lieCenter (D.lieCenter (D.partner y))) ⊓ lieNormalizer D.L (degreeBlock (toFamily2 D U))).map e.mulVecLin :=
    jet_block_map_eq_top s h hHeight hWBound κ (P := fun a₁ => ∃ g ∈ hImageMem4 l (S.C D) k y, ∃ a, BoxInputIndex D.L g a ∧ ad D.L ℚ_[l] a * hqMem3 ℚ_[l] φ = hqMem3 ℚ_[l] φ * ad D₁.L ℚ_[l] a₁)
      (fun V p => H V fun ω w g m a a₁ q r => p ω w a₁ ⟨g, m, a, q, r⟩) fun a₁ ⟨g, m, a, q, r⟩ => by
        have r' := congrArg (·.map κ) r
        simp only [Matrix.map_mul, ad_map_ringHom, map_ratCastMatrix] at r'
        have z : ∀ b ∈ degreeBlock (toFamily2 D U), monoElt D.L (κ ∘ a - hqMem3 ℂ φ *ᵥ (κ ∘ a₁)) b = 0 := conj_mem_degreeBlock (V := ⊥) fun b v => span_mem_of_forall
          (V := LinearMap.ker (ad D.L ℂ (κ ∘ a - hqMem3 ℂ φ *ᵥ (κ ∘ a₁))).mulVecLin) (by
            rintro _ ⟨ω, w, c, v, rfl⟩
            obtain ⟨c, rfl⟩ := hWBound.ge v
            rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, ← ratCastMatrix_mulVec, ← mulVec_ad_comm (ratCastMatrix_mem_adCentralizer (mem_centralizer_iff3.2 w)), ← ratCastMatrix_mulVec,
              mulVec_mulVec (padicVal ℂ c), ad_sub, Matrix.sub_mul, r', hHeight.splitting_map ℂ, sub_self, zero_mulVec, mulVec_zero]) b v
        have f : hqMem3 ℂ φ *ᵥ (κ ∘ a₁) ∈ degreeBlock (toFamily2 D U) := mem_of_basis_mem2 (V := (degreeBlock (toFamily2 D U)).comap (hqMem3 ℂ φ).mulVecLin) (fun v => by
          rw [Submodule.mem_comap, mulVecLin_apply, ratCastMatrix_mulVec, ← complexEmbed_eq_ratVec]; exact R.mem_degreeBlock2 (le_commutantSpan (hWBound.le ⟨v, rfl⟩))) _
        refine ⟨κ ∘ a, ⟨⟨(hInterpCriterion _).2 (hκ a ▸ mem_extendedLieAlgebra (lie_mem' m q)), logLimit_mem_commutator_block t1 X.hIgnore.2.2.2.2.1 hSupported13.1 m q κ⟩, E7.compat_iff.2 fun b v => ?_⟩,
          sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (s.auxNode fun b => (h.haStep _ b).trans (s.remaining_condition _ (fun c v => by
            rw [monoElt, ad_mul_vec_antisymm, show _ *ᵥ c = 0 from z c v, neg_zero]) _ (h.le b))))⟩
        have := z b v
        rw [monoElt, ad_sub, sub_mulVec, sub_eq_zero] at this
        exact this ▸ s.sub _ f b v
  have o₁ : ∀ b b', e *ᵥ b' = b' → monoElt D.L (e *ᵥ b) b' ∈ (𝔏 ⊓ degreeBlock (toFamily2 D (D.shiftDerivation (D.partner y)))).map e.mulVecLin := fun b b' v => by
    obtain ⟨a, p, q⟩ := hMapMem b
    obtain ⟨a', p', q'⟩ := hMapMem b'
    exact ⟨_, ⟨lb a p.1.1 a' p'.1.1, bracket_mem_complexSpan (ad_mem_of_commutator (compatible_of_admissible am)) a p.1.2 a' p'.1.2⟩, (h.hom s (E7.compat_iff.1 p.2) a').trans
      (congrArg₂ _ q (q'.trans v))⟩
  have o : ∀ b, e *ᵥ b ∈ (𝔏 ⊓ degreeBlock (toFamily2 D (D.shiftDerivation (D.partner y)))).map e.mulVecLin := by
    obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := h.ex
    obtain ⟨b, p⟩ := not_forall.1 fun z => scaled_C_zero_add_beta_le_C_zero_aux (h.eq_zero_of_bracket_zero_on_range s x1 z)
    obtain ⟨p, q⟩ := Classical.not_imp.1 p
    exact h.min _ (fun a u b _ v => h.act2 s (s.sub a u) v ▸ o₁ a b v) _ (p ▸ o₁ b x x1) (h.defectIdeal b (p ▸ h.le b) x x1) q
  obtain ⟨z, hzMem, hFixed, hzNe⟩ : ∃ x ∈ 𝔏 ⊓ degreeBlock (toFamily2 D (D.shiftDerivation (D.partner y))), e *ᵥ x = x ∧ x ≠ 0 := exists_fixed_nonzero ty main_statement_of_component_inputs ex s h (fun a u => n a u.2) o
    (fun Y c a u => ⟨(hInterpCriterion _).2 (by rw [mapMatrix_mulVec]; exact extendedLieAlgebra_endo_stable (map_mem_centralizer _ c) _ ((hInterpCriterion a).1 u.1)), centralizer_preserves_degreeBlock c a u.2⟩) fun σ => by
      obtain ⟨r, Z, b, hBZ, q, -, H⟩ := hStrictAtK X.hIgnore.2.2.2.1 hSupported13 (σ.trans σ₀)
      have m := prod_unipotent_mem (P := (Algebra.adjoin ℂ (ad D.L ℂ '' (degreeBlock (D.partner y) : Set _))).toSubsemiring.toSubmonoid) (fun i => (hBZ i).2)
        fun i _ => by
          have : ad D.L ℂ (Z i) ∈ Algebra.adjoin ℂ (ad D.L ℂ '' (degreeBlock (D.partner y) : Set _)) := Algebra.subset_adjoin
            ⟨_, Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => complexify_mem_iff_mem_real) (hBZ i).1, rfl⟩
          exact Subalgebra.add_mem _ (add_mem (one_mem _) this) (Subalgebra.smul_mem _ (pow_mem this 2) _)
      refine ⟨_, m, prod_unipotent_mem (P := autSubmonoid D.L) (fun i => (hBZ i).2) fun _ a => a, fun a u => ⟨(hInterpCriterion _).2 ?_, bracket_mem2 (V := D.partner y) (W := D.shiftDerivation (D.partner y))
        (fun a u b v => Submodule.subset_span (by exact ⟨a, u, b, dl v, rfl⟩)) _ (degreeBlock_mono2 le_commutantSpan (ringEquiv_mem_complexSpan σ (mulVec_mem_of_mem_adjoin (Set.forall_mem_image.2 (bracket_mem_complexSpan am.2.1)) m _
          (Submodule.smul_mem _ _ (complexify_mem_iff_mem_real am.2.2))))) a u.2⟩⟩
      have := ad_preserves_extendedLieAlgebra eq_zero_of_posDef_conj H ((hInterpCriterion a).1 u.1) (map_mem_span_ratVec σ₀.toRingHom (mem_span_iff_functionals.2 (mem_rationalSpan_iff_forall_functional.1 u.2)))
      rw [q] at this
      rw [mapMatrix_mulVec, ad_map_ringHom]
      exact this
  refine h.min 𝔏 (fun a u b v w => ?_) z hzMem.1 hFixed hzNe _
  obtain ⟨a', p, q⟩ := o a
  rw [h.act2 s (s.sub a u) w, ← q, mulVecLin_apply, ← h.act2 s (n a' p.2) w]
  exact lb a' p.1 b v
theorem main_aux (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) (hGaloisTransport2 : GaloisTransportOfHomomorphisms) (t1 : StabilizerFixesCentralizerModLevel) (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (main_statement_of_component_inputs : BoundedDiagonalTorsion) (S : Scheme2) :
    LAdicSpanReduction S := fun X ty size2 hModLoc shifted_power_root_bound D y k U hSupported13 ex l _ => by
  induction U using WellFoundedLT.induction with | _ U ih =>
  intro x u
  by_cases z : U = ⊥
  · rw [(Submodule.mem_bot ℚ).1 (z.le u)]
    exact Set.mem_of_eq_of_mem (funext fun _ => Rat.cast_zero) (lAdicLieSpan l (S.C D) k y).zero_mem
  obtain ⟨V, V', minorDet3, t, -, e, lt⟩ := split overflow_le_bucket_capacity energyBounds minLie ex.1 ex.2.1 z
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (e.le u)
  exact Set.mem_of_eq_of_mem (funext fun _ => Rat.cast_add _ _) ((lAdicLieSpan l (S.C D) k y).add_mem (coord_mem_uniform_points minLie on hGaloisTransport2 t1 eq_zero_of_posDef_conj zilber_pink_of_orthogonal_to_both main_statement_of_component_inputs X ty size2 hModLoc shifted_power_root_bound hSupported13
    (diagonalIntertwinerBounds_of_le ex minorDet3.1.1 (le_sup_left.trans e.ge)) minorDet3 l a p) (ih V' lt (diagonalIntertwinerBounds_of_le ex t lt.le) b q))
end PureShimura2.E7
