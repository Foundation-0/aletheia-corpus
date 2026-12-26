/- Reading edition
Bounds the denominators of minimal projectors on a special subspace by combining bounded
denominators of the factor maps, their inverses and transition matrices across a
decomposition summing to the identity.
-/

import P.PureShimura.M.MatrixPresentationsOfSpecialSubvarieties

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.R
open Matrix Module PureShimura2.L PureShimura2.LinearGroup PureShimura2.E PureShimura2.LT Siegel2.FrobeniusProjectiveFiltration
open SubdataAndModularForms (hMem8)
variable {D D' : Datum2} {U : RationalSubspace D.n} {y : Vec2 D.n ℝ}

theorem commutant_bound_of_pow_sub (minLie : F.MinimalLieDomainProperties) {α : SymplecticGrowth D D'} (h : D.Hom D' α) (t : D.IsMinimalLie U y) : hasBoundedSpanningSet D'.L (degreeBlock (toFamily2 D' (U.map α.mulVecLin))) ∧
    (∀ a b, hMem8 α *ᵥ monoElt D.L a b = monoElt D'.L (hMem8 α *ᵥ a) (hMem8 α *ᵥ b)) ∧ (∀ a ∈ degreeBlock U, hMem8 α *ᵥ a ∈ degreeBlock (toFamily2 D' (U.map α.mulVecLin))) ∧
    ∀ e, RestIndex D'.L (degreeBlock (toFamily2 D' (U.map α.mulVecLin))) e → ∀ b, ∃ a ∈ degreeBlock U, (e * hMem8 α) *ᵥ a = e *ᵥ b := by
  have s := semisimple_commutantSpan minLie ((compatible_of_hom h t.1.1).hConv2 t)
  refine ⟨s, fun a b => ?_, conj_mem_degreeBlock fun a u => complexMatrix_mulVec_ratToComplex α a ▸ mem_degreeBlock2 (le_commutantSpan ⟨a, u, rfl⟩), fun e f b => (f.jet_block_map_eq_top s b).elim fun c u =>
    u.2 ▸ conj_mem_degreeBlock (V := (degreeBlock U).map (e * hMem8 α).mulVecLin) (forall_mem_map_of_forall fun a v => ⟨_, mem_degreeBlock2 v, by
      rw [mulVecLin_apply, mulVecLin_apply, ← complexMatrix_mulVec_ratToComplex, mulVec_mulVec]⟩) c u.1⟩
  rw [monoElt, monoElt, ad_mul_vec_antisymm, ad_mul_vec_antisymm (hMem8 α *ᵥ a), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
  refine congrArg _ (mulVec_eq_on_span_of_eq_on_rat (U := ⊤) (fun c _ => ?_) a (Top.U.mem_degreeBlock_top a))
  rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm b, ad_mul_vec_antisymm (hMem8 α *ᵥ b), mulVec_neg, complexMatrix_mulVec_ratToComplex, ad_ratToComplex, ad_ratToComplex, mulVec_mulVec, mulVec_mulVec]
  exact congrArg (fun A => -(A *ᵥ b)) ((complexMatrix_mul _ _).symm.trans ((congrArg hMem8 (h.1 c)).trans (complexMatrix_mul _ _)))
theorem projector_denominator_bound (minLie : F.MinimalLieDomainProperties) {ι : Type} [Fintype ι] {E : ι → Datum2} {α : ∀ j, SymplecticGrowth D (E j)} {β : ∀ j, SymplecticGrowth (E j) D} {B : ℕ} (t : D.IsMinimalLie U y)
    (h : ∀ j, D.Hom (E j) (α j) ∧ hScaled3 B (hMem8 (β j)) ∧ hScaled3 B (hMem8 (killingMatrix2 (E j).L ℚ)⁻¹)) {n : ℕ} (hn : ∀ j, (E j).n ≤ n) (b : 0 < B)
    (l : ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a) (H : ∀ j j' e e' (ψ : weights5 (E j').n (E j).n ℂ),
      (¬ ∀ a ∈ U, α j *ᵥ a = 0) → (¬ ∀ a ∈ U, α j' *ᵥ a = 0) →
      RestIndex (E j).L (degreeBlock (toFamily2 _ (U.map (α j).mulVecLin))) e → RestIndex (E j').L (degreeBlock (toFamily2 _ (U.map (α j').mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ degreeBlock U, ψ *ᵥ hMem8 (α j) *ᵥ a = (e' * hMem8 (α j')) *ᵥ a) → hScaled3 B ψ) {P} (p : RestIndex D.L (degreeBlock U) P) :
    hScaled3 ((B * B ^ n) ^ Fintype.card ι * B * ((B * B ^ n) ^ Fintype.card ι * 1) * (D.n * (2 * D.n) ^ 2)) P := by
  have s := semisimple_complexSpan t.1 ((minLie D U y).2 t).2.1.ge
  have i := fun j => commutant_bound_of_pow_sub minLie (h j).1 t
  choose T t0 t1 t2 using fun j => (i j).1.exists_scaled_trace_projection
  have v := fun j e f d => inv2 s (i j).1 p f (i j).2.1 (i j).2.2.1 ((i j).2.2.2 e f) d (killing_mul_rat_inv_eq_one D) (mul_eq_one_comm.1 (killing_mul_rat_inv_eq_one _))
  have n0 : ∀ j (e : SquareMatrix (E j).n ℂ), e * hMem8 (α j) * P ≠ 0 → ¬ ∀ a ∈ U, α j *ᵥ a = 0 := fun j e d z => d (ext_iff_mulVec.2 fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_eq_on_span_of_eq_on_rat (B := 0) (fun c u => by rw [complexMatrix_mulVec_ratToComplex, z c u, map_zero, zero_mulVec]) _ (p.le a),
      zero_mulVec, mulVec_zero, zero_mulVec])
  have e1 : ∑ j, hMem8 (β j) * ∑ e ∈ T j, e * hMem8 (α j) * P = P := ext_iff_mulVec.2 fun a => by
    have := mulVec_eq_on_span_of_eq_on_rat (A := ∑ j, hMem8 (β j) * hMem8 (α j)) (B := 1) (fun c u => by
      simp only [sum_mulVec, ← mulVec_mulVec, complexMatrix_mulVec_ratToComplex, ← map_sum, l c u, one_mulVec]) _ (p.le a)
    simpa only [sum_mulVec, ← mulVec_mulVec, one_mulVec, fun j => t2 j _ ((i j).2.2.1 _ (p.le a))] using this
  obtain ⟨j, -, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e1.trans_ne p.ne)
  obtain ⟨e, u, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun z => d ((congrArg _ z).trans (Matrix.mul_zero _))
  obtain ⟨v1, g, g1, g2, hComp10, m, m', m1, hOtherIndex, hIndexRelation⟩ := v j e ((t1 j e).1 u) d
  have hComp11 : hScaled3 ((B * B ^ n) ^ Fintype.card ι) g := by
    rw [← g2, ← e1, Matrix.sum_mul]
    refine sum_hasBoundedDenom_pow (fun j' _ => ?_) (by positivity) le_rfl
    rw [Matrix.mul_assoc, Matrix.sum_mul]
    refine (h j').2.1.mul (sum_hasBoundedDenom_pow (fun e' u' => ?_) b ((t0 j').trans (hn j')))
    by_cases d' : e' * hMem8 (α j') * P = 0
    · rw [d', Matrix.zero_mul]
      exact zero_hasBoundedDenom.le b
    refine H j j' e e' _ (n0 j e d) (n0 j' e' d') ((t1 j e).1 u) ((t1 j' e').1 u') (by rw [Matrix.mul_assoc, g1]) fun a w => ?_
    rw [Matrix.mul_assoc _ P, g2, ← mulVec_mulVec _ _ g, ← g1, ← mulVec_mulVec _ g, mulVec_mulVec a e, v1 a w,
      mulVec_mulVec a _ P, mulVec_mulVec a g, hComp10, ← (v j' e' ((t1 j' e').1 u') d').1 a w]
  exact (((hComp11.mul (h j).2.2).mul (hComp11.translateWitt.mul (intCast_hasBoundedDenom_one (killingMatrix2 D.L ℤ)))).isBetweenAt_of_affine m1 hIndexRelation).le (Nat.mul_le_mul_left _ hOtherIndex)

theorem cartan_embedding (gatherAt : AdaptedPolynomialBasis) (smul_of_isIntegral : QuadraticProjectionBound) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (fd : F.FiniteCompatibleSubspacesAtLevel) (hCombined3 : IntegralScalingHeightBound)
    (m0 : FrobeniusNorm) (k : K) (height_bound_of_offdiag : MinimalLieDomainGaloisTransport) (productCompatibility_holds : ProductCompatibility3) (pc : hasSizeBound) (sp : BoundedSymplecticDiagonalization) (scaleChain : BlockStatementFamily) (p0 : DominatingRationalVectorExists) (t1 : HeightSizeComparisons) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) (S : Scheme2) :
    reductionToFiniteFamilyBounds S := fun X ty hTypeSpec r1 pa D => by
  obtain ⟨ι, _, E, α, β, a1, a2⟩ := copyIndex X overflow_le_bucket_capacity energyBounds minLie sp on D
  choose 𝒰 c₁ u1 hLeMul3 hMemCover2 using fun j => (a1 j).2.2.elim fun U₀ u => exists_good_image X ty hTypeSpec r1 gatherAt smul_of_isIntegral lv overflow_le_bucket_capacity minLie map_arithmeticAction2 fd scaleChain p0 t1 zilber_pink_of_orthogonal_to_both (a1 j).1 u.1
    (a1 j).2.1 u.2
  choose c₂ u4 using fun p : ι × ι => eq_zero_of_zsmul_eq_zero (D := D) pa hCombined3 overflow_le_bucket_capacity m0 k height_bound_of_offdiag productCompatibility_holds pc (a1 p.1).2.1 (u1 p.1) (u1 p.2) (hLeMul3 p.1) (hLeMul3 p.2)
  choose c₃ hSz using fun j => rat_matrix_hasBoundedDenom (β j)
  choose c₄ hC4_4 using fun j => rat_matrix_hasBoundedDenom (killingMatrix2 (E j).L ℚ)⁻¹
  obtain ⟨n, hn⟩ := Finite.exists_le fun p : ι × ι => c₁ p.1 + c₂ p + c₃ p.1 + c₄ p.1 + (E p.1).n
  replace hn : ∀ j j', c₁ j + c₂ (j, j') + c₃ j + c₄ j + (E j).n ≤ n := fun j j' => hn (j, j')
  obtain ⟨e, hExponentBound⟩ : encodedChartWitness fun Z => (Z ^ (n + 1)) ^ n + n := by pb
  obtain ⟨c, hProductBound⟩ : encodedChartWitness fun Z => ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * Z ^ e * ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * 1) *
    (D.n * (2 * D.n) ^ 2) + 1) ^ D.n := by pb
  refine ⟨2 * (c * D.n), fun y k η U i h ex => ?_⟩
  have hTwoLeRankSum : (2 : ℝ) ≤ finrank ℚ k + η + 2 := le_add_of_nonneg_left (by have := h.1; positivity)
  obtain ⟨Z, hRankSumLeZ, hTwoLeZ, hZLeRankSumSq⟩ : ∃ Z : ℕ, finrank ℚ k + η + 2 ≤ Z ∧ 2 ≤ Z ∧ Z ≤ (finrank ℚ k + η + 2) ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans hTwoLeRankSum)
    exact ⟨_, Nat.le_ceil _, Nat.cast_le.1 (hTwoLeRankSum.trans (Nat.le_ceil _) :), by nlinarith⟩
  have z0 : 0 < Z := by omega
  have hExistsBoundedN : ∀ U, IsMinimalFlat D U y → IsMinimalFlat2 D y U → ∃ N ≤ Z ^ c, D.PrimePowerOrbitLocalSpec U N := fun U ex m => by
    choose γ g1 g2 using fun j => hMemCover2 j y k η U Z (Z ^ (n + 1)) i h ex hRankSumLeZ (Nat.pow_le_pow_right z0 (by have := hn j j; omega))
    have hComp10 : ∀ j, (¬ ∀ a ∈ U, (castMap2 (γ j) * α j) *ᵥ a = 0) → HasGoodImage S U y (𝒰 j) (castMap2 (γ j) * α j) (Z ^ (n + 1)) := fun j d =>
      g2 j ((dichotomy2 overflow_le_bucket_capacity energyBounds minLie sp (a1 j).1 m).resolve_right fun z => d fun a u => by rw [← mulVec_mulVec, z a u, mulVec_zero])
    have hComp11 : n ≤ Z ^ e := le_add_self.trans (hExponentBound Z hTwoLeZ)
    refine (exists_level_le_pow ex.1.1 (semisimple_complexSpan ex.1.1 ((minLie D U y).2 ex.1).2.1.ge) (Nat.succ_pos _) fun P p => (projector_denominator_bound minLie (n := n) (B := Z ^ e)
      (α := fun j => castMap2 (γ j) * α j) (β := fun j => β j * castMap2 (γ j)⁻¹) ex.1 (fun j => ⟨hom_comp3 (a1 j).1 ((lv _ 3).2 _
        (((lv _ 3).1 _).1 (g1 j)).1).2.2, ?_, (hC4_4 j).le (by have := hn j j; omega)⟩) (fun j => le_add_self.trans (hn j j))
      (by positivity) (fun a u => by simpa only [← mulVec_mulVec, inv_mem3] using a2 U y ex m a u) (fun j j' e e' ψ d d' f f' p1 p2 =>
        (u4 (j, j') U y _ _ _ e e' ψ (hTwoLeZ.trans (Nat.le_self_pow n.succ_ne_zero Z)) ex.1.1 (hComp10 j d) (hComp10 j' d') f f' p1 p2).le
          ((Nat.pow_le_pow_right (by positivity) (by have := hn j j'; omega)).trans (le_self_add.trans (hExponentBound Z hTwoLeZ)))) p).le
        (Nat.le_succ _)).imp fun N u => ⟨u.1.trans (hProductBound Z hTwoLeZ), u.2⟩
    rw [complexMatrix_mul, show hMem8 (castMap2 (γ j)⁻¹) = (γ j)⁻¹.1.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _]
    exact ((hSz j).mul (intCast_hasBoundedDenom_one _)).le (by have := hn j j; omega)
  obtain ⟨N, n1, neg_one_zpow_mul_self3⟩ : ∃ N ≤ (Z ^ c) ^ finrank ℚ U, D.PrimePowerOrbitLocalSpec U N := by
    induction U using WellFoundedLT.induction with | _ U ih =>
    by_cases d : U = ⊥
    · exact ⟨1, Nat.one_le_pow _ _ (by positivity), one_pos, fun a => ⟨0, cast_zero4 ▸ zero_mem U, fun x u => by
        rw [show x = 0 from d.le u, mulVec_zero, dotProduct_zero]⟩⟩
    obtain ⟨V, V', v1, v2, v3, rfl, hSplitDecrease⟩ := split overflow_le_bucket_capacity energyBounds minLie ex.1 ex.2.1 d
    obtain ⟨N, n1, neg_one_zpow_mul_self3⟩ := hExistsBoundedN V (diagonalIntertwinerBounds_of_le ex v1.1.1 le_sup_left) v1
    obtain ⟨N', hInductiveBound, hInductiveSpec⟩ := ih V' hSplitDecrease (diagonalIntertwinerBounds_of_le ex v2 hSplitDecrease.le)
    exact ⟨N' * N, (Nat.mul_le_mul hInductiveBound n1).trans (Nat.pow_le_pow_right (i := _ + 1) (by positivity) (Submodule.finrank_lt_finrank_of_lt hSplitDecrease)),
      level_sup (level_mul neg_one_zpow_mul_self3 hInductiveSpec.1) (mul_comm N N' ▸ level_mul hInductiveSpec neg_one_zpow_mul_self3.1) ((minLie D V y).2 v1.1.1).2.1 v3⟩
  refine ⟨N, neg_one_zpow_mul_self3, le_trans ?_ ((pow_le_pow_left₀ Z.cast_nonneg hZLeRankSumSq _).trans_eq (pow_mul _ _ _).symm)⟩
  exact_mod_cast n1.trans ((Nat.pow_le_pow_right (by positivity) (U.finrank_le.trans_eq (finrank_fin_fun ℚ))).trans_eq
    (pow_mul _ _ _).symm)

end PureShimura2.GeometricPointStabilizers.R
