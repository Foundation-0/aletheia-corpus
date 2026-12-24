/- Reading edition
Develops an equivalence relation of matrices up to units modulo l, invariance of bounded
indices under level-compatible actions, and centered embeddings recording how
automorphisms act on truncated theta values.
-/

import P.MixedShimura.C.CountingCriterionCoordinateFacts
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.OrbitCountingAndSpecialization
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSpanQuotient upper_companion isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint reindex_finSuccEquiv_apply mem_closure_of_nat_mul_mem)
variable {g r M m n : ℕ}
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem geometric_point_upper_coord_zero (η : AuxVar2 g) (j : Fin r) : toGeometricPoint3 η (.inr (Fin.natAdd g j)) = 0 := by simp [toGeometricPoint3, e3]
theorem bounded_index_four_smul_add {L : ℕ} {a : AuxVar2 (g + r)} (h : HasLinearLift L a) (k : ℤ) (η : AuxVar2 g) : BoundedWittIndex L ((4 : ℤ) • a + k • toGeometricPoint3 η) :=
  ⟨a, h, fun j => by simp [geometric_point_upper_coord_zero]⟩
theorem adjoint_mulVec_upper_coord {L : ℕ} {a : MatrixFamily (g + r) ℤ} (h : adjointProjector L a) (x : AuxVar2 (g + r)) (j : Fin r) :
    (a *ᵥ x) (.inr (Fin.natAdd g j)) = x (.inr (Fin.natAdd g j)) := by
  change a _ ⬝ᵥ x = _
  rw [(h.2.2 j).1, single_dotProduct, one_mul]
theorem bounded_index_mulVec_iff (hA : ModularThetaTransformStatement) (lw : Lw g M) {γ : SubFamily (g + r)} (h : HasLocalProductExpansion M γ) {L : ℕ} {x : AuxVar2 (g + r)} :
    BoundedWittIndex L (γ.1 *ᵥ x) ↔ BoundedWittIndex L x := by
  have := (hA g r M lw (fun _ => ⟨0, pos_of_level_witness lw⟩) γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)).2.1 L
  simp only [BoundedWittIndex, adjoint_mulVec_upper_coord this]
theorem bounded_witt_index_zsmul {l : ℕ} (q : ℕ) {a : AuxVar2 (g + r)} (h : BoundedWittIndex l a) : BoundedWittIndex (l * q) ((q : ℤ) • a) := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  refine ⟨(q : ℤ) • b, ⟨o, q * μ, ?_, fun j => ?_⟩, fun j => ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_mul, h2, mul_assoc]
  · simp only [Pi.smul_apply, smul_eq_mul, h3]; ring
theorem truncated_power_smul_eq (l : ℕ) {q : ℕ} (hq : 0 < q) (c₀ : LayeredIndex g M) (T : CoordinateFamily (g + r)) (a : AuxVar2 (g + r)) :
    hom_isSaturated_mono (l * q) c₀ T ((q : ℤ) • a) = hom_isSaturated_mono l c₀ T a := by
  have : (q : ℚ) ≠ 0 := by positivity
  rw [hom_isSaturated_mono, hom_isSaturated_mono]; congr 2; ext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [← mul_assoc, mul_comm (q : ℚ), mul_div_mul_right _ _ this]

section
variable {E F F' : Type} [Field E] [Field F] [Field F'] (ι : E →+* F) (ι' : E →+* F') {O : ValuationSubring F}
  {O' : ValuationSubring F'} (h : ∀ a, ι a ∈ O ↔ ι' a ∈ O')
include h
theorem comap_valuation_isEquiv6 : (O.valuation.comap ι).IsEquiv (O'.valuation.comap ι') :=
  Valuation.isEquiv_iff_val_le_one.2 fun {a} => by
    simp only [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, h]
theorem submodule_system_transfer (hA : ModularThetaTransformStatement) (lw : Lw g M) {L : ℕ} {𝓗 : MatrixFamily (g + r) ℤ → Prop} (ω z : E) {U U' : AuxVar2 (g + r) → F}
    {V V' : AuxVar2 (g + r) → F'} (hU : ∀ x, BoundedWittIndex L x → (∃ e, ι e = U x ∧ ι' e = V x) ∧ ∃ e, ι e = U' x ∧ ι' e = V' x)
    {t : CaseIndex g r M} (p : SubmoduleModel L 𝓗 (ι ω) (ι z) U U' O t) : SubmoduleModel L 𝓗 (ι' ω) (ι' z) V V' O' t := by
  have q := comap_valuation_isEquiv6 ι ι' h
  rcases t with t | t
  · obtain ⟨γ, h1, ⟨k, h2⟩, h3⟩ := p
    refine ⟨γ, h1, ⟨k, fun x hx => ?_⟩, h3⟩
    obtain ⟨a, a1, a2⟩ := (hU x hx).1
    obtain ⟨b, b1, b2⟩ := (hU _ ((bounded_index_mulVec_iff hA lw h1).2 hx)).2
    have := h2 x hx
    rw [← a1, ← b1, ← map_pow, ← map_mul, ← map_sub] at this
    rw [← a2, ← b2, ← map_pow, ← map_mul, ← map_sub]
    exact q.lt_one_iff_lt_one.1 this
  · obtain ⟨N, s, h1, h2, h3, h4⟩ := p
    refine ⟨N, s, h1, h2, h3, fun a ha => ?_⟩
    obtain ⟨η, D, k, ⟨d0, d1⟩, d2⟩ := h4 a ha
    obtain ⟨b, b1, b2⟩ := (hU _ (bounded_index_four_smul_add ha (2 * L) η)).2
    refine ⟨η, D, k, ⟨d0, ?_⟩, d2⟩
    rw [← b1, ← map_pow, ← map_pow, ← map_zpow₀, ← map_zpow₀] at d1
    rw [← b2, ← map_pow, ← map_pow, ← map_zpow₀, ← map_zpow₀]
    exact q.eq_iff.1 d1
end

section
variable {G l : ℕ} {b : Bool} {x y z : MatrixFamily G ℤ}
theorem packed_stages_iff : IsCongruentUpToUnit l b x y ↔ ∃ s : ℤ, IsCoprime s l ∧ (b = true → s = 1) ∧ GaloisActionOnDomainPoints.rho2 l x = (s : ZMod l) • GaloisActionOnDomainPoints.rho2 l y :=
  exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.trans (by rw [GaloisActionOnDomainPoints.reduceMod_smul])
theorem packed_stages_refl : IsCongruentUpToUnit l b x x := packed_stages_iff.2 ⟨1, isCoprime_one_left, fun _ => rfl, by simp⟩
theorem packed_stages_trans (h : IsCongruentUpToUnit l b x y) (h' : IsCongruentUpToUnit l b y z) : IsCongruentUpToUnit l b x z := by
  obtain ⟨s, a1, a2, a3⟩ := packed_stages_iff.1 h
  obtain ⟨s', b1, b2, hS3⟩ := packed_stages_iff.1 h'
  exact packed_stages_iff.2 ⟨s * s', a1.mul_left b1, fun e => by rw [a2 e, b2 e, mul_one], by rw [a3, hS3, smul_smul, Int.cast_mul]⟩
theorem packed_stages_symm (h : IsCongruentUpToUnit l b x y) : IsCongruentUpToUnit l b y x := by
  obtain ⟨s, ⟨u, v, a1⟩, a2, a3⟩ := packed_stages_iff.1 h
  cases b
  · refine packed_stages_iff.2 ⟨u, ⟨s, v, by rw [mul_comm s, a1]⟩, by simp, ?_⟩
    have := congrArg (Int.cast : ℤ → ZMod l) a1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero, Int.cast_one] at this
    rw [a3, smul_smul, this, one_smul]
  · exact packed_stages_iff.2 ⟨1, isCoprime_one_left, fun _ => rfl, by rw [a3, a2 rfl]; simp⟩
theorem packed_stages_mul_left_right (h : IsCongruentUpToUnit l b x y) (A B : MatrixFamily G ℤ) : IsCongruentUpToUnit l b (A * x * B) (A * y * B) := by
  obtain ⟨s, a1, a2, a3⟩ := packed_stages_iff.1 h
  exact packed_stages_iff.2 ⟨s, a1, a2, by simp only [map_mul, a3, mul_smul_comm, smul_mul_assoc]⟩
end
theorem height_comparison_of_packed {L : ℕ} {𝔲 : Sub r} {T T' : CoordinateFamily (g + r)} {t : CaseIndex g r M} (a b : MatrixFamily (g + r) ℤ) (h : IsCongruentUpToUnit L t.isLeft a b)
    (p : CaseMatrixCondition L 𝔲 T T' t b) : CaseMatrixCondition L 𝔲 T T' t a := by
  obtain ⟨s, -, a2, a3⟩ := packed_stages_iff.1 h
  rcases t with t | t <;> intro A hA <;> obtain ⟨B, b1, b2⟩ := p A hA <;> replace b2 := GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.1 b2
  · rw [a2 rfl, Int.cast_one, one_smul] at a3
    exact ⟨B, b1, GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.2 (by rwa [map_mul, map_mul, a3, ← map_mul, ← map_mul])⟩
  · refine ⟨s • B, ?_, GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.2 ?_⟩
    · rw [show intToRat (s • B) = (s : ℚ) • intToRat B by
        ext i j; simp only [intToRat, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]]
      exact SMulMemClass.smul_mem _ b1
    · rw [GaloisActionOnDomainPoints.reduceMod_smul, ← b2]
      simp only [map_sub, map_mul, a3, smul_sub, mul_smul_comm, smul_mul_assoc]
theorem mollify_mul_left_eq {Γ : Type} [Group Γ] (ρ : Bool → Γ →* SubFamily (g + r)) (t : CaseIndex g r M) (x : Γ) : ∃ A B, ∀ κ R γ,
    transformedAction ρ κ R (x * γ) t = A * transformedAction ρ κ R γ t * B := by
  rcases t with t | t
  · refine ⟨(ρ true x).1, (ρ false x)⁻¹.1, fun κ R γ => ?_⟩
    simp only [transformedAction, ← Submonoid.coe_mul, map_mul, _root_.mul_inv_rev, mul_assoc]
  · refine ⟨(ρ true x).1, (ρ true x)⁻¹.1, fun κ R γ => ?_⟩
    simp only [transformedAction, mul_sub, sub_mul, mul_one, ← Submonoid.coe_mul, map_mul, map_inv, _root_.mul_inv_rev, mul_assoc,
      mul_inv_cancel, Submonoid.coe_one]
theorem small_quotient_of_translate {Γ : Type} [Group Γ] {K c : ℕ} {lam lamShift2 : Γ → Prop} (h : IsSpanQuotient K c lam) (d : Γ)
    (e : ∀ γ, lamShift2 γ → lam (γ * d)) : IsSpanQuotient K c lamShift2 := by
  obtain ⟨w, hw⟩ := h
  exact ⟨fun j => w j * d⁻¹, fun γ => (Set.ncard_le_ncard fun j hj => by simpa [mul_assoc] using e _ hj).trans (hw γ)⟩
theorem totalDegree_le_shifted {poly9 : MvPolynomial (Fin (n + 1)) ℤ} (h : ¬ MvPolynomial.X 0 ∣ poly9) : poly9.totalDegree ≤ (shiftedRenamedPoly poly9).totalDegree := by
  have : MvPolynomial.X 0 * poly9 = MvPolynomial.rename (finSuccEquiv n).symm (shiftedRenamedPoly poly9) := by
    rw [shiftedRenamedPoly, MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id_apply]
  refine (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (dvd_mul_left poly9 (MvPolynomial.X 0))
    (mul_ne_zero (MvPolynomial.X_ne_zero _) fun e => h (e ▸ dvd_zero _))).trans ?_
  rw [this]; exact MvPolynomial.totalDegree_rename_le _ _
theorem segment_outputs_mono {𝔲 : Sub r} {Y Y' : ℝ} {B : ℕ} {T T' : CoordinateFamily (g + r)} {t : CaseIndex g r M} (h : SegmentOutputs 𝔲 Y B T T' t) (hY : Y ≤ Y') :
    SegmentOutputs 𝔲 Y' B T T' t := by
  rcases t with t | t
  · obtain ⟨⟨q, N, h1, h2⟩, h3⟩ := h
    exact ⟨⟨q, N, h1.trans hY, h2⟩, h3⟩
  · obtain ⟨γ, N, h1, h2, h3⟩ := h
    exact ⟨γ, N, h1, h2.trans hY, h3⟩

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : RefinementWitness g r M m} {c₀ : LayeredIndex g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
theorem counting_criterion_mono {c Y Y' : ℕ} {poly9 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (SubFamily (augmentedCoordinates g r))}
    {ρ : Bool → Γ →* SubFamily (g + r)} (h : countingCurveCriterion I c₀ T ξ c Y poly9 𝒮 Γ ρ) (hY : Y ≤ Y') : countingCurveCriterion I c₀ T ξ c Y' poly9 𝒮 Γ ρ := by
  have hR : (Y : ℝ) ≤ Y' := by exact_mod_cast hY
  refine { h with intCast_mulVec_eq := { h.intCast_mulVec_eq with
    size := ⟨h.intCast_mulVec_eq.size.1.trans hR, h.intCast_mulVec_eq.size.2.trans (Real.exp_le_exp.2 hR)⟩
    bound7 := fun w => let ⟨A, a, b⟩ := h.intCast_mulVec_eq.bound7 w; ⟨A, a.trans hR, b⟩
    low := fun p hp R h1 h2 j => ?_
    admissible_of_index := fun Z hZ p hp hr => ?_ } }
  · rw [show (Y' : ℝ) * R = Y * R + (Y' - Y) * R by ring, add_smul, ← add_assoc]
    exact (h.intCast_mulVec_eq.low p hp R h1 h2 j).add_posSemidef (PosSemidef.one.smul (mul_nonneg (sub_nonneg.2 hR) (by linarith)))
  · have e : ((Y : ℝ) + Z) ^ c ≤ (Y' + Z) ^ c := pow_le_pow_left₀ (by positivity) (by linarith) c
    obtain ⟨⟨N, a1, a2⟩, a3⟩ := h.intCast_mulVec_eq.admissible_of_index Z hZ p hp hr
    exact ⟨⟨N, a1, a2.trans e⟩, fun j => let ⟨α, b1, b2⟩ := a3 j
      ⟨α, b1, fun x y => (b2 x y).trans (Real.exp_le_exp.2 e)⟩⟩

variable (G : PairedEvaluationData g r 𝕃)
def MatchesGaloisData (c₀ : LayeredIndex g M) (ξ : Fin m → 𝕃) (l : ℕ) (σ : 𝕃 ≃ₐ[baseKernel T] 𝕃) (q : StepFiber (augmentedCoordinates g r) (Fin m)) : Prop :=
  (∀ i, G.j (σ (ξ i)) = q.2 i) ∧ (∀ k, G.j (σ (G.ζ l k)) = intToComplex (2 * l) k) ∧
    ∀ j a, BoundedWittIndex l a → G.j (σ (cond j (G.U' l a) (G.U l a))) = hom_isSaturated_mono l c₀ (principalSymmetricBlock j q.1) a
variable {G} {σ σ' : 𝕃 ≃ₐ[baseKernel T] 𝕃} {l : ℕ} {q q' : StepFiber (augmentedCoordinates g r) (Fin m)}
theorem isCenteredAt_of_uniform_residues {e : ℕ} {p : TM g r n m} (h0 : T 0 ≠ 0) (h : UniformResiduesBelowDepth G c₀ e l T ξ (fun a => G.j (σ a)) p) : MatchesGaloisData G c₀ ξ l σ p.2 := by
  refine ⟨fun i => (h.2.1 i).symm, h.2.2.1, fun j a ha => ?_⟩
  have := h.2.2.2 a ha
  simp only [map_mul, map_pow] at this
  have n0 : G.j (σ (T 0)) ^ e ≠ 0 := pow_ne_zero _ (by simpa using h0)
  cases j
  exacts [mul_left_cancel₀ n0 this.1, mul_left_cancel₀ n0 this.2]
theorem isCenteredAt_of_odd_mul {k : ℕ} (ok : G.withinBounds I c₀ ξ) (hl : Odd l) (hk : Odd k) (h : MatchesGaloisData G c₀ ξ (l * k) σ q) : MatchesGaloisData G c₀ ξ l σ q := by
  obtain ⟨a1, a2⟩ := ok.2 l hl
  obtain ⟨b1, b2⟩ := ok.2 _ (hl.mul hk)
  refine ⟨h.1, fun i => ?_, fun j a ha => ?_⟩
  · have hkNe : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.pos.ne'
    have e : intToComplex (2 * (l * k)) (k ^ 2 * i) = intToComplex (2 * l) i := by
      rw [intToComplex, intToComplex]; congr 1; push_cast
      rw [show (8 : ℂ) * (2 * (l * k)) ^ 2 = k ^ 2 * (8 * (2 * l) ^ 2) by ring, mul_div_mul_left _ _ (pow_ne_zero _ hkNe)]
    rw [G.j.injective ((a1 i).trans ((b1 _).trans e).symm), h.2.1, e]
  · rw [← truncated_power_smul_eq l hk.pos, ← h.2.2 j _ (bounded_witt_index_zsmul k ha)]
    congr 2
    cases j
    exacts [G.j.injective ((a2 a).1.trans ((b2 _).1.trans (truncated_power_smul_eq l hk.pos _ _ a)).symm),
      G.j.injective ((a2 a).2.trans ((b2 _).2.trans (truncated_power_smul_eq l hk.pos _ _ a)).symm)]
theorem coordinate_mem_field (i : Fin m) : ξ i ∈ G.K l T ξ := IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
theorem encoded_value_mem_field (j : Bool) {a : AuxVar2 (g + r)} (h : BoundedWittIndex l a) : cond j (G.U' l a) (G.U l a) ∈ G.K l T ξ := by
  cases j
  exacts [IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, h, rfl⟩)), IntermediateField.subset_adjoin _ _ (.inr ⟨a, h, rfl⟩)]
theorem restriction_eq_iff_coordinates_eq (h : MatchesGaloisData G c₀ ξ l σ q) (h' : MatchesGaloisData G c₀ ξ l σ' q') : upper_companion (G.K l T ξ) σ = upper_companion (G.K l T ξ) σ' ↔
    q.2 = q'.2 ∧ ∀ j a, BoundedWittIndex l a → hom_isSaturated_mono l c₀ (principalSymmetricBlock j q.1) a = hom_isSaturated_mono l c₀ (principalSymmetricBlock j q'.1) a := by
  constructor
  · intro e
    have e' : ∀ x ∈ G.K l T ξ, G.j (σ x) = G.j (σ' x) := fun x hx => congrArg G.j (DFunLike.congr_fun e ⟨x, hx⟩)
    exact ⟨funext fun i => (h.1 i).symm.trans ((e' _ (coordinate_mem_field i)).trans (h'.1 i)),
      fun j a ha => (h.2.2 j a ha).symm.trans ((e' _ (encoded_value_mem_field j ha)).trans (h'.2.2 j a ha))⟩
  · intro e
    refine IntermediateField.adjoin_algHom_ext (baseKernel T) fun x hx => G.j.injective ?_
    change G.j (σ x) = G.j (σ' x)
    rcases hx with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · rw [h.1, h'.1, e.1]
    · rw [h.2.1, h'.2.1]
    · exact (h.2.2 false a ha).trans ((e.2 false a ha).trans (h'.2.2 false a ha).symm)
    · exact (h.2.2 true a ha).trans ((e.2 true a ha).trans (h'.2.2 true a ha).symm)
theorem valuation_transfer_centered (hA : ModularThetaTransformStatement) (lw : Lw g M) (I : RefinementWitness g r M m) {O : ValuationSubring ℂ} (h : MatchesGaloisData G c₀ ξ l σ q)
    (e : ∀ a : G.K l T ξ, σ' a ∈ O.comap G.j ↔ σ a ∈ O.comap G.j) :
    ((O.comap G.j).valuation (σ' (ξ I.z)) < 1 ↔ O.valuation (q.2 I.z) < 1) ∧ ∀ 𝓗 (t : CaseIndex g r M),
      SubmoduleModel l 𝓗 (ξ I.ζ) (ξ I.z) (G.U l) (G.U' l) (Siegel2.uniformHeightOrSubspace.bracket2 (O.comap G.j) σ') t ↔
        SubmoduleModel l 𝓗 (q.2 I.ζ) (q.2 I.z) (hom_isSaturated_mono l c₀ (principalSymmetricBlock false q.1)) (hom_isSaturated_mono l c₀ (principalSymmetricBlock true q.1)) O t := by
  let ι := G.j.comp (upper_companion (G.K l T ξ) σ : G.K l T ξ →+* 𝕃)
  rw [← h.1, ← h.1]
  refine ⟨(comap_valuation_isEquiv6 (upper_companion (G.K l T ξ) σ' : G.K l T ξ →+* 𝕃) ι e).lt_one_iff_lt_one (x := ⟨_, coordinate_mem_field I.z⟩), fun 𝓗 t =>
    ⟨submodule_system_transfer (algebraMap (G.K l T ξ) 𝕃) ι e hA lw ⟨_, coordinate_mem_field I.ζ⟩ ⟨_, coordinate_mem_field I.z⟩ fun x hx =>
      ⟨⟨⟨_, encoded_value_mem_field false hx⟩, rfl, h.2.2 false x hx⟩, ⟨_, encoded_value_mem_field true hx⟩, rfl, h.2.2 true x hx⟩,
    submodule_system_transfer ι (algebraMap (G.K l T ξ) 𝕃) (fun a => (e a).symm) hA lw ⟨_, coordinate_mem_field I.ζ⟩ ⟨_, coordinate_mem_field I.z⟩ fun x hx =>
      ⟨⟨⟨_, encoded_value_mem_field false hx⟩, h.2.2 false x hx, rfl⟩, ⟨_, encoded_value_mem_field true hx⟩, h.2.2 true x hx, rfl⟩⟩⟩
end
end MixedShimura2.Special2.OrbitCountingAndSpecialization
