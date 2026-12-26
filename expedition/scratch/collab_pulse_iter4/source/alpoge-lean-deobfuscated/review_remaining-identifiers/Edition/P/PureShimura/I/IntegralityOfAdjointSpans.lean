/- Reading edition
Transfers bracket and Killing-form identities from rational to complex spans, proves
rationals with all p-adic norms at most one are integers, and bounds denominators via
level data.
-/

import P.PureShimura.P.PadicReductionsAndInvariance

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.Ab
open Matrix PureShimura2.L PureShimura2.HasPermutationExpansion PureShimura2.AdicBranch.M
open Siegel2 (MatrixFamily intToRat SymplecticIndex)
open E (ComplexSubfield)
variable {g : ℕ} {D : Datum2} {C : D.ThetaFamilyData} {y : Vec2 D.n ℝ} {U V : RationalSubspace D.n} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {τ : Siegel2.CoordinateFamily g} {k k' : ComplexSubfield}
  {O : ValuationSubring ℂ}

lemma exists_biadditive_polarization {M : Type} [AddCommGroup M] [Module ℂ M] (f : Vec2 D.n ℂ →ₗ[ℂ] Vec2 D.n ℂ →ₗ[ℂ] M)
    (h : ∀ u ∈ U, ∀ v ∈ V, f (permutationTags (countable_algebraicClosure_rat u)) (permutationTags (countable_algebraicClosure_rat v)) = 0) : ∀ a ∈ degreeBlock U, ∀ b ∈ degreeBlock V, f a b = 0 := fun _ p b q =>
  span_le_of_real_mem (W := LinearMap.ker (f.flip b)) (fun u m => span_le_of_real_mem (W := LinearMap.ker (f (permutationTags (countable_algebraicClosure_rat u)))) (h u m) q) p
lemma ad_mulVec_ratCast (u v : Vec2 D.n ℚ) : ad D.L ℂ (permutationTags (countable_algebraicClosure_rat u)) *ᵥ permutationTags (countable_algebraicClosure_rat v) = permutationTags (countable_algebraicClosure_rat (ad D.L ℚ u *ᵥ v)) := (complexAdjoint_complexify _ _).trans (congrArg permutationTags (ad_cast_mulVec_cast u v))
lemma span_normalizes_of_le_centralizer (h : U ≤ D.lieCenter V) : ∀ a ∈ degreeBlock U, Intertwining2 D.L a (degreeBlock V) := exists_biadditive_polarization (mulVecBilin ℂ ℂ ∘ₗ adLinear D.L ℂ) fun u p v q =>
  (ad_mulVec_ratCast u v).trans (by rw [ad_mul_vec_antisymm, mem_centralizer_iff2.1 (h p) v q]; exact funext fun i => by simp [permutationTags, countable_algebraicClosure_rat])
lemma rep_bracket_compat (r : Real D U ρ y τ) : ∀ a ∈ degreeBlock U, ∀ b ∈ degreeBlock U, guardedPhi ρ ℂ (ad D.L ℂ a *ᵥ b) = guardedPhi ρ ℂ a * guardedPhi ρ ℂ b - guardedPhi ρ ℂ b * guardedPhi ρ ℂ a :=
  fun a p b q => sub_eq_zero.1 (exists_biadditive_polarization ((mulVecBilin ℂ ℂ ∘ₗ adLinear D.L ℂ).compr₂ (guardedPhi ρ ℂ) - ((LinearMap.mul ℂ _).compl₁₂ (guardedPhi ρ ℂ) (guardedPhi ρ ℂ) -
    ((LinearMap.mul ℂ _).compl₁₂ (guardedPhi ρ ℂ) (guardedPhi ρ ℂ)).flip)) (fun u p v q => sub_eq_zero.2 (by
      change guardedPhi ρ ℂ (ad D.L ℂ _ *ᵥ _) = guardedPhi ρ ℂ _ * guardedPhi ρ ℂ _ - guardedPhi ρ ℂ _ * guardedPhi ρ ℂ _
      rw [ad_mulVec_ratCast, complexify_ratCast2, complexify_ratCast2, complexify_ratCast2, linearExtension_ratCast, linearExtension_ratCast, linearExtension_ratCast, (r.2.2.2.1 u p).2 v q]
      exact (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (by rw [map_mul, map_mul]; rfl))) a p b q)
lemma killingMatrix_eq_map_intCast (R : Type) [CommRing R] : killingMatrix2 D.L R = (Int.castRingHom R).mapMatrix (killingMatrix2 D.L ℤ) := Matrix.ext fun _ _ => rfl
lemma trace_zero_on_real_span {u : Vec2 D.n ℚ} (h : ∀ x ∈ V, u ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0) : ∀ z ∈ degreeBlock V, permutationTags (countable_algebraicClosure_rat u) ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ z = 0 := fun _ m =>
  (toBilin'_apply' _ _ _).symm.trans (span_le_of_real_mem (W := LinearMap.ker (toBilin' (killingMatrix2 D.L ℂ) (permutationTags (countable_algebraicClosure_rat u)))) (fun x p =>
    (toBilin'_apply' _ _ _).trans (by
      simpa [killingMatrix_eq_map_intCast ℚ, killingMatrix_eq_map_intCast ℂ, mulVec, dotProduct, permutationTags, countable_algebraicClosure_rat] using congrArg (Rat.cast : ℚ → ℂ) (h x p))) m)
lemma killingMatrix_inv_via_adjugate (x : Vec2 D.n ℂ) : ((killingMatrix2 D.L ℤ).det : ℂ) • x = (Int.castRingHom ℂ).mapMatrix (killingMatrix2 D.L ℤ).adjugate *ᵥ killingMatrix2 D.L ℂ *ᵥ x := by
  rw [mulVec_mulVec, killingMatrix_eq_map_intCast ℂ, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
lemma rat_isInt_of_padic_norm_le_one (q : ℚ) (h : ∀ (l : ℕ) (_ : Fact l.Prime), ‖(q : ℚ_[l])‖ ≤ 1) : ∃ z : ℤ, q = z :=
  ⟨q.num, (Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l p c => by
    have := Fact.mk p
    exact (PadicInt.norm_int_lt_one_iff_dvd (q.den : ℤ)).not.1 (PadicInt.isUnit_iff.1 (PadicInt.isUnit_den q (h l this))).not_lt
      (Int.natCast_dvd_natCast.2 c))).symm⟩
lemma coordWeight {t β : ℕ} {z : ℂ} (h : t ∣ β) (m : t * z ∈ O) : β * z ∈ O := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, mul_right_comm]
  exact mul_mem m (natCast_mem O c)
lemma integral_bound_of_level {N : ℕ} (h : D.PrimePowerOrbitLocalSpec V N) : DualityCondition D.L O ((killingMatrix2 D.L ℤ).det.natAbs * N : ℕ) (degreeBlock V) := fun x m o i => by
  have k : ∀ j, N * (killingMatrix2 D.L ℂ *ᵥ x) j ∈ O := fun j => by
    obtain ⟨b, b1, b2⟩ := h.2 (Pi.single j 1)
    have := trace_zero_on_real_span b2 x m
    rw [show permutationTags (countable_algebraicClosure_rat ((N : ℚ) • matrixCentralizer (Pi.single j 1) - matrixCentralizer b)) = Pi.single j (N : ℂ) - intCastVec ℂ b from funext fun i => by
      by_cases e : i = j <;> simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer, intCastVec, e], sub_dotProduct, single_dotProduct, sub_eq_zero, killing_symm] at this
    exact this ▸ o _ (complexSpan_le_iff.1 le_rfl b b1) fun i => intCast_mem O _
  have e : N * ((killingMatrix2 D.L ℤ).det * x i) ∈ O := by
    rw [show (killingMatrix2 D.L ℤ).det * x i = _ from congrFun (killingMatrix_inv_via_adjugate x) i, mulVec, dotProduct, Finset.mul_sum]
    exact sum_mem fun j _ => by rw [mul_left_comm]; exact mul_mem (intCast_mem O _) (k j)
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc, mul_left_comm, Nat.cast_natAbs]
  rcases abs_choice (killingMatrix2 D.L ℤ).det with c | c <;> rw [c]
  exacts [e, by rw [Int.cast_neg, neg_mul, mul_neg]; exact neg_mem e]
lemma dualValuation {t : ℕ} (h : Siegel2.PrimePowerOrbitLocalSpec (ρ '' U) t) {x} (m : x ∈ degreeBlock U) (o : ∀ a ∈ degreeBlock U, IsIntegralMatrix2 O (guardedPhi ρ ℂ a) → (guardedPhi ρ ℂ x * guardedPhi ρ ℂ a).trace ∈ O)
    (i j : SymplecticIndex g) : t * guardedPhi ρ ℂ x i j ∈ O := by
  obtain ⟨B, ⟨u, p, e⟩, q⟩ := h.2 (single j i 1)
  have z : (((t : ℚ) • intToRat (single j i 1) - intToRat B).map (Rat.castHom ℂ) * guardedPhi ρ ℂ x).trace = 0 :=
    span_le_of_real_mem (W := LinearMap.ker (traceLinearMap (SymplecticIndex g) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ
      (((t : ℚ) • intToRat (single j i 1) - intToRat B).map (Rat.castHom ℂ)) ∘ₗ guardedPhi ρ ℂ)) (fun v s => by
      change trace (_ * guardedPhi ρ ℂ _) = 0
      rw [complexify_ratCast2, linearExtension_ratCast]
      exact (congrArg trace (Matrix.map_mul (f := Rat.castHom ℂ)).symm).trans ((AddMonoidHom.map_trace (Rat.castHom ℂ) _).symm.trans
        (by rw [q _ ⟨v, s, rfl⟩, map_zero]))) m
  have e' : guardedPhi ρ ℂ (permutationTags (countable_algebraicClosure_rat u)) = B.map (Int.cast : ℤ → ℂ) := by rw [complexify_ratCast2, linearExtension_ratCast, e, LinearGroup.ResidueSubspaceFamily.castReal_castRat_eq_castInt]
  rw [show ((t : ℚ) • intToRat (single j i 1) - intToRat B).map (Rat.castHom ℂ) = single j i (t : ℂ) - B.map (Int.cast : ℤ → ℂ) from
    Matrix.ext fun a b => by by_cases c : j = a ∧ i = b <;> simp [intToRat, single_apply, c], sub_mul, trace_sub, trace_single_mul,
    sub_eq_zero, trace_mul_comm, ← e'] at z
  exact (show t * guardedPhi ρ ℂ x i j = _ from z) ▸ o _ (Submodule.subset_span ⟨u, p, rfl⟩) fun a b => e' ▸ intCast_mem O _
lemma exists_finite_index_subgroup_dualityCondition (l1 : Siegel2.coefficientNorm2) (routing_lower_bound : Siegel2.GramDeterminantBounds) (hAuxInput13 : LinearGroup.SelfCorrespondencePreservesLeafSpace) (t1 : StabilizerFixesCentralizerModLevel) {l : ℕ} [Fact l.Prime] (P : Place2 l) (i : C.Support2 k y) (le : k ≤ k')
    (d : isAdmissible y U V) (r : Real D U ρ y τ) {m c₀ c t N : ℕ} (m0 : m ≠ 0) (hm : ∀ a, matrixCentralizer a ∈ U → ∃ A, intToRat A = (m : ℚ) • ρ (matrixCentralizer a))
    (aeval_mul_of_eigen : ∀ σ ∈ hgLe2 k', ∃ u v, C.GaloisCompatibleData σ y y u ∧ Siegel2.GaloisCompatibleData σ τ τ v ∧ Siegel2.CongruentMod 3 (v 3) 1 ∧ CongruenceCompatible U ρ u v)
    (op : ∀ N, 0 < N → ∃ k' : ComplexSubfield, FiniteDimensional ℚ k' ∧ ∀ σ ∈ hgLe2 k', ∃ v, Siegel2.GaloisCompatibleData σ τ τ v ∧ Siegel2.CongruentMod 3 (v 3) 1 ∧ Siegel2.CongruentMod N (v N) 1)
    (lc : ∀ β U (d : Loc D.L (SymplecticIndex g) c₀ P.O β U), d.SpannedByBounded → DualityCondition D.L P.O ((c.factorial * β) ^ c) U)
    (hTorsion16 : CenterSemisimpleSplitting D.L c₀ (degreeBlock (traceOrthogonalCenter y)) (degreeBlock V) (degreeBlock U) (hSignSq C k y P)) {e} (tor : DiagonalTorsion D.L P.O t (degreeBlock (traceOrthogonalCenter y)) (hSignSq C k y P) e) (down2 : D.PrimePowerOrbitLocalSpec V N)
    (B : ℕ) : ∃ (H : Subgroup (hgLe2 k')) (k₁ : ComplexSubfield), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ CutOutInWeight2 H k₁ ∧ ∀ k₂ b (β : ℕ), k' ≤ k₂ → CutOutInWeight2 H k₂ →
      b ≤ B → SubFamily U ρ τ k₂ b → t ∣ β → b ∣ β → m ∣ β → (killingMatrix2 D.L ℤ).det.natAbs * N ∣ β → DualityCondition D.L P.O ((c.factorial * β) ^ c) (degreeBlock U) := by
  classical
  obtain ⟨a, b, h⟩ := hom (l := l) l1 routing_lower_bound i le fun σ s => (aeval_mul_of_eigen σ s).elim fun _ h => h.imp fun _ h => ⟨h.2.1, h.2.2.1⟩
  obtain ⟨Φ, p1, p2⟩ : ∃ Φ : hgLe2 k' →* GL (Fin D.n) ℂ × GL (SymplecticIndex g) ℂ, (∀ σ, (Φ σ).1.1 = (a σ).map (matrix_point_norm_two_sided P)) ∧ ∀ σ, (Φ σ).2.1 = (b σ).map (matrix_point_norm_two_sided P) :=
    ⟨((matrix_point_norm_two_sided P).mapMatrix.toMonoidHom.comp a).toHomUnits.prod ((matrix_point_norm_two_sided P).mapMatrix.toMonoidHom.comp b).toHomUnits, fun _ => rfl, fun _ => rfl⟩
  let W := fun (Γ : Subgroup (GL (Fin D.n) ℂ × GL (SymplecticIndex g) ℂ)) (z : ℂ) => ∀ x ∈ degreeBlock U, IsIntegralMatrix2 P.O (guardedPhi ρ ℂ x) →
    z • guardedPhi ρ ℂ x ∈ Submodule.span P.O ((·.2.1) '' (Γ : Set (GL (Fin D.n) ℂ × GL (SymplecticIndex g) ℂ)))
  have hMulClosed : ∀ Γ z (c : P.O), W Γ z → W Γ (z * c) := fun Γ z c w x p q => by
    rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ c (w x p q)
  obtain ⟨Γ, ⟨g1, g2, π, hPiMem, hPiProp⟩, hMinimal14⟩ := (InvImage.wf (fun Γ => (Finset.range (B + 1)).filter fun t : ℕ => W Γ t) wellFounded_lt).has_min
    {Γ | Γ.relIndex Φ.range ≠ 0 ∧ Γ.relIndex Φ.range ≤ g + g + 1 ∧ ∃ π : ℂ, π ≠ 0 ∧ ∀ γ ∈ Φ.range, IsIntegralMatrix2 P.O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ}
    ⟨⊤, by simp, by simp, 1, one_ne_zero, fun _ _ _ => trivial⟩
  obtain ⟨j, hj⟩ := prod_mul_pow_eq_prod_updates P π⁻¹
  obtain ⟨k₁, f, o⟩ := op _ (blockProjectionMatrix (p := l) (j := j))
  refine ⟨Γ.comap Φ, k₁, (Γ.index_comap Φ).symm ▸ g1, (Γ.index_comap Φ).symm ▸ g2, ⟨f, fun σ s => hPiProp _ ⟨σ, rfl⟩ fun p q => ?_⟩,
    fun k₂ s β le' height_bound_of_offdiag hScope sp d1 d2 d3 hRange => lc β _ ⟨_, _, _, e, guardedPhi ρ ℂ, Φ.range, hTorsion16, ⟨tor.1, fun χ p q => coordWeight d1 (tor.2.1 χ p q), tor.2.2⟩,
      ⟨natCast_mem _ _, fun x p q j => coordWeight hRange (integral_bound_of_level down2 x p q j)⟩, ⟨rep_injOn_complexSpan r.2.2.1, fun x p => ⟨rep_bracket_compat r x p, fun o p' q => coordWeight d3 ?_,
        fun o p' q => coordWeight d2 (dualValuation sp.1 p o p' q)⟩⟩, ?_⟩ fun Γ' _ hOneLeI2 hAlphaLe hCapBound => ?_⟩
  · obtain ⟨v, v1, v2, v3⟩ := o σ s
    obtain ⟨w, e⟩ := exists_factor_of_reduction_eq ((blockStatement_reduction_eq l1 routing_lower_bound (h σ).2 v1 v2 j).trans ((Siegel2.ThetaAndLieBounds.congr_iff_reduce_eq.1 v3).trans ((map_one _).trans (map_one (hFlatRep j)).symm)))
    rw [p2, eq_add_of_sub_eq e, ← RingHom.mapMatrix_apply, map_add, map_one, add_sub_cancel_right]
    convert mul_mem hj (padicInt_image_mem_valuationSubring P (w p q)) using 1
    simp [mul_left_comm, mul_assoc]
  · obtain ⟨B, -, e⟩ := localShiftPoint hm
    rw [show m * guardedPhi ρ ℂ x p' q = _ from congrFun (congrFun (e x p).symm p') q, LinearGroup.ResidueSubspaceFamily.latticeMap_apply, Matrix.sum_apply]
    exact sum_mem fun i _ => mul_mem (o i) (intCast_mem _ _)
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨u, v, u1, v1, v2, huvEq⟩ := aeval_mul_of_eigen σ σ.2
    rw [p1, p2]
    exact ⟨fun _ _ => padicInt_image_mem_valuationSubring P _, fun _ _ => padicInt_image_mem_valuationSubring P _, fun x p => ⟨restrictedStabilizer P hAuxInput13 r.1 (h σ).1 p, fun q => sup_degreeBlock_le_comap P hAuxInput13 t1 d
      (fun z m => σ.2 z (le m)) (h σ).1 q, intertwines_on_degreeBlock P hAuxInput13 r.1 m0 hm (h σ).1 u1 (blockStatement_reduction_eq l1 routing_lower_bound (h σ).2 v1 v2) huvEq x p⟩⟩
  have w : W Γ s := height_bound_of_growth_and_placement P l1 routing_lower_bound sp fun σ m _ _ => ⟨_, (h ⟨σ, fun z p => m z (le' p)⟩).2, Submodule.subset_span ⟨_, height_bound_of_offdiag.2 _ m, p2 _⟩⟩
  change W Γ' β
  obtain ⟨q, hq⟩ := id d2
  rw [hq, Nat.cast_mul]
  refine hMulClosed Γ' s ⟨q, natCast_mem _ _⟩ (by_contra fun n => hMinimal14 Γ' ⟨hOneLeI2, hAlphaLe.trans (by simp), hCapBound⟩ (lt_of_le_not_ge (fun t p => ?_) fun p =>
    n (Finset.mem_filter.1 (p (Finset.mem_filter.2 ⟨Finset.mem_range_succ_iff.2 hScope, w⟩))).2))
  rw [Finset.mem_filter] at p ⊢
  obtain ⟨z, e | e⟩ := ValuationRing.cond (⟨s, natCast_mem _ _⟩ : P.O) ⟨t, natCast_mem _ _⟩
  exacts [⟨p.1, (show (s : ℂ) * z = t from congrArg Subtype.val e) ▸ hMulClosed _ _ z w⟩,
    (n ((show (t : ℂ) * z = s from congrArg Subtype.val e) ▸ hMulClosed _ _ z p.2)).elim]
lemma local_spec_transfer {N M : ℕ} (h : D.PrimePowerOrbitLocalSpec U N) (M0 : 0 < M) (u : ∀ l ∈ N.primeFactors, ∃ (_ : Fact l.Prime) (P : Place2 l), DualityCondition D.L P.O M (degreeBlock U)) :
    D.PrimePowerOrbitLocalSpec U M := ⟨M0, fun a => by
  obtain ⟨b, b1, b2⟩ := h.2 a
  have hPos13 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  have m := U.smul_mem (N : ℚ)⁻¹ b1
  have o : ∀ x ∈ U, (matrixCentralizer a - (N : ℚ)⁻¹ • matrixCentralizer b) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0 := fun x p => by
    rw [← inv_smul_smul₀ hPos13 (matrixCentralizer a), ← smul_sub, smul_dotProduct, b2 x p, smul_zero]
  choose z hz using fun i => rat_isInt_of_padic_norm_le_one (((M : ℚ) • (N : ℚ)⁻¹ • matrixCentralizer b) i) fun l hl => by
    by_cases c : l ∣ N
    · obtain ⟨_, P, u⟩ := u l (hl.out.mem_primeFactors c h.1.ne')
      have := u _ (Submodule.subset_span ⟨_, m, rfl⟩) (fun x p q => by
        have := trace_zero_on_real_span o x p
        rw [show permutationTags (countable_algebraicClosure_rat (matrixCentralizer a - (N : ℚ)⁻¹ • matrixCentralizer b)) = intCastVec ℂ a - permutationTags (countable_algebraicClosure_rat ((N : ℚ)⁻¹ • matrixCentralizer b)) from funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer, intCastVec],
          sub_dotProduct, sub_eq_zero] at this
        rw [← this]
        simp only [dotProduct, mulVec]
        exact sum_mem fun i _ => mul_mem (intCast_mem _ _) (sum_mem fun j _ => mul_mem (intCast_mem _ _) (q j))) i
      rw [← P.int, map_ratCast]
      simpa [permutationTags, countable_algebraicClosure_rat] using this
    rw [show ((M : ℚ) • (N : ℚ)⁻¹ • matrixCentralizer b) i = (M * b i : ℤ) / N by simp [matrixCentralizer]; ring, Padic.eq_padicNorm, padicNorm.div,
      (padicNorm.nat_eq_one_iff N).2 c, div_one]
    exact_mod_cast padicNorm.of_int (p := l) (M * b i)
  rw [← funext_iff] at hz
  exact ⟨z, (show _ = matrixCentralizer z from hz) ▸ U.smul_mem _ m, fun x p => by
    rw [← show _ = matrixCentralizer z from hz, ← smul_sub, smul_dotProduct, o x p, smul_zero]⟩⟩
lemma logDeriv2 (A : ℕ) {N : ℕ} (hPos13 : 0 < N) : (A + 1) ^ N.primeFactors.card ≤ (A + 1) ^ (A + 1) * N := by
  rw [← Finset.card_filter_add_card_filter_not (fun p => p < A + 1), pow_add]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right A.succ_pos ((Finset.card_le_card fun p h => Finset.mem_range.2
    (Finset.mem_filter.1 h).2).trans_eq (Finset.card_range _))) ((Finset.pow_card_le_prod _ id _ fun p h => not_lt.1
      (Finset.mem_filter.1 h).2).trans (Nat.le_of_dvd hPos13 ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        N.prod_primeFactors_dvd)))
def Control (Y : ℝ) (x e : ℕ) : Prop := (x : ℝ) ≤ Y ^ e
section
variable {Y : ℝ} {x x' e e' : ℕ} (hTwoLeY2 : 2 ≤ Y)
lemma Control.mul (h : Control Y x e) (h' : Control Y x' e') : Control Y (x * x') (e + e') := by
  rw [Control, Nat.cast_mul, pow_add]; exact mul_le_mul h h' x'.cast_nonneg (x.cast_nonneg.trans h)
lemma Control.pow (h : Control Y x e) (c : ℕ) : Control Y (x ^ c) (e * c) := by rw [Control, Nat.cast_pow, pow_mul]; exact pow_le_pow_left₀ x.cast_nonneg h c
lemma Control.of_dist_le2 (h : Control Y x e) (l : x' ≤ x) : Control Y x' e := (Nat.cast_le.2 l).trans h
include hTwoLeY2
lemma Control.constantLift (x : ℕ) : Control Y x x := (show (x : ℝ) ≤ 2 ^ x by exact_mod_cast x.lt_two_pow_self.le).trans (pow_le_pow_left₀ zero_le_two hTwoLeY2 x)
lemma Control.eq_zero_of_zsmul_eq_zero (h : Control Y x e) : Control Y (x + 2) (e + 2) := by
  have := one_le_pow₀ (n := e) (one_le_two.trans hTwoLeY2)
  rw [Control] at h ⊢
  rw [pow_add, Nat.cast_add, Nat.cast_two]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hTwoLeY2 2) (zero_le_one.trans this)]
lemma Control.fin (x0 : 0 < x) (h : Control (Y * 2 ^ x.primeFactors.card) x e) : Control Y x (e * 2 + (4 ^ e + 1) ^ (4 ^ e + 1)) := by
  have k : ((4 : ℝ) ^ e) ^ x.primeFactors.card ≤ Y ^ (4 ^ e + 1) ^ (4 ^ e + 1) * x := le_trans (by
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (logDeriv2 (4 ^ e) x0)) (mul_le_mul_of_nonneg_right (Control.constantLift hTwoLeY2 _) x.cast_nonneg)
  have := h.pow 2
  rw [Control, mul_pow, ← pow_mul, mul_comm _ (e * 2), pow_mul 2, mul_comm e, pow_mul 2, mul_comm 2, show (2 : ℝ) ^ 2 = 4 by norm_num,
    Nat.cast_pow, sq] at this
  refine le_of_mul_le_mul_right (this.trans ?_) (Nat.cast_pos.2 x0)
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left k (by positivity)
end

theorem global_construction_of_inputs (l1 : Siegel2.coefficientNorm2) (routing_lower_bound : Siegel2.GramDeterminantBounds) (base : Siegel2.ThetaBaseExistence) (a1 : Siegel2.NormalizedThetaGaloisExistence) (hThetaAux24 : Siegel2.ThetaAndLieBounds.ThetaStandardAndRational) (c2 : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (overflow_le_bucket_capacity : F.SpecialLieStructure)
    (minLie : F.MinimalLieDomainProperties) (t1 : StabilizerFixesCentralizerModLevel) (S : Scheme2) : GradedFamilyReduction S := fun pl hSurj12 re sp lc hAuxInput13 hExtStab aeval_mul_of_eigen ge tor fl D U₀ s => by
  classical
  obtain ⟨c₀, hSurj12⟩ := hSurj12 D
  obtain ⟨reWitness, re⟩ := re D
  obtain ⟨negWitness, hExtStab⟩ := hExtStab D
  obtain ⟨torWitness, tor⟩ := tor D U₀ s
  obtain ⟨cF, fl⟩ := fl D U₀ s
  choose alpha_coroot aeval_mul_of_eigen using aeval_mul_of_eigen D
  choose cS sp using sp
  choose lcDegree lc using fun g => lc D.n D.L (SymplecticIndex g) c₀ ⟨_, D.mem⟩
  obtain ⟨E, hE⟩ := Finite.exists_le fun p : Σ g : Fin (reWitness + 1), Fin (alpha_coroot g + 1) => ((lcDegree p.2).factorial + (torWitness + torWitness + (1 + alpha_coroot p.1 +
    (cF + 2) * alpha_coroot p.1 + (p.2 + p.2 + 1) + 2) * cS p.2 + (alpha_coroot p.1).factorial + ((killingMatrix2 D.L ℤ).det.natAbs + negWitness))) * lcDegree p.2
  refine ⟨E * 2 + (4 ^ E + 1) ^ (4 ^ E + 1), fun y hy k η i h U V d => ?_⟩
  have ex := (overflow_le_bucket_capacity D U y d.2.1.1).1
  have down2 := Nat.find_spec ex
  have hMinimal14 := fun M => Nat.find_min' ex (m := M)
  generalize Nat.find ex = N at down2 hMinimal14
  have hTwoLeRankAddEta : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) h.1)
  refine ⟨N, down2, Control.fin hTwoLeRankAddEta down2.1 ?_⟩
  obtain ⟨g₀, hGZeroSpec, ρ₀, τ₀, i₀, -, u₀, -⟩ := re y U V d
  obtain ⟨r, r1, r2⟩ := fl y hy k η i h U V g₀ ρ₀ τ₀ d u₀.re
  obtain ⟨g, g1, ρ, τ, i', k', u, le, f, dg, hm, aeval_mul_of_eigen⟩ := aeval_mul_of_eigen g₀ y k U N ρ₀ τ₀ i₀ r i u₀ r1 down2
  obtain ⟨N', n1, hNPrimeSpec⟩ := hExtStab y k η V i h d.1
  obtain ⟨p, t, _, p1, -, t0, t2, -, hRoutingBound2⟩ := tor y hy k η i h 0
  obtain ⟨p', t', _, p2, pp, hTPrimeLower, hTPrimeUpper, -, hRoutingBoundPrime⟩ := tor y hy k η i h p
  have := Fact.mk p1
  replace aeval_mul_of_eigen : ∀ σ ∈ hgLe2 k', ∃ u v, (S.C D).GaloisCompatibleData σ y y u ∧ Siegel2.GaloisCompatibleData σ τ τ v ∧ Siegel2.CongruentMod 3 (v 3) 1 ∧ CongruenceCompatible U ρ u v := fun σ m => by
    obtain ⟨_, u, q, -⟩ := exists_padic_rep_of_fixed_field (p := p) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z q => m z (le q)
    exact ⟨u, (aeval_mul_of_eigen σ u m q).imp fun _ h => ⟨q, h⟩⟩
  have hOverExtension : ∀ k₂, k' ≤ k₂ → FiniteDimensional ℚ k₂ → Over k₂ τ := fun k₂ l f => ⟨f, fun σ m =>
    (aeval_mul_of_eigen σ fun z q => m z (l q)).elim fun _ h => h.imp fun _ h => h.2.1⟩
  obtain ⟨-, s1, s2, hDomainSpec⟩ := hSurj12 y i.1
  have lm : V ⊔ U ≤ D.partner y := d.2.2.1.trans_le (le_sup_right.trans s1.ge)
  have key : ∀ l : N.primeFactors, ∃ (H : Subgroup (hgLe2 k')) (k₁ : ComplexSubfield), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ CutOutInWeight2 H k₁ ∧
      ∃ (_ : Fact l.1.Prime) (P : Place2 l), ∀ k₂ b, k' ≤ k₂ → CutOutInWeight2 H k₂ → b ≤ (Module.finrank ℚ k' * (g + g + 1) ^ N.primeFactors.card + 2) ^ cS g →
        SubFamily U ρ τ k₂ b → DualityCondition D.L P.O (((lcDegree g).factorial * (t * t' * b * (alpha_coroot g₀).factorial * ((killingMatrix2 D.L ℤ).det.natAbs * N') : ℕ)) ^ lcDegree g)
          (degreeBlock U) := fun l => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors l.2)
    obtain ⟨P⟩ := (pl l).1
    obtain ⟨b1, -, b2, -⟩ := ge D y k l P i U V d
    obtain ⟨t₁, e, d1, tr⟩ : ∃ t₁ : ℕ, ∃ e, t₁ ∣ t * t' ∧ DiagonalTorsion D.L P.O t₁ (degreeBlock (traceOrthogonalCenter y)) (hSignSq (S.C D) k y P) e := by
      by_cases c : l.1 = p
      exacts [(hRoutingBoundPrime l P (c.trans_ne pp.symm)).elim fun e h => ⟨t', e, dvd_mul_left _ _, h.1⟩,
        (hRoutingBound2 l P c).elim fun e h => ⟨t, e, dvd_mul_right _ _, h.1⟩]
    obtain ⟨H, k₁, h1, h2, h3, h4⟩ := exists_finite_index_subgroup_dualityCondition l1 routing_lower_bound hAuxInput13 t1 P i le d u.re (Nat.factorial_ne_zero _) hm aeval_mul_of_eigen
      (fun N => exists_field_trivial_level l1 routing_lower_bound base a1 hThetaAux24 c2 f1 (hOverExtension _ le_rfl f)) (lc g P.O) ⟨⟨(hDomainSpec V U d).1, (hDomainSpec V U d).2.1, b1,
        inf_le_left.trans (by rw [← d.2.2.1, degreeBlock_sup])⟩, ⟨fun a m b q => span_normalizes_of_le_centralizer inf_le_right a m b (by
          rwa [s1, ← d.2.2.1, degreeBlock_sup, degreeBlock_sup, ← sup_assoc]), span_normalizes_of_le_centralizer d.2.2.2.1⟩, s2, b2⟩ tr n1 _
    exact ⟨H, k₁, h1, h2, h3, this, P, fun k₂ b hExtension hBSpec hDeltaLe hTensorSpec => h4 k₂ b _ hExtension hBSpec hDeltaLe hTensorSpec (((d1.mul_right _).mul_right _).mul_right _)
      (((dvd_mul_left _ _).mul_right _).mul_right _) ((dvd_mul_left _ _).mul_right _) (dvd_mul_left _ _)⟩
  choose H k₁ h1 h2 h3 h4 using key
  have := fun l => (h3 l).1
  obtain ⟨k₂, le', height_bound_of_offdiag, hKTwoAux⟩ := exists_bounded_cutoff_field f1 (k₁ := ⨆ l, k₁ l) (Subgroup.index_iInf_ne_zero h1) ⟨inferInstance, fun σ m =>
    Subgroup.mem_iInf.2 fun l => (h3 l).2 σ fun z q => m z (le_iSup k₁ l q)⟩
  replace hKTwoAux := hKTwoAux.trans (Nat.mul_le_mul_left _ ((Subgroup.index_iInf_le H).trans (Finset.prod_le_pow_card _ _ _ fun l _ => h2 l)))
  rw [Finset.card_univ, Fintype.card_coe] at hKTwoAux
  obtain ⟨b, b1, b2⟩ := sp g k₂ τ _ (hOverExtension _ le' height_bound_of_offdiag.1) (endoRange_isFlat l1 u.re) (endoRange_le_partner overflow_le_bucket_capacity u ((minLie D U y).2 d.2.1).2.1 (le_sup_right.trans lm))
  replace b1 := b1.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hKTwoAux 2) _)
  have hInitialBound := b2.1.1
  have d0 := (Int.natAbs_pos (a := (killingMatrix2 D.L ℤ).det)).2 fun z => killing_det_ne_zero (R := ℚ) D.mem (by rw [killingMatrix_eq_map_intCast ℚ, ← RingHom.map_det, z, map_zero])
  have n0 := n1.1
  have o : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ one_le_two
  have hXLeMul := le_mul_of_one_le_right (zero_le_two.trans hTwoLeRankAddEta) o
  have hTwoLeY2 := hTwoLeRankAddEta.trans hXLeMul
  have hPrimeFactorsPowBound : Control _ (2 ^ N.primeFactors.card) 1 := (Nat.cast_pow _ _).trans_le ((le_mul_of_one_le_left (by positivity)
    (one_le_two.trans hTwoLeRankAddEta)).trans_eq (pow_one _).symm)
  have bp : ∀ a, Control _ (a ^ N.primeFactors.card) a := fun a => (one_mul a ▸ hPrimeFactorsPowBound.pow a :).of_dist_le2 (by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left a.lt_two_pow_self.le _)
  have up : ∀ {x e : ℕ}, (x : ℝ) ≤ _ ^ e → Control _ x e := fun h => h.trans (pow_le_pow_left₀ (zero_le_two.trans hTwoLeRankAddEta) hXLeMul _)
  refine le_trans (Control.of_dist_le2 (((Control.constantLift hTwoLeY2 _).mul (((((up (x := p * t) ((Nat.cast_mul p t).trans_le t2)).of_dist_le2 (Nat.le_mul_of_pos_left _ p1.pos)).mul
    ((up (x := p' * t') ((Nat.cast_mul p' t').trans_le hTPrimeUpper)).of_dist_le2 (Nat.le_mul_of_pos_left _ p2.pos))).mul (((((((up (e := 1) (by
      linarith [h.1, pow_one (Module.finrank ℚ k + η + 2)])).mul (bp _)).mul (((up r2).eq_zero_of_zsmul_eq_zero hTwoLeY2).pow _)).of_dist_le2 dg).mul (bp _)).eq_zero_of_zsmul_eq_zero hTwoLeY2).pow _ |>.of_dist_le2 b1)).mul
        (Control.constantLift hTwoLeY2 _) |>.mul ((Control.constantLift hTwoLeY2 _).mul (up hNPrimeSpec)))).pow _) (hMinimal14 _ (local_spec_transfer down2 (by positivity) fun l m => ?_)))
    (pow_le_pow_right₀ (one_le_two.trans hTwoLeY2) (hE ⟨⟨g₀, Nat.lt_succ_of_le hGZeroSpec⟩, g, Nat.lt_succ_of_le g1⟩))
  obtain ⟨_, P, q⟩ := h4 ⟨l, m⟩
  exact ⟨_, P, by
    rw [Nat.cast_pow, Nat.cast_mul]
    exact q k₂ b le' ⟨height_bound_of_offdiag.1, fun σ s => Subgroup.mem_iInf.1 (height_bound_of_offdiag.2 σ s) _⟩ b1 b2⟩

end PureShimura2.BinaryPolynomial2.Ab
