/- Reading edition
Collects compatibility facts for rational reindexing, automorphism matrices under field
maps and inverses, congruence commutation with centralizers and scalar span membership,
showing limits of congruence sequences give integral automorphisms.
-/

import P.PureShimura.P.PadicLimitsOfIntegralGaloisMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix PureShimura2.L PureShimura2.GeometricPointStabilizers PureShimura2.E.Estimates31 PureShimura2.Top.U Module Filter Topology PureShimura2.LinearGroup
open PureShimura2.E.TorsionApproximation hiding ad_map_ringHom mapMatrix_mulVec
open scoped PureShimura2.E.TorsionApproximation
open E (ComplexSubfield absoluteGaloisGroup FormAlgebra toPadicSquareMatrix UniformResiduesBelowDepth)
open W (reindexRat AdmissibleExtension isIrreducibleDatum)
variable {l : ℕ} [Fact l.Prime] {n m r : ℕ} {L : LieLattice2 n} {S : Scheme2}
abbrev padicAlgebraMap (l : ℕ) [Fact l.Prime] : ℚ_[l] →+* isPrimrecApproximation l := algebraMap ℚ_[l] (isPrimrecApproximation l)
omit [Fact l.Prime] in
theorem reindexRat_mul (α : weights5 m n ℚ) (β : weights5 n r ℚ) (y : Vec2 r ℝ) : reindexRat (α * β) y = reindexRat α (reindexRat β y) :=
  (congrArg (· *ᵥ y) (ratMatrixToReal_mul α β)).trans (mulVec_mulVec _ _ _).symm
omit [Fact l.Prime] in
theorem reindexRat_integral_action (γ : IntGL n) (y : Vec2 n ℝ) : reindexRat (Transfer4.queryKey γ.1) y = act2 γ y := congrArg (· *ᵥ y) (E.LevelThreeApproximation.ratCast_intCast_eq_cast γ)
omit [Fact l.Prime] in
theorem isAutomorphismMatrix_map {K K' : Type} [Field K] [Field K'] (f : K →+* K') {g : SquareMatrix n K} (h : Lie.isAutomorphismMatrix L g) : Lie.isAutomorphismMatrix L (g.map f) :=
  ⟨h.1.map f.mapMatrix, isAut_map_ringHom f h.2⟩
omit [Fact l.Prime] in
theorem isAutomorphismMatrix_inv {K : Type} [Field K] {g : SquareMatrix n K} (h : Lie.isAutomorphismMatrix L g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ Lie.isAutomorphismMatrix L g⁻¹ :=
  have d := (isUnit_iff_isUnit_det g).1 h.1
  ⟨mul_nonsing_inv g d, nonsing_inv_mul g d, .of_mul_eq_one _ (nonsing_inv_mul g d), harm.inv2 h.2 (mul_nonsing_inv g d)⟩
omit [Fact l.Prime] in
theorem mono21 {D₀ D : Datum2} {ι N N' X X'} (h : AdmissibleExtension D₀ D ι N X) (a : N ≤ N') (b : X ≤ X') : AdmissibleExtension D₀ D ι N' X' :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans a, q.2.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Int.ofNat_le.2 b), h.2.2.2.2.2⟩
variable {D : Datum2} {U₀ 𝔱 : RationalSubspace D.n} {x y : Vec2 D.n ℝ} {k : ComplexSubfield} {p E : ℕ} {v : Transfer4.RulePiece p} {w : ℕ → IntGL D.n} {W : SquareMatrix D.n ℚ_[l]}
  {ε : SquareMatrix D.n (isPrimrecApproximation l)}
omit [Fact l.Prime] in
theorem congruence_commutes_with_centralizer2 (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) (C : D.ThetaFamilyData) {γ : IntGL D.n} (h : γ ∈ D.level2 3) (z : SquareMatrix D.n ℤ) (q : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z)
    (N : ℕ) (p : 0 < N) : sameValueAt N (γ.1 * z) (z * γ.1) :=
  eq_zero_of_posDef_conj D C _ _ _ (fun _ => γ.1) ((C.one _ (mem_connectedComponentIn D.mem) _ _).2 ⟨γ, h, rfl, fun _ _ => congr_refl2⟩) z q N p
theorem integralAut_of_congruence_limit (h : ∀ j, w j ∈ D.level2 3 ∧ sameValueAt (l ^ j) (w j).1 (w (j + 1)).1) (t : HasAdicLimit (fun j => (w j).1) W) : hHeightAux4 D.L W := by
  obtain ⟨W', t'⟩ := exists_limit_of_successive_congr (l := l) (x := fun j => (w j)⁻¹.1) fun j => by
    have := sameValueAt_mul2 (sameValueAt_mul2 (congr_refl2 (A := (w j)⁻¹.1)) (h j).2) (congr_refl2 (A := (w (j + 1))⁻¹.1))
    rw [Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one] at this
    exact sameValueAt_symm this
  exact heightAux_of_inverse (t.smooth_hypersurfaces_result fun j a => (((canonical_heights_holds3 D 3).1 _).1 (h j).1).1.1 a ▸ congr_refl2)
    (((t'.mul t).eq (.const 1) fun j => (w j).inv_mul ▸ congr_refl2).trans castLinearMap_one) t.rowSchedule t'.rowSchedule
theorem caseIndex_of_affine_system (h : LimitWitness S U₀ y k v E x w 𝔱 W) : HasAdicLimit (fun j => (w j).1) W := h.lim.congr fun _ => ratCast_intMap_eq_padicCast _
theorem affine_system_integralAut (h : LimitWitness S U₀ y k v E x w 𝔱 W) : hHeightAux4 D.L W := integralAut_of_congruence_limit (fun j => ⟨(h.hIgnore j).1, (h.hIgnore j).2.1⟩) (caseIndex_of_affine_system h)
theorem affine_system_uniformization (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) (h : LimitWitness S U₀ y k v E x w 𝔱 W) : CommutesWithGenerators D W :=
  uniformizationHoms_of_limit (caseIndex_of_affine_system h) fun z q j => congruence_commutes_with_centralizer2 eq_zero_of_posDef_conj (S.C D) (h.hIgnore j).1 z q _ (integerLogHeight j)
omit [Fact l.Prime] in
theorem isIrreducibleDatum_of_adicLift (h : SubdataAndModularForms.hasBoundedRepresentationData D) : isIrreducibleDatum D := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.cut.chartData2.1
theorem scalarSpan_le_of_mem {V : Set (Vec2 D.n ℚ_[l])} {N : centralizerSet D.n (isPrimrecApproximation l)} (h : ∀ a ∈ V, ε *ᵥ (padicAlgebraMap l ∘ a) ∈ N) : matrixImageSpan ε V ≤ N :=
  Submodule.span_le.2 fun _ ⟨a, u, e⟩ => e ▸ h a u
theorem mem_scalarSpan_of_mem {V : Set (Vec2 D.n ℚ_[l])} {a} (h : a ∈ V) : ε *ᵥ (padicAlgebraMap l ∘ a) ∈ matrixImageSpan ε V := Submodule.subset_span ⟨a, h, rfl⟩
theorem inv_mem_span_of_torus (c : ε ∈ adCentralizer D.L (isPrimrecApproximation l)) (e : D.lieCenter 𝔱 = 𝔱) (h : Lie.isAutomorphismMatrix D.L W) {a} (m : a ∈ matrixImageSpan ε (W.mulVec '' (indexMap2 '' (𝔱 : Set _)))) :
    (W.map (padicAlgebraMap l))⁻¹ *ᵥ a ∈ Submodule.span (isPrimrecApproximation l) (padicVal (isPrimrecApproximation l) '' (𝔱 : Set _)) := by
  rw [← mulVecLin_apply, ← Submodule.mem_comap]
  refine scalarSpan_le_of_mem ?_ m
  rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩
  rw [Submodule.mem_comap]
  obtain ⟨-, i, a'⟩ := isAutomorphismMatrix_inv (isAutomorphismMatrix_map (padicAlgebraMap l) h)
  rw [← e]
  refine mem_span_centralizer_of_ad_zero fun t' u' => ?_
  rw [← one_mulVec (padicVal _ t'), ← i, ← mulVec_mulVec, mulVecLin_apply, ← harm.monoElt a'.2, ← mulVec_ad_comm c, mapMatrix_mulVec, ← harm.monoElt (isAutomorphismMatrix_map (padicAlgebraMap l) h).2,
    show padicAlgebraMap l ∘ indexMap2 t = _ from map_ratVec _ t, ad_ratCast_eq_ratCastMatrix_ad, ratCastMatrix_mulVec, mem_centralizer_iff2.1 (e.ge u) t' u', show padicVal (isPrimrecApproximation l) 0 = 0 from funext fun _ => Rat.cast_zero,
    mulVec_zero, mulVec_zero, mulVec_zero]

theorem affine_system_statement (S : Scheme2) : ReductionImpliesDichotomy S := by
  intro hTwoMulDist algebraic_independence_witness reduction_data_exists loc padic_conjugation_assembly hCastVal hIndexedBound algRoot D₀ U₀ y k l _ ε selectionMatrix cr mt combinedGens hAux pr targetSpace I
  obtain ⟨k', p, v, E, x, w, 𝔱, W, subspace, a, ⟨a0, a1⟩, st, le, nz, relativeMass, l1, symplecticForm, ht, hEntrywise⟩ := algebraic_independence_witness D₀ U₀ y k l ε selectionMatrix cr mt combinedGens hAux pr
  refine or_iff_not_imp_left.2 fun ne => ?_
  have c := mem_centralizer_iff3.2 pr.2.1
  have kw := (affine_system_integralAut st).1
  obtain ⟨h, hSpec, hl⟩ := reduction_data_exists _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2 subspace (lt_of_le_of_ne (l1.trans inf_le_left) fun e => ne (eq_range_of_le c pr.1 pr.2.2 nz
    (relativeMass.trans_eq e) fun x => (l1 (e.ge ⟨x, rfl⟩)).2)) a (relativeMass a0) symplecticForm (fun e => nz (le_bot_iff.1 (relativeMass.trans_eq e)))
    (minpoly_separable_of_torus_conj st.pt.2.2.1 st.pt.2.2.2 (isAutomorphismMatrix_map (padicAlgebraMap l) kw) (inv_mem_span_of_torus c st.pt.2.2.2 kw a1)) hEntrywise
  refine ⟨subspace, a, h, hSpec, relativeMass, l1.trans inf_le_right, a0, ht, hl, fun pa => ?_⟩
  obtain ⟨D, ι, ε', t, W', 𝔥, 𝔰, h', Z, hLocalData, hLocalAux, gen⟩ := loc D₀ U₀ y k' l p v E x w 𝔱 W st ε subspace a h hSpec pr (le ▸ ⟨a0, a1⟩) (le ▸ nz)
    (le ▸ ne) (le ▸ relativeMass) (le ▸ relativeMass.trans (l1.trans inf_le_right)) hl pa
  obtain ⟨M, m1, hThreeLeM, hCoprime, hThreeDvd⟩ : ∃ M, M ∣ 15 ∧ 3 ≤ M ∧ M.Coprime l ∧ 3 ∣ M * l := by
    by_cases e : l = 3
    · exact ⟨5, by decide, by decide, by rw [e]; decide, by rw [e]; decide⟩
    · exact ⟨3, by decide, le_rfl, (Nat.coprime_primes Nat.prime_three Fact.out).2 (Ne.symm e), dvd_mul_right _ _⟩
  obtain ⟨hFirstPart, ⟨X₀, quarterMin⟩, pl, -⟩ := hLocalData.quarterMin
  have sl : Top.IsVariableOrZero D₀ := let ⟨_, E, p, a, _⟩ := selectionMatrix; ⟨E, p, a⟩
  obtain ⟨c₀, r, z, hw⟩ := hTwoMulDist D₀ cr D.n
  obtain ⟨⟨w₀, em, -⟩, -⟩ := hw D ι (X₀ + 3) 3 hFirstPart le_rfl (mono21 quarterMin (by omega) (by omega)) three_pos dvd_rfl (by omega)
  obtain ⟨-, t1, t2, hT1Spec, hT2Spec, -⟩ := hLocalData.hProps3
  obtain ⟨c₁, hz⟩ := algRoot D l M ε' hFirstPart hThreeLeM hCoprime hThreeDvd pl Z w₀ _ _ _ em (padic_conjugation_assembly D l M ε' hFirstPart hThreeLeM hCoprime hThreeDvd pl (.inr ⟨D₀, ι, X₀, sl, quarterMin⟩) hLocalAux)
    (t1 Z (.inr t2)).1 hT1Spec hT2Spec
  obtain ⟨c₂, he⟩ := hIndexedBound D₀ D ι sl cr
  obtain ⟨k₂, hAdjointPairs, hkAddTwo, hc⟩ := hCastVal D₀ U₀ y k' l p v E x w 𝔱 W st D ι ε' t W' 𝔥 𝔰 h' Z M hLocalData m1 hThreeLeM hCoprime hThreeDvd
  have hFirstPt := supported_on_mono st.pt.1 hAdjointPairs hkAddTwo.2.1
  have hSecondPt := supported_on_mono st.pt.2.1 hAdjointPairs hkAddTwo.2.1
  obtain ⟨η, hy⟩ := exists_integralSize hFirstPt
  obtain ⟨η', hx⟩ := exists_integralSize hSecondPt
  obtain ⟨X, xl, Γ, N, j, A, B, d, α₀, u₀, s0, lv, coordWeight, hProd5, hFourthRoots, left_projection_preserves_bracket, hPresentationDeg, hIntCastMulVec⟩ := hc ((c₂ + 1) * c₁ + c₂)
    (max (max η η') (finrank ℚ k₂ + E + p))
  rw [ge_iff_le, max_le_iff, max_le_iff] at xl
  have hTwoLeX : 2 ≤ X := s0.2.2.2.1
  obtain ⟨w', f, wl, coordForm, hCoordFormSpec, fa⟩ := he X Γ N _ A k₂ _ y p v E d s0 lv coordWeight (by
      rintro b (rfl | rfl)
      exacts [arithmeticAction_preserves_support (st.hIgnore _).1 hSecondPt (mono20 hx xl.1.2), ⟨hFirstPt, mono20 hy xl.1.1⟩]) hkAddTwo xl.2
    (Nat.Coprime.mul_left (st.chartData2.2.2.2.2.coprime_mul_right_right).symm (st.chartData2.2.2.2.2.coprime_mul_left_right.symm.pow_left j))
    (st.hIgnore j).2.2 hProd5 hFourthRoots (lt_of_le_of_lt (by gcongr <;> [linarith; omega]) left_projection_preserves_bracket)
  have := hz _ w' f B (gen M hThreeLeM hCoprime α₀ u₀) coordForm hCoordFormSpec fun s α u b hProd5 => by
    obtain ⟨γ, g, β, m, e⟩ := hIntCastMulVec s α u b hProd5
    obtain ⟨_, _, -, -, q⟩ := s0.2.2.2.2.2.2
    rw [← reindexRat_mul, ← Matrix.mul_assoc, e, reindexRat_mul, reindexRat_integral_action, coordForm.2 γ g _ ((q β (Finset.mem_insert_of_mem m)).1.2.2.2.1 y hFirstPt.1), fa β m,
      mul_zero]
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hOneLePow : (1 : ℝ) ≤ (N + X + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have y2 : (w' : ℝ) ≤ (N + X + 2) ^ c₂ := wl.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  refine hPresentationDeg.not_ge ((show (l : ℝ) ^ B ≤ (w' + 2) ^ c₁ by exact_mod_cast this).trans ?_)
  rw [pow_add, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (le_mul_of_one_le_right (by positivity) hOneLePow)
  rw [pow_succ]
  nlinarith
end PureShimura2.E7
