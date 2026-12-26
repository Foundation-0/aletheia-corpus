/- Reading edition
Makes the entry and kernel test bounds for endomorphisms explicit with exponents dominated
by fixed tower functions of a size parameter, then assembles them into explicit framework
statements.
-/

import P.SpecialPoints.A.ArithmeticBoundsForIntegralDescent
import P.SpecialPoints.P.PeriodAndThetaTransferConditions
import P.PureShimura.E.EndomorphismCentralizerBounds
import P.PureShimura.G.GrowthClassesForPeriodForms
import P.Siegel.L.LieSizeAndEntryBounds
import P.Siegel.C.CommutantAndKernelBounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.T
open Matrix Complex Siegel2 Siegel2.ThetaAndLieBounds Siegel2.ThetaAndLieBounds.T IntermediateField
open W (IsBoundedAlgebraic HasBoundedRepresentative)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] PureShimuraBounds2.A GrowthBounds.E
variable {g m N : ℕ} {τ τ' : CoordinateFamily g} {V : Fin m → MatrixFamily g ℤ}
theorem entry_bound_explicit {sizeBound12 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 sizeBound12) {c : ℝ} (hc : 0 < c) (scaleMatReal : g ≤ sizeBound12) (hCInvLe : c⁻¹ ≤ sizeBound12) : ∃ C ≤ PureShimuraBounds2.A 3 sizeBound12, ∀ (τ : CoordinateFamily g) (A : MatrixFamily g ℤ) (N : ℕ), IsReduced3 c τ → intToRat A ∈ rationalCentralizer τ → symplecticTrace A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  obtain ⟨c', β, hc', hBetaSpec⟩ := explicit_reduced_metric_bounds g c hc sizeBound12 exists_model_with_given_periods scaleMatReal hCInvLe
  obtain ⟨C, β', hCSpec⟩ := explicit_integer_entry_trace_bound (SymplecticIndex g) c' hc' _ (GrowthBounds.ScaleAtLeast65536.E exists_model_with_given_periods 2) (GrowthBounds.up (GrowthBounds.hMeetEstimate exists_model_with_given_periods scaleMatReal)) β
  refine ⟨⌈C⌉₊, PureShimuraBounds2.Ackermann2.le_triple_iterate_of_tower_bound exists_model_with_given_periods ((Nat.ceil_le.2 β').trans_eq (GrowthBounds.E_comp 5 2 sizeBound12)), fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, hFirstEq, hSecondEq, -⟩ := (complex_structure_properties g).1 τ r.1
  replace hFirstEq : _ = _ := hFirstEq
  have hJCast : intMatrixToReal2 (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have hJSq := J_squared (Fin g) ℝ
  have ad : ∀ A : MatrixFamily g ℤ, intMatrixToReal2 (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (intMatrixToReal2 A)ᵀ * J _ ℝ) := fun A => by
    rw [← hJCast, show (intMatrixToReal2 A)ᵀ = intMatrixToReal2 Aᵀ from rfl, ← intMatrixToReal_mul3, ← intMatrixToReal_mul3]
    exact Matrix.map_neg _ (by simp) _
  have k1_2 : ∀ A : MatrixFamily g ℤ, intToRat A ∈ rationalCentralizer τ → intToRat (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ rationalCentralizer τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [toR_intCast2, transpose_mul, transpose_mul] at this
    change _ = _
    rw [toR_intCast2, ad]
    have hJAnti : J (Fin g) ℝ * (hcLe2 τ)ᵀ + hcLe2 τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (hcLe2 τ)ᵀ * hJSq + hJSq * hcLe2 τ * J (Fin g) ℝ -
        J (Fin g) ℝ * hFirstEq * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (intMatrixToReal2 A)ᵀ * hFirstEq - hJAnti * (intMatrixToReal2 A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have k2 : ∀ A : MatrixFamily g ℤ, intToRat A ∈ rationalCentralizer τ → (extendModuli τ)⁻¹ * (intMatrixToReal2 A)ᵀ * extendModuli τ = intMatrixToReal2 (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := k1_2 A h
    rw [toR_intCast2] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (intMatrixToReal2 (-_)) hSecondEq.det_pos.ne'.isUnit, extendModuli, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -hJSq * (intMatrixToReal2 A)ᵀ * J (Fin g) ℝ * hcLe2 τ
  refine (hCSpec _ _ (N + 1) {A | intToRat A ∈ rationalCentralizer τ ∧ symplecticTrace A ≤ N} (hBetaSpec τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨k1_2 A a1, le_of_eq_of_le ?_ a2⟩, (k2 A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, k2 A hA.1, ← intMatrixToReal_mul3, ← toR_intCast2, T.trace_to_real2, intToRat_trace, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [symplecticTrace, symplecticTrace, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
theorem kernel_bound_explicit {sizeBound12 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 sizeBound12) (base : Siegel2.ThetaBaseExistence) (hGLe4 : LieSizeExponentBound) {c : ℝ} (hc : 0 < c) (scaleMatReal : g ≤ sizeBound12) (hCInvLe : c⁻¹ ≤ sizeBound12) : ∃ κ ≤ PureShimuraBounds2.A 12 sizeBound12, ∀ (τ : CoordinateFamily g) m (V : Fin m → MatrixFamily g ℤ) (N : ℕ), IsReduced3 c τ →
    (∀ k, intToRat (V k) ∈ rationalCentralizer τ ∧ symplecticTrace (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    hcLe2 τ ∈ Submodule.span ℝ (Set.range fun k => intMatrixToReal2 (V k)) → ∃ N', KernelTestBounds τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, hKappaLe16, en⟩ := entry_bound_explicit exists_model_with_given_periods hc scaleMatReal hCInvLe
  obtain ⟨b, hBoundLe7, Z⟩ := ThetaMatrixArithmetic.Z.effective_matrix_subspace_bounds ThetaMatrixArithmetic.trace_duality_and_real_span (SymplecticIndex g) _ (GrowthBounds.ScaleAtLeast65536.E exists_model_with_given_periods 1) (GrowthBounds.hMeetEstimate exists_model_with_given_periods scaleMatReal)
  replace hBoundLe7 := PureShimuraBounds2.Ackermann2.le_triple_iterate_of_tower_bound exists_model_with_given_periods (hBoundLe7.trans_eq (GrowthBounds.E_comp 2 1 sizeBound12))
  obtain ⟨κ, hCardBound19, H⟩ := hGLe4 g c hc sizeBound12 exists_model_with_given_periods scaleMatReal hCInvLe
  replace hCardBound19 := PureShimuraBounds2.Ackermann2.le_triple_iterate_of_tower_bound exists_model_with_given_periods hCardBound19
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun τ m V N r h1 h2 h3 => ?_⟩
  clear hKappaLe16 hBoundLe7 hCardBound19
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (local_uniformization g).2.1
  have ad : IsAdmissibleExtension (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (realSpan_inf local_uniformization _ _).ge ⟨a2, (s2 _).2 ((complex_structure_properties g).1 τ r.1).2.1⟩⟩
  have hPos13 : (0 : ℝ) ≤ N := N.cast_nonneg
  have scaled_C_zero_add_beta_le_C_zero_aux : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans scaled_C_zero_add_beta_le_C_zero_aux
  have t2 : ThetaMatrixArithmetic.Small2 (intStep 𝔰) ((N + 2) ^ b) := by
    convert (Z N hPos13).2.1 _ (theta_standard_rational complex_structure_properties base (dist2 complex_structure_properties) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * intToRat _ + intToRat _ * A = 0
    rw [← zero_sub, intToRat_sub, T.intToRat_J, show intToRat (0 : MatrixFamily g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, IsInfinitesimallySymplectic]
  obtain ⟨N', hScaled, hTag⟩ := (H _ τ ((block_lie_products_holds g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((doubleCoverPoly C 1 scaled_C_zero_add_beta_le_C_zero_aux).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, hScaled⟩,
    hTag.trans (T.up scaled_C_zero_add_beta_le_C_zero_aux (by positivity) (T.up scaled_C_zero_add_beta_le_C_zero_aux (by positivity) le_rfl b) κ)⟩
theorem explicit_descent_assembly (base : Siegel2.ThetaBaseExistence) (g1 : NormalizedThetaGaloisExistence) (hGLe4 : LieSizeExponentBound) : PureShimuraBounds2.Ackermann2.thetaFieldBoundFromCommutingSpan := fun g M c₁ hRelation3 ht => by
  have exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 c₁ := hRelation3.hundred_le_lam
  have hM := hRelation3.scaled_adjoint_product_nonneg
  have scaleMatReal := hRelation3.le_bound
  have hc : (0 : ℝ) < 1 / Siegel2.N.reduce2 g := one_div_pos.2 (by exact_mod_cast Siegel2.N.siegelConstant_pos g)
  have hCInvLe : (1 / Siegel2.N.reduce2 g : ℝ)⁻¹ ≤ c₁ := by rw [one_div, inv_inv]; exact_mod_cast hRelation3.red.2.2
  have hReduction : ∀ σ ∈ siegelProof g, ∃ γ : Siegel2.SubFamily g, IsReduced3 (1 / Siegel2.N.reduce2 g) (Siegel2.act2 γ.1 σ) := fun σ h => (hRelation3.red.1 σ h).imp fun _ => hRelation3.red.2.1 _
  have b := hRelation3.base
  generalize (1 / Siegel2.N.reduce2 g : ℝ) = c at hc hCInvLe hReduction b
  obtain ⟨M₂, hMTwo, g1⟩ := g1 g
  obtain ⟨C, hKappaLe16, en⟩ := entry_bound_explicit exists_model_with_given_periods hc scaleMatReal hCInvLe
  obtain ⟨κ, hBoundLe7, cs⟩ := kernel_bound_explicit exists_model_with_given_periods base hGLe4 hc scaleMatReal hCInvLe
  obtain ⟨C', hCardBound19, hCSpec2⟩ := field_degree_orbit_bound_proof gram_bounds (theta_standard_rational complex_structure_properties base (dist2 complex_structure_properties)) (ThetaMatrixArithmetic.paired_row_product_of_base_input ThetaMatrixArithmetic.exists_galois_enclosure_with_lifts) g M c _ b hM c₁ exists_model_with_given_periods hRelation3.le.1 hRelation3.le.2
  replace hCardBound19 := PureShimuraBounds2.Ackermann2.le_triple_iterate_of_tower_bound exists_model_with_given_periods hCardBound19
  have hIntegral : IsIntegral ℚ _ := ((isPrimitiveRoot_level hM).isIntegral (by positivity)).tower_top
  have hFinrankLe : Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ ≤ PureShimuraBounds2.A 3 c₁ := by
    have := hRelation3.le.1
    rw [adjoin.finrank hIntegral, ← Polynomial.cyclotomic_eq_minpoly_rat (isPrimitiveRoot_level hM) (by positivity), Polynomial.natDegree_cyclotomic]
    exact (Nat.totient_le _).trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  have hCOneLe : c₁ ≤ c₁ := le_rfl
  have hExponentBound5 : (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁ ≤ PureShimuraBounds2.A 30 c₁ := by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods
  have hFinrankPow : ∀ N, Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * (C' * ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4) ≤ (N + 2) ^ PureShimuraBounds2.A 30 c₁ :=
    fun N => by repeat' first | exact PureShimuraBounds2.Ackermann2.self_le_shifted_ack_pow exists_model_with_given_periods | exact PureShimuraBounds2.Ackermann2.criterion_of_coordinate_denominators (PureShimuraBounds2.Setup6.standardProductBasis ‹_›) | exact PureShimuraBounds2.Ackermann2.criterion_of_coordinate_denominators (PureShimuraBounds2.Setup6.up ‹_›) | exact PureShimuraBounds2.Ackermann2.criterion_of_coordinate_denominators (PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide)) | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Ackermann2.auxWidth exists_model_with_given_periods | apply PureShimuraBounds2.Ackermann2.mul_le_shifted_ack_pow exists_model_with_given_periods | apply PureShimuraBounds2.Ackermann2.cartan_form_lie_y exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods
  clear hKappaLe16 hBoundLe7 hCardBound19 hFinrankLe hCOneLe scaleMatReal hCInvLe
  have := adjoin.finiteDimensional hIntegral
  refine ⟨_, le_rfl, fun τ N ⟨hτ, U, hU, hs⟩ => ?_⟩
  generalize PureShimuraBounds2.A 30 c₁ = ω at hExponentBound5 hFinrankPow
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : MatrixFamily g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : MatrixFamily g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : MatrixFamily g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : EndomorphismLevelData N τ V := ⟨hτ, fun k => ⟨show _ = _ from toR_intCast2 (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [toR_intCast2]
      exact (intMatrixToReal_mul3 _ _).symm.trans ((congrArg intMatrixToReal2 (hA k).symm).trans (intMatrixToReal_mul3 _ _))) _ hs).eq⟩
  have hVComm : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.count2 (ι := Fin m × SymplecticIndex g × SymplecticIndex g) (C * (N + 1))
    (fun d (σ : CoordinateFamily g) => EndomorphismLevelData N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.huSpec3 hp
  obtain ⟨k₁, k1_2, k2⟩ := hCSpec2 τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ hMTwo dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := hReduction τ' mk.tgt
    obtain ⟨u', -, huSpec⟩ := (GaloisActionOnDomainPoints.galois_inverse_and_commutant complex_structure_properties g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.translateWitt mk.tgt huSpec (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.contract2 (GaloisActionOnDomainPoints.galois_inverse_and_commutant complex_structure_properties) mk
    obtain ⟨V'', p''⟩ := p'.translateWitt r.1 (fun n _ => (symplectic_near γ n).1) (fun n _ => ⟨1, (symplectic_near γ n).2.1⟩) fun φ h =>
      ⟨_, powAct γ mk.tgt h, fun n _ => (symplectic_near γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := hReduction τ hτ
  obtain ⟨N', n1, hConjBound⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨powAct γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [trace_form_eq_neg_trace, trace_form_eq_neg_trace, int_eq_of_forall_zmod_eq fun n _ => symplectic_trace_congr (symplectic_near γ n).2.1 (symplectic_near γ n).1 ((symplectic_near γ n).2.2 _) ((symplectic_near γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.inv_mul2 γ * V l - V l * T.inv_mul2 γ * V k + hVComm k l) * γ⁻¹.1) (by
      rw [T.periodComplexStructure_action gram_bounds γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (intMatrixToReal2 γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (intMatrixToReal2 γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (intMatrixToReal_mul3 _ _).trans (congrArg (· * _) (intMatrixToReal_mul3 _ _))⟩)
  replace n1 := (hComp11 gram_bounds lie_domain_transport g γ⁻¹ _).1 _ n1
  obtain ⟨l1, hRoutingLower, hTauEq, hRoutingCost⟩ := gram_bounds g
  rw [l1, l1, ← ((hRoutingCost _ (hRoutingLower γ).1).2 τ hτ).2.2 _ (hRoutingLower γ⁻¹).1, ← T.rat_matrix_mul, T.inv_mul2, rat_matrix_one, (hTauEq τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, scaled_C_zero_add_beta_le_C_zero_aux, -⟩ := ht τ k₁ N' k1_2 n1
  · have sc : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
    refine ⟨k₁, k1_2, k2.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sc)).trans (hFinrankPow N)), by positivity, s, s0,
      fun i => ⟨(hs i).1, W.CramerKernelSpan.mono (hs i).2 ?_⟩⟩
    have hPos13 : (0 : ℝ) ≤ N := N.cast_nonneg
    have scaled_C_zero_add_beta_le_C_zero_aux : (2 : ℝ) ≤ N + 2 := by linarith
    have hLogNonneg : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    refine (T.up scaled_C_zero_add_beta_le_C_zero_aux (by positivity) (le_trans ?_ (doubleCoverPoly _ _ scaled_C_zero_add_beta_le_C_zero_aux)) _).trans (pow_le_pow_right₀ (by linarith) hExponentBound5)
    have hCardLe : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      rw [pow_mul]
      exact le_trans (by exact_mod_cast sc) (pow_le_pow_left₀ (by positivity) (doubleCoverPoly (2 * C + 1) 1 scaled_C_zero_add_beta_le_C_zero_aux) _)
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    refine (mul_le_mul (Nat.cast_le.2 k2) y2 hLogNonneg (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCardLe C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel hVComm hs
    have le := scaled_C_zero_add_beta_le_C_zero_aux.trans (((local_uniformization g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)
theorem hTagSpec (hq : ∀ g M, 0 < M → ∀ T, T ∈ admissibleFamilies g M ↔ Siegel2.uniformHeightOrSubspace.IsCharacteristicCover T) (good : GrowthBounds.unipotentGrowth) (exists_scheme_bound_of_orthogonality : GrowthBounds.KernelAndDescentFromGrowthBounds) (eqn : GrowthBounds.ThetaRatioEquationsFromGrowthBounds) (ht : GrowthBounds.algebraicRelationHeightBound) :
    PureShimuraBounds2.Ackermann2.uniformSiegelLevelEstimates := fun g M hM hd => by
  have hRelation3 := good g M hM hd
  obtain ⟨e1, -⟩ := exists_scheme_bound_of_orthogonality g M _ hRelation3
  have lv : Siegel2.uniformHeightOrSubspace.logT g M := ⟨dvd_trans ⟨4, rfl⟩ hRelation3.dvd, ⟨_, hRelation3.grading_rep, hq g M hM⟩, hRelation3.is_galois_of_algebraic_alg_closed, _, e1⟩
  have h := ht g M _ lv ⟨hRelation3.mono (GrowthBounds.le_E 30 _), e1, (eqn g M _ hRelation3 lv).mono (GrowthBounds.up le_rfl)⟩
  rw [GrowthBounds.E_comp, GrowthBounds.E_comp] at h
  exact ⟨hRelation3.mono (GrowthBounds.up le_rfl), h⟩
end PureShimura2.SubdataAndModularForms.T
namespace PureShimura2.SubdataAndModularForms.U
open Matrix Complex
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient toR IsInfinitesimallySymplectic complex_structure_properties gram_bounds extendModuli thetaConstantAtLevel)
open W (realSquareMatrix reindexRat IsTrivialOn norm2 isIrreducibleDatum)
open EntrywiseAnalyticAt (blockMinGram domainActionMatrix)
open EntrywiseAnalyticAt.Y (grw transportCuspData chosenPoint_eq rational_action_mul indicatorWeight)
open EntrywiseAnalyticAt.P (integral_automorph_props)
open R (rhoLinear rho_linear_apply)
open H (idealUnit combinedVector G slashAction2 nilpotentExp blockMinGram_pos hTrivial)
open N (movesTo)
open ModularFunctionBounds.GradedRelations (mem_coefficientSpace_iff2 isAut_unipotent_real)
open scoped N.NilpotentOrbitDegeneration
theorem explicit_reduction_assembly (red : AdaptedPolynomialBasis) (sg : UniformGenusBound) (up : CongruenceLiftOfLevel) : PureShimuraBounds2.Ackermann2.coefficientNormByThetaPower := fun g M 𝒯 L₀ D r τ B q p b 𝒥 s h hH Γ Y k f L hf => by
  have M0 := L₀.1
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := exists_congruence_subgroup_lift up s h one_pos
  obtain ⟨R, -, hR⟩ := exists_coset_representatives4 (gradingRep_inf_mul L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using chart2 h hH L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.level2 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (transportCuspData idealUnit (isAut_unipotent_real z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, hEpsSpec⟩ := exists_lower_upper_bounds L₀
  obtain ⟨C₀, c1, e⟩ := hH.norm2
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, hPSpec⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ hPSpec
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, hEpsPrime⟩ := u _ d3.2
  have k1_2 := (s2 (transportCuspData idealUnit (isAut_unipotent_real d2) a) (act2 δ (act2 γ y)) ⟨t, t0, act2 δ x, Set.mem_image_of_mem _ a2, (EntrywiseAnalyticAt.Y.transport_shift_eq idealUnit (isAut_unipotent_real d2) a _).symm.subst
    (motive := fun Z => D.IsAdjointDomainShift Z _ _) (EntrywiseAnalyticAt.Y.shift_transport_automorph idealUnit (isAut_unipotent_real d2) a _ (a.hCompact2.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have k2 := (hEpsSpec _ (siegel_mem_action ε' (periodPoint_mem_siegel h m))).1 _ (s1 (transportCuspData idealUnit (isAut_unipotent_real d2) a))
  rw [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, ModularFunctionBounds.GradedRelations.normFromZero_action_eq H.dist_sq_le_of_segment (L.1 d3.1) m ((mem_coefficientSpace_iff2.1 hf).2 _ d3.1 _ m), hEpsPrime y m, H.normFromZero_sq] at k1_2
  rw [invariant_under_symplectic L₀ _ (periodPoint_mem_siegel h m)] at k2
  generalize periodDeterminant (Siegel2.act2 ε'.1 (τ y)) (S (transportCuspData idealUnit (isAut_unipotent_real d2) a)) = w at k1_2 k2
  haveI : Nonempty (Siegel2.LayeredIndex g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have hAtM := blockMinGram_pos m
  have n0 := (periodPoint_mem_siegel h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (norm_mul_pow_le (thetaConstantAtLevel M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos hAtM (p * k))
  calc _ = ‖f y‖ ^ 2 * blockMinGram D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * blockMinGram D y ^ (p * k) * (nu2 M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * blockMinGram D y ^ (p * k) * w ^ (b * k) * (nu2 M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (nu2 M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right k1_2 (by rw [nu2]; positivity)
    _ = |C'| * ‖thetaConstantAtLevel M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [nu2]; ring
    _ = _ := by rw [← e y (mem_trivialOn_one m)]; ring
end PureShimura2.SubdataAndModularForms.U
