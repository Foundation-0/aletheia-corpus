/- Reading edition
Studies integer matrices commuting with a period point, rewriting their trace form,
transporting them along symplectic conjugation and bounding kernel tests polynomially in
the trace bound.
-/

import P.PureShimura.T.ThetaNonvanishingAndRationalCasts
import P.Siegel.S.SubfoliationAssembly
import P.AdditionalResults.T.TraceOrthogonalPolynomialBounds
import P.Siegel.T.ThetaLevelCongruences
import P.AdditionalResults.C.ComplexEmbeddingsAndFiniteOrbitBounds
import P.AdditionalResults.G.GaloisEnclosuresWithComplexExtensions
import P.Siegel.R.RealSpanUniformizationLemmas
import P.Siegel.T.TraceFormProjectionStructure
import P.Siegel.R.RealSpanAndSliceStructureOfLieDomains
import P.Siegel.L.LieDomainTransportBySymplecticConjugation
import P.Siegel.R.ReducedMetricComplexStructureBounds
import P.Siegel.T.TraceBoundForIntegerMatrixFamilies
import P.Siegel.P.ProjectionBoundFromMatrixEstimates

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.T
open Matrix Complex Siegel2 Siegel2.ThetaAndLieBounds Siegel2.ThetaAndLieBounds.T IntermediateField
open W (IsBoundedAlgebraic HasBoundedRepresentative)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g m N : ℕ} {τ τ' : CoordinateFamily g} {V : Fin m → MatrixFamily g ℤ}

structure EndomorphismLevelData (N : ℕ) (τ : CoordinateFamily g) (V : Fin m → MatrixFamily g ℤ) : Prop where
  pt : τ ∈ siegelProof g
  en : ∀ k, intToRat (V k) ∈ rationalCentralizer τ ∧ symplecticTrace (V k) ≤ N
  ce : ∀ A : MatrixFamily g ℤ, (∀ k, A * V k = V k * A) → intToRat A ∈ rationalCentralizer τ

theorem trace_form_eq_neg_trace (x : MatrixFamily g ℤ) : symplecticTrace x = -(xᵀ * J _ ℤ * x * J _ ℤ).trace := by
  rw [symplecticTrace, trace_mul_comm _ (J _ _)]
  simp only [mul_assoc]
theorem EndomorphismLevelData.translateWitt (h : EndomorphismLevelData N τ V) (h' : τ' ∈ siegelProof g) {u u' : ℕ → MatrixFamily g ℤ} (hInverse5 : ∀ n, 0 < n → CongruentMod n (u' n * u n) 1)
    (zero_add_shift_eq_mixed_add_zero : ∀ n, 0 < n → ∃ k : ℤ, CongruentMod n ((u n)ᵀ * J _ ℤ * u n) (k • J _ ℤ))
    (hIgnore : ∀ φ, intToRat φ ∈ rationalCentralizer τ → ∃ ψ, intToRat ψ ∈ rationalCentralizer τ' ∧ ∀ n, 0 < n → CongruentMod n (u n * φ) (ψ * u n)) :
    ∃ V' : Fin m → MatrixFamily g ℤ, EndomorphismLevelData N τ' V' := by
  classical
  choose V' v1 v2 using fun k => hIgnore _ (h.en k).1
  refine ⟨V', h', fun k => ⟨v1 k, ?_⟩, fun A' hA => (ThetaMatrixArithmetic.hK6 (SymplecticIndex g)).2 (rationalCentralizer τ') A' fun n hn => ?_⟩
  · refine le_of_eq_of_le ?_ (h.en k).2
    rw [trace_form_eq_neg_trace, trace_form_eq_neg_trace, int_eq_of_forall_zmod_eq fun n n0 => symplectic_trace_congr (zero_add_shift_eq_mixed_add_zero n n0).choose_spec (hInverse5 n n0) (v2 k n n0) (v2 k n n0)]
  have k2 : ∀ (t A : MatrixFamily g ℤ) i j, ((single j i 1 * t - t * single j i 1) * A).trace =
      (t * A - A * t) i j := fun t A i j => by rw [trace_commutator_mul2, trace_single_mul, one_smul]
  obtain ⟨e, he, H⟩ := (ThetaMatrixArithmetic.hK6 (SymplecticIndex g)).1 (Finset.univ.image fun p : Fin m × SymplecticIndex g × SymplecticIndex g =>
    single p.2.2 p.2.1 1 * V p.1 - V p.1 * single p.2.2 p.2.1 1)
  simp only [Finset.forall_mem_image, k2] at H
  have hp := Nat.mul_pos he hn
  obtain ⟨A₀, a1, a2⟩ := H n (u' (e * n) * A' * u (e * n)) fun p _ => by
    refine Nat.cast_mul (α := ℤ) e n ▸ (T.matrix_congr_iff_exists_smul.2 ?_ : CongruentMod (e * n) _ _) p.2.1 p.2.2
    have hFirstCond := T.matrix_congr_iff_exists_smul.1 (hInverse5 _ hp)
    have hStep53 := T.matrix_congr_iff_exists_smul.1 (v2 p.1 _ hp)
    have hFixed53 := congrArg (reduce2 (e * n)) (hA p.1)
    simp only [map_mul, map_one] at hFirstCond hStep53 hFixed53 ⊢
    have hSum8 := mul_eq_one_comm.1 hFirstCond
    generalize reduce2 (e * n) (u _) = a, reduce2 (e * n) (u' _) = a', reduce2 (e * n) (V _) = s, reduce2 (e * n) (V' _) = s',
      reduce2 (e * n) A' = b at *
    have f2 : s = a' * s' * a := by rw [mul_assoc, ← hStep53, ← mul_assoc, hFirstCond, one_mul]
    rw [f2]
    linear_combination (norm := noncomm_ring) a' * (s' * hSum8 * b - b * hSum8 * s' - hFixed53) * a
  obtain ⟨ψ, hPsi, hPsiSpec⟩ := hIgnore A₀ (h.ce _ fun k => (sub_eq_zero.1 (Matrix.ext fun i j => a1 (Finset.mem_univ (k, i, j)))).symm)
  refine ⟨ψ, hPsi, T.matrix_congr_iff_exists_smul.2 ?_⟩
  have f2 := congr_of_congr_mul_level (hPsiSpec _ hp)
  have hPrime := congr_of_congr_mul_level (hInverse5 _ hp)
  replace a2 := T.matrix_congr_iff_exists_smul.1 a2
  simp only [T.matrix_congr_iff_exists_smul, map_mul, map_one] at f2 hPrime a2
  rw [← mul_one (reduce2 n ψ), ← mul_eq_one_comm.1 hPrime, ← mul_assoc, ← f2, ← a2, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 hPrime,
    one_mul, mul_assoc, mul_eq_one_comm.1 hPrime, mul_one]

theorem powAct (γ : Siegel2.SubFamily g) (hτ : τ ∈ siegelProof g) {φ : MatrixFamily g ℤ} (h : intToRat φ ∈ rationalCentralizer τ) : intToRat (γ.1 * φ * γ⁻¹.1) ∈ rationalCentralizer (Siegel2.act2 γ.1 τ) := by
  change _ = _ at h ⊢
  rw [toR_intCast2] at h ⊢
  rw [T.periodComplexStructure_action gram_bounds γ hτ, intMatrixToReal_mul3, intMatrixToReal_mul3]
  linear_combination (norm := noncomm_ring) intMatrixToReal2 γ.1 * (hcLe2 τ * intMatrixToReal_inv_mul γ * intMatrixToReal2 φ - intMatrixToReal2 φ * intMatrixToReal_inv_mul γ * hcLe2 τ + h) * intMatrixToReal2 γ⁻¹.1
theorem symplectic_near (γ : Siegel2.SubFamily g) (n : ℕ) : CongruentMod n (γ⁻¹.1 * γ.1) 1 ∧ CongruentMod n (γ.1ᵀ * J _ ℤ * γ.1) ((1 : ℤ) • J _ ℤ) ∧
    ∀ φ, CongruentMod n (γ.1 * φ) (γ.1 * φ * γ⁻¹.1 * γ.1) :=
  ⟨T.matrix_congr_iff_exists_smul.2 (by rw [T.inv_mul2]), T.matrix_congr_iff_exists_smul.2 (by rw [SymplecticGroup.mem_iff'.1 γ.2, one_smul]),
    fun φ => T.matrix_congr_iff_exists_smul.2 (by rw [mul_assoc _ _ γ.1, T.inv_mul2, mul_one])⟩

theorem EndomorphismLevelData.huSpec3 (h : EndomorphismLevelData N τ V) (h' : EndomorphismLevelData N τ' V) : τ' = τ := by
  obtain ⟨𝔷, hOneLeZ2, dvd_of_hat_eq_zero⟩ := (local_uniformization g).2.2.2.1 (Set.range fun k => intToRat (V k))
  obtain ⟨hFirstCond, -, hSum8, -⟩ := (complex_structure_properties g).1 τ h.pt
  obtain ⟨hStep53, -, hFixed53, -⟩ := (complex_structure_properties g).1 τ' h'.pt
  have k := commute_of_mem_realSpan (𝔩 := 𝔷) (Z := hcLe2 τ) (Y := hcLe2 τ') (fun A hA => by
    obtain ⟨c, A', hc, e1⟩ := T.exists_int_multiple A
    refine ((rationalCentralizer τ).smul_mem_iff hc).1 (e1 ▸ h.ce A' fun k => T.intToRat_injective ?_)
    rw [T.rat_matrix_mul, T.rat_matrix_mul, e1, smul_mul_assoc, mul_smul_comm, (hOneLeZ2 A).1 hA _ ⟨k, rfl⟩])
    ((dvd_of_hat_eq_zero _).2 (by rintro _ ⟨k, rfl⟩; exact (h'.en k).1))
  refine (complex_structure_properties g).2.1 h'.pt h.pt ((hSum8.add hFixed53).isUnit.mul_left_cancel ?_)
  rw [extendModuli, extendModuli]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (hFirstCond - hStep53 - k)

theorem partitionEntropy (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℕ, ∀ (τ : CoordinateFamily g) (A : MatrixFamily g ℤ) (N : ℕ), IsReduced3 c τ → intToRat A ∈ rationalCentralizer τ → symplecticTrace A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  obtain ⟨c', hc', hCPrime⟩ := reduced_metric_and_complex_structure_bounds g c hc
  obtain ⟨C, hCBound⟩ := integer_entries_bounded_by_trace (SymplecticIndex g) c' hc'
  refine ⟨⌈C⌉₊, fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, hFirstCond, hSum8, -⟩ := (complex_structure_properties g).1 τ r.1
  replace hFirstCond : _ = _ := hFirstCond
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
        J (Fin g) ℝ * hFirstCond * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (intMatrixToReal2 A)ᵀ * hFirstCond - hJAnti * (intMatrixToReal2 A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have k2 : ∀ A : MatrixFamily g ℤ, intToRat A ∈ rationalCentralizer τ → (extendModuli τ)⁻¹ * (intMatrixToReal2 A)ᵀ * extendModuli τ = intMatrixToReal2 (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := k1_2 A h
    rw [toR_intCast2] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (intMatrixToReal2 (-_)) hSum8.det_pos.ne'.isUnit, extendModuli, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -hJSq * (intMatrixToReal2 A)ᵀ * J (Fin g) ℝ * hcLe2 τ
  refine (hCBound _ _ (N + 1) {A | intToRat A ∈ rationalCentralizer τ ∧ symplecticTrace A ≤ N} (hCPrime τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨k1_2 A a1, le_of_eq_of_le ?_ a2⟩, (k2 A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, k2 A hA.1, ← intMatrixToReal_mul3, ← toR_intCast2, T.trace_to_real2, intToRat_trace, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [symplecticTrace, symplecticTrace, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)

theorem abel (hV : ∀ k l, V k * V l = V l * V k) (h : hcLe2 τ ∈ Submodule.span ℝ (Set.range fun k => intMatrixToReal2 (V k))) :
    ∃ 𝔞 : Lie g, 𝔞.toSubmodule = Submodule.span ℚ (Set.range fun k => intToRat (V k)) ∧ hcLe2 τ ∈ Siegel2.project2 𝔞 ∧
      ∀ A ∈ 𝔞, ∀ B ∈ 𝔞, A * B - B * A = 0 := by
  have k : ∀ A ∈ Submodule.span ℚ (Set.range fun k => intToRat (V k)), ∀ B ∈ Submodule.span ℚ (Set.range fun k => intToRat (V k)),
      A * B - B * A = 0 := fun A hA B hB => sub_eq_zero.2 (Commute.span_left (by
    rintro _ ⟨k, rfl⟩
    exact Commute.span_right (by rintro _ ⟨l, rfl⟩; exact (T.rat_matrix_mul _ _).symm.trans ((congrArg intToRat (hV k l)).trans
      (T.rat_matrix_mul _ _))) B hB) A hA).eq
  refine ⟨⟨_, fun {A B} hA hB => Set.mem_of_eq_of_mem (k A hA B hB) (Submodule.zero_mem _)⟩, rfl, Submodule.span_le.2 ?_ h, k⟩
  rintro _ ⟨k, rfl⟩
  exact Set.mem_of_eq_of_mem (toR_intCast2 (V k)).symm (mem_real_span_iff_rho_add_central (Submodule.subset_span ⟨k, rfl⟩))

theorem kernel_test_bound (base : Siegel2.ThetaBaseExistence) (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ κ : ℕ, ∀ (τ : CoordinateFamily g) m (V : Fin m → MatrixFamily g ℤ) (N : ℕ), IsReduced3 c τ →
    (∀ k, intToRat (V k) ∈ rationalCentralizer τ ∧ symplecticTrace (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    hcLe2 τ ∈ Submodule.span ℝ (Set.range fun k => intMatrixToReal2 (V k)) → ∃ N', KernelTestBounds τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, en⟩ := partitionEntropy g hc
  obtain ⟨b, Z⟩ := ThetaMatrixArithmetic.Z.dvd_of_hat_eq_zero ThetaMatrixArithmetic.trace_duality_and_real_span ThetaMatrixArithmetic.Z.hOneLeZ2 (SymplecticIndex g)
  obtain ⟨κ, H⟩ := hGLe4 projection_structure_bounds (projection_bound_from_matrix_estimates complex_structure_properties estimates3 projection_structure_bounds inverse_weighted_coercivity dominance_closure_properties reduced_metric_and_complex_structure_bounds integer_entries_bounded_by_trace) ThetaMatrixArithmetic.Z.hOneLeZ2 g c hc
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, fun τ m V N r h1 h2 h3 => ?_⟩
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

theorem endomorphism_bound_assembly (base : Siegel2.ThetaBaseExistence) (gatherAt : Siegel2.AdaptedPolynomialBasis) (g1 : NormalizedThetaGaloisExistence) (ht : ThetaAndLieBounds.uniformHeightOrSubspace) : thetaHeightFromCommutingMatrices := fun g => by
  obtain ⟨c, hc, gatherAt⟩ := gatherAt g
  obtain ⟨M₀, m0, bs⟩ := base g c hc
  obtain ⟨M₁, m1, ht⟩ := ht g
  obtain ⟨M₂, hMTwoProp, g1⟩ := g1 g
  obtain ⟨C, en⟩ := partitionEntropy g hc
  obtain ⟨κ, cs⟩ := kernel_test_bound base g hc
  refine ⟨M₀ * M₁, by positivity, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := bs M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₁, ht⟩ := ht M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨C', hCBound2⟩ := zilber_pink_of_orthogonal_to_both gram_bounds (theta_standard_rational complex_structure_properties base (dist2 complex_structure_properties)) (ThetaMatrixArithmetic.paired_row_product_of_base_input ThetaMatrixArithmetic.exists_galois_enclosure_with_lifts) g M c 𝒯 b hM
  have hIntegral : IsIntegral ℚ _ := ((isPrimitiveRoot_level hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional hIntegral
  refine ⟨(Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁,
    fun τ hτ N U hU hs => ?_⟩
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
  obtain ⟨k₁, k1_2, k2⟩ := hCBound2 τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ hMTwoProp dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := gatherAt τ' mk.tgt
    obtain ⟨u', -, hInverse5⟩ := (GaloisActionOnDomainPoints.galois_inverse_and_commutant complex_structure_properties g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.translateWitt mk.tgt hInverse5 (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.contract2 (GaloisActionOnDomainPoints.galois_inverse_and_commutant complex_structure_properties) mk
    obtain ⟨V'', p''⟩ := p'.translateWitt r.1 (fun n _ => (symplectic_near γ n).1) (fun n _ => ⟨1, (symplectic_near γ n).2.1⟩) fun φ h =>
      ⟨_, powAct γ mk.tgt h, fun n _ => (symplectic_near γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := gatherAt τ hτ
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
  · refine ⟨Function.ne_iff.2 (exists_theta_ne_zero3 b hτ), s, s0, fun i => W.CramerKernelSpan.mono (hs i).2 ?_⟩
    have hPos13 : (0 : ℝ) ≤ N := N.cast_nonneg
    have scaled_C_zero_add_beta_le_C_zero_aux : (2 : ℝ) ≤ N + 2 := by linarith
    have hLogNonneg : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    refine T.up scaled_C_zero_add_beta_le_C_zero_aux (by positivity) (le_trans ?_ (doubleCoverPoly _ _ scaled_C_zero_add_beta_le_C_zero_aux)) _
    have hCardLe : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      have : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
      rw [pow_mul]
      exact le_trans (by exact_mod_cast this) (pow_le_pow_left₀ (by positivity) (doubleCoverPoly (2 * C + 1) 1 scaled_C_zero_add_beta_le_C_zero_aux) _)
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

end PureShimura2.SubdataAndModularForms.T
