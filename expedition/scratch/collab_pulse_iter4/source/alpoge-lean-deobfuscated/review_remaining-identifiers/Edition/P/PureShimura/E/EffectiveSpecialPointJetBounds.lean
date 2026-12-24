/- Reading edition
Proves effective bounded versions of the stabilizer differential system, diagonalization,
and jet size estimates at special points, assembling them into effective Wronskian jet
bounds.
-/

import P.PureShimura.T.ThetaLinearDependenceRelations

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.heightSubmodule.P
open Matrix Complex MvPolynomial HermitianTransfer.B PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.H PureShimura2.N.PowerSeriesHeightBounds Siegel2.FrobeniusProjectiveFiltration
open PureShimura2.LinearGroup (chartJetDet SL WronskianGaloisEquivariance WronskianNonvanishing)
open PureShimura2.LinearGroup.FunctionalRelations (eval_mvPolynomial_mem)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.FunctionalTranscendence.WronskianJacobian (matrixBlock det_matrixBlock)
open Siegel2.F (AlgNumbers embed2)
open PureShimuraBounds2.Setup6 (standardProductBasis up hundred_le_lam constantLift A_comp_eq_add ack_iterate_mono_index height_bound_mono6)
open PureShimuraBounds2.heightSubmodule (height_bound_iterate idealUnit mul_le_pow_add4 matchesActivity_rho weights_div IsPadicLimit height_bound_coord_div_coord height_bound_eval2 height_bound_det2 BoundedThetaWronskianData ValuedField HasBoundedDegreeAndSpanningSet IsPowerBounded2)
variable {D : Datum2} {C : D.ThetaFamilyData} {c : ThetaCoordinateChange D} {k : ℕ} {α : SquareMatrix D.n ℚ} {y : Vec2 D.n ℝ} {ζ z : ℂ} {A : Type} [CommRing A] [Algebra ℂ A]
  {R : PointedDifferentialAlgebra A c.N} {τ : relMatrix D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : ExponentVector c y R τ e B G ν)
  (a2 : Siegel2.F.GaloisTransitivity) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (cn : ProjectiveThetaImageInvariance) (lv : PureShimura2.F.CanonicalHeights2) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : PureShimura2.F.InertiaFiniteness)
  (wo : FunctionalTranscendence.BoundedWronskianPowerExpansion) (wz : WronskianNonvanishing) (disjoint_center : WronskianGaloisEquivariance) (sl : SL) (pc : LinearGroup.hasSizeBound) (hk : LinearGroup.ProjectiveHeightLaws) (w : HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) k) (g : ConjugationCompatible C c k ζ z) (h : D.IsSpecialPoint y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : exceptionRateNNReal C i₀ y ≠ 0) (hI : chartJetDet c (automorphyFactor4 C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * exceptionRateNNReal C i₀ y)⁻¹ • e ^ k)
include X a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he
variable {t : Fin (C.r 3) → relMatrix D} (ht : ∀ i, (t i).1 = exceptionRateNNReal C i) (a : D.EquivariantBasisChanges D α) (b : modularAction D α y = y) (ch : PureShimura2.N.BoundedFrobeniusPrime) (hAnalytic32 : EntrywiseAnalyticAt.automorphicFormsClosure)
  (complexDimension2 : F.IndependentFormCountBound) (pd : PureShimuraBounds2.heightSubmodule.boundedDerivationRelationStatement) {heightIndexData : ℕ} (J₀ : BoundedThetaWronskianData C c k heightIndexData ζ z y α)
include ht a b ch hAnalytic32 complexDimension2 pd J₀
theorem exists_effective_stabilizer_system : ∃ ψ, R.Sub ψ (G * ratMatrixToComplex α * B) ∧ ∃ l, l = (G * ratMatrixToComplex α * B).det ^ k ∧ (∀ i (f : relMatrix D), f.1 = exists_lattice_matrix_factorization α k (exceptionRateNNReal C i) →
    e' * τ f = l • ψ (e' * τ (t i))) ∧ PureShimuraBounds2.flagWeightsSatisfy (PureShimuraBounds2.A 9 heightIndexData) l ∧ l ≠ 0 ∧ ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u u' : Fin (C.r 3) → ι)
    (P : MvPolynomial ι ℂ) (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (Fintype.card ι ≤ PureShimuraBounds2.A 2 heightIndexData ∧ PureShimuraBounds2.productCoeff (PureShimuraBounds2.A 70 heightIndexData) P ∧
      ∀ t r, PureShimuraBounds2.productCoeff (PureShimuraBounds2.A 70 heightIndexData) (Q t r)) ∧
    (∀ t, PureShimuraBounds2.flagWeightsSatisfy (PureShimuraBounds2.A 9 heightIndexData) (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ i, Γ (u i) = e' * τ (t i) ∧ Γ (u' i) = l • ψ (e' * τ (t i))) ∧
    (∀ a t, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (I r)))) ∧
    ∃ J, (∀ r s, PureShimuraBounds2.flagWeightsSatisfy (PureShimuraBounds2.A 72 heightIndexData) (J r s)) ∧ (of fun r s => R.ev (aeval Γ (Q (u' (I r)) s))) = l • J ∧
      J * evalWronskianMatrix R ((fun i => e' * τ (t i)) ∘ I) = evalWronskianMatrix R ((fun i => e' * τ (t i)) ∘ I) * matrixBlock 1 0 (G * ratMatrixToComplex α * B) := by
  obtain ⟨ψ, s1, s2⟩ := X.sub α a b
  obtain ⟨M, -, -, f₁, -⟩ := exists_level_wronskian_automorphic c lv wo sl w a
  obtain ⟨ι, _, Γ, u, P, Q, p1, p2, hStep16, transpose_mul_killingForm_comm, hAux12⟩ := uniform_linear_dependence_bounded X a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he ht a b ch hAnalytic32 complexDimension2 pd J₀
  generalize G * ratMatrixToComplex α * B = T at s1 s2 ⊢
  have e1 : ∀ i (f : relMatrix D), f.1 = exists_lattice_matrix_factorization α k (exceptionRateNNReal C i) → e' * τ f = T.det ^ k • ψ (e' * τ (t i)) := fun i f q => by
    rw [he, smul_mul_assoc, smul_mul_assoc, s2 k (t i) f (by rw [q, ht]), map_smul, smul_comm]
  have e2 := fun i => transpose_mul_killingForm_comm (.inl i) _ (ht i)
  have hComponentSpec := fun i => transpose_mul_killingForm_comm (.inr i) ⟨_, (f₁ i).1⟩ rfl
  have hChainBound := fun i => (hComponentSpec i).trans (e1 i _ rfl)
  have hEvalMulOne : R.ev e' * exceptionRateNNReal C i₀ y = 1 := by
    rw [he, map_smul, map_pow, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ X.ne.1) h0)]
  have hEvalGammaDet : R.ev (Γ (u (.inr i₀))) = T.det ^ k := by rw [hChainBound, map_smul, (s1 _).1, map_mul, (X.ev _).1, ht, hEvalMulOne, smul_eq_mul, mul_one]
  have relativeMass : T.det ^ k ≠ 0 := by
    rw [← hEvalGammaDet, hComponentSpec, map_mul, (X.ev _).1]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hEvalMulOne) (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (det_ne_zero_of_equivariant cn a h.1)))
  refine ⟨ψ, s1, _, rfl, e1, hEvalGammaDet ▸ p2 _, relativeMass, ι, inferInstance, Γ, u ∘ .inl, u ∘ .inr, P, Q, p1, p2, hStep16, fun i => ⟨e2 i, hChainBound i⟩,
    fun a t => (hAux12 t).2 a, _, fun r s => ?_, (smul_inv_smul₀ relativeMass _).symm, ?_⟩
  · exact matchesActivity_rho J₀.sd.1.1 (idealUnit (PureShimuraBounds2.AlgebraicHeight.bounded_inv (hEvalGammaDet ▸ p2 _ : PureShimuraBounds2.flagWeightsSatisfy (PureShimuraBounds2.A 9 heightIndexData) _))) (by
      rw [of_apply, map_aeval14]; exact height_bound_eval2 J₀.sd.1.1 (up p1.1) (p1.2.2 _ _) fun t => idealUnit (p2 t))
  rw [smul_mul_assoc, inv_smul_eq_iff₀ relativeMass, ← eval_wronskian_comp_sub s1]
  ext r j
  refine Fin.cases ?_ (fun j => ?_) j
  · have := congrArg R.ev (hAux12 (u (.inr (I r)))).1
    simp only [map_mul R.ev (aeval _ _), hStep16, one_mul, map_sum, e2, hChainBound, map_smul] at this
    exact this.symm
  · have := congrArg R.ev ((hAux12 (u (.inr (I r)))).2 j)
    simp only [map_mul R.ev (aeval _ _), hStep16, one_mul, map_sum, e2, hChainBound, Derivation.map_smul, map_smul] at this
    exact this.symm
variable {O : ValuationSubring ℂ} {γ : O.ValueGroup} (gammaMatrix : 1 < γ)
  (hγ : ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → ratMatrixToComplex α *ᵥ v = μ • v → O.valuation μ = γ)
include gammaMatrix hγ
theorem exists_effective_diagonalization (hEightBlockHom : PureShimuraBounds2.heightSubmodule.SimultaneousDiagonalization) (sp : ⨆ μ, Module.End.eigenspace (ratMatrixToComplex α).mulVecLin μ = ⊤) : ∃ (P : SquareMatrix c.N ℂ) (Λ : Fin c.N → ℂ), P.det ≠ 0 ∧
    P⁻¹ * G * ratMatrixToComplex α * (B * P) = diagonal Λ ∧ (∀ a, PureShimuraBounds2.flagWeightsSatisfy (PureShimuraBounds2.A 30 (PureShimuraBounds2.A 72 heightIndexData)) (Λ a)) ∧
      ∀ i j, PureShimuraBounds2.flagWeightsSatisfy (PureShimuraBounds2.A 30 (PureShimuraBounds2.A 72 heightIndexData)) (evalWronskianMatrix (quarterMin R P) ((fun i => e' * τ (t i)) ∘ I) i j) := by
  obtain ⟨ψ, -, l, -, -, -, -, ι, _, Γ, u, u', P, Q, -, p2, -, transpose_mul_killingForm_comm, -, J, hFirstCond, -, hSum8⟩ :=
    exists_effective_stabilizer_system X a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he ht a b ch hAnalytic32 complexDimension2 pd J₀
  obtain ⟨P, Λ, p, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := hEightBlockHom _ _ J _ _ (hundred_le_lam J₀.sd.1.1) (standardProductBasis (by have := J₀.sd.2.2.2; have := w.1; omega)) hFirstCond
    (fun i => by have := idealUnit (k := 72) (p2 (u (I i))); rwa [(transpose_mul_killingForm_comm _).1] at this) (eval_wronskian_det_ne_zero X wo w h0 hI he ht) hSum8
    (eq_top_iff.2 fun ξ _ => by
      rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec]
      refine (sp.ge.trans (iSup_le fun μ v q => ?_ : _ ≤ Submodule.comap G.mulVecLin
        (⨆ μ, Module.End.eigenspace (G * ratMatrixToComplex α * B).mulVecLin μ))) (Submodule.mem_top (x := B *ᵥ ξ))
      refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.2 ?_)
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (X.slotDegree a b).2.2, ← mulVec_mulVec,
        show ratMatrixToComplex α *ᵥ v = μ • v from Module.End.mem_eigenspace_iff.1 q, mulVec_smul]) fun q => by
      obtain ⟨ξ, n, q⟩ := exists_mulVec_eq_zero_iff.2 q
      rw [sub_mulVec, sub_eq_zero, one_mulVec] at q
      exact gammaMatrix.ne ((map_one _).symm.trans (valuation_eigenvalue_compressed_eq X a b hγ n (q.trans (one_smul _ _).symm)))
  exact ⟨P, Λ, p, by rw [← nonsing_inv_mul_cancel_left _ (diagonal Λ) p.isUnit, ← cartanForm_map_one]; simp only [Matrix.mul_assoc], complement_mul_add,
    (basis_change_eval_wronskian R P _).symm ▸ theta_structure_properties⟩
theorem effective_jet_size_of_diagonalized (li : PureShimuraBounds2.heightSubmodule.DifferentialJetSizeBound) (kf : PureShimuraBounds2.heightSubmodule.boundedFieldGaloisStatement) {Λ : Fin c.N → ℂ} (d : G * ratMatrixToComplex α * B = diagonal Λ) (complement_mul_add : ∀ a, PureShimuraBounds2.flagWeightsSatisfy (PureShimuraBounds2.A 102 heightIndexData) (Λ a))
    (theta_structure_properties : ∀ i j, PureShimuraBounds2.flagWeightsSatisfy (PureShimuraBounds2.A 102 heightIndexData) (evalWronskianMatrix R ((fun i => e' * τ (t i)) ∘ I) i j)) :
    ∃ c ≤ PureShimuraBounds2.A 160 heightIndexData, ∀ M, N.SizeAtMost2 (ValuedField (PureShimuraBounds2.A 110 heightIndexData)) (R.towerCombinationSystem (fun i => e' * τ (t i)) M) (2 ^ (M + 2) ^ c) := by
  obtain ⟨ψ, s, l, -, -, l1, relativeMass, ι, _, Γ, u, u', P, Q, p1, p2, hStep16, transpose_mul_killingForm_comm, hAux12, J, -, hFirstCond, hSum8⟩ :=
    exists_effective_stabilizer_system X a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he ht a b ch hAnalytic32 complexDimension2 pd J₀
  have v : ∀ i, O.valuation (Λ i) = γ := fun i => valuation_eigenvalue_compressed_eq X a b hγ (ξ := Pi.single i 1) (by simp) (by
    rw [d, diagonal_mulVec_single, ← Pi.single_smul]; rfl)
  rw [d] at s hSum8
  have exists_model_with_given_periods := J₀.sd.1.1
  obtain ⟨k1_2, -, k2, -⟩ := kf _ (hundred_le_lam exists_model_with_given_periods (j := 110))
  have hOneLeZ2 := p1.1
  have dvd_of_hat_eq_zero : c.N ≤ heightIndexData := by have := J₀.sd.2.2.2; omega
  obtain ⟨m, f, H⟩ := li A _ R ι _ Γ (u ∘ I) (u' ∘ I) P Q l Λ _ (PureShimuraBounds2.A 120 heightIndexData) _ (hundred_le_lam exists_model_with_given_periods) (k1_2.up (A_comp_eq_add.trans_le (ack_iterate_mono_index (by decide))))
    (by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
    (Nat.factorial_pos _) (PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods (PureShimuraBounds2.Setup6.ad exists_model_with_given_periods (ack_iterate_mono_index (by decide)) (constantLift exists_model_with_given_periods (by decide)))) ⟨up p1.2.1.1, fun t r => up (p1.2.2 t r).1⟩
    (fun ν => ⟨k2 _ (idealUnit (p1.2.1.2 ν)), fun t r => k2 _ (idealUnit ((p1.2.2 t r).2 ν))⟩) (k2 _ (idealUnit l1)) (fun i => ⟨k2 _ (idealUnit (complement_mul_add i)), fun r => by
    rw [Function.comp_apply, (transpose_mul_killingForm_comm _).1]; exact k2 _ (idealUnit (theta_structure_properties r i.succ))⟩) (fun t => k2 _ (idealUnit (p2 t))) hStep16 hAux12 (fun w r => by
      rw [Function.comp_apply, Function.comp_apply, (transpose_mul_killingForm_comm _).1, (transpose_mul_killingForm_comm _).2, jets_smul, jet_comp_sub_diagonal s, mul_assoc]) fun w' n => by
    have hValuationProd : O.valuation (w'.map Λ).prod = γ ^ w'.length := by
      clear n
      induction w' with
      | nil => simp
      | cons i w ih => rw [List.map_cons, List.prod_cons, map_mul, ih, v, List.length_cons, pow_succ']
    refine left_ne_zero_of_mul (b := (evalWronskianMatrix R ((fun i => e' * τ (t i)) ∘ I)).det) ?_
    rw [← det_mul, show (of fun r s => R.ev (aeval Γ (Q ((u' ∘ I) r) s))) = l • J from hFirstCond, mul_smul, ← smul_sub, smul_mul_assoc,
      sub_mul, hSum8, smul_mul_assoc, one_mul, ← mul_one (_ • evalWronskianMatrix R _), smul_mul_assoc, ← mul_smul_comm, ← mul_sub, block_diagonal_eq_diagonal_cons,
      smul_one_eq_diagonal, diagonal_sub, det_smul, det_mul, det_diagonal]
    refine mul_ne_zero (pow_ne_zero _ relativeMass) (mul_ne_zero (eval_wronskian_det_ne_zero X wo w h0 hI he ht) (Finset.prod_ne_zero_iff.2 fun i _ q => ?_))
    have q := hValuationProd.symm.trans (congrArg O.valuation (sub_eq_zero.1 q))
    have := pow_lt_pow_right₀ gammaMatrix (show 1 < w'.length from n)
    rw [pow_one, q] at this
    revert this
    exact Fin.cases (fun q => gammaMatrix.not_gt (q.trans_eq (map_one _))) (fun i q => q.ne (v i).symm) i
  exact ⟨m, f.trans_eq A_comp_eq_add, fun M => (H M).imp fun _ q => ⟨q.1, q.2.1, fun x ⟨i, w, n, e⟩ => q.2.2 x ⟨u i, w, n, (transpose_mul_killingForm_comm i).1.symm ▸ e⟩⟩⟩
omit X w g h h0 hI he ht a b J₀ gammaMatrix hγ in
theorem effective_special_point_jet_bounds (ex : ExistsLocalDifferentialModel) (hEightBlockHom : PureShimuraBounds2.heightSubmodule.SimultaneousDiagonalization) (li : PureShimuraBounds2.heightSubmodule.DifferentialJetSizeBound) (sz : PureShimuraBounds2.heightSubmodule.WronskianJetSizeBound) (kf : PureShimuraBounds2.heightSubmodule.boundedFieldGaloisStatement) : PureShimuraBounds2.heightSubmodule.auxiliaryConstruction :=
    fun D C c k w heightIndexData ζ z y g₀ J₀ => by
  classical
  have g := J₀.levelProduct.1
  have h := J₀.sd.2.1.1
  have exists_model_with_given_periods := J₀.sd.1.1
  obtain ⟨hOneLeZ2, dvd_of_hat_eq_zero, hRLe⟩ : c.N ≤ heightIndexData ∧ k ≤ heightIndexData ∧ C.r 3 ≤ heightIndexData := by have := J₀.sd.2.2.2; omega
  obtain ⟨A, _, _, R₀, τ, e, B₀, G₀, x1, hCZeroAddBetaLe, hCubicConstLe, hDeltaLeBound, hNPos, hNLeT, hScaledHLe, hScaledCSqLe⟩ := ex D c y h.1
  have X₀ : ExponentVector c y R₀ τ e B₀ G₀ 1 :=
    ⟨x1, hCZeroAddBetaLe, ⟨hCubicConstLe, hDeltaLeBound⟩, ⟨hNPos, one_ne_zero⟩, hNLeT, fun k f w q => (one_smul _ _).trans (hScaledHLe k f w q), hScaledCSqLe⟩
  have hBase := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₀, h0⟩ : ∃ i, exceptionRateNNReal C i y ≠ 0 := Function.ne_iff.1 (hBase.model.ne y h.1)
  obtain ⟨I, hI⟩ : ∃ I, chartJetDet c (automorphyFactor4 C 3 ∘ I) y ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl hBase c y h.1).2
  obtain ⟨t, ht⟩ : ∃ t : _ → relMatrix D, ∀ i, (t i).1 = exceptionRateNNReal C i := ⟨fun i => ⟨exceptionRateNNReal C i, hBase.holomorphic i⟩, fun _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e', e' = (R₀.ev e ^ k * exceptionRateNNReal C i₀ y)⁻¹ • e ^ k := ⟨_, rfl⟩
  obtain ⟨a₀, b₀, sp, O, γ, gammaMatrix, hγ⟩ := J₀.hProd5
  obtain ⟨P, Λ, p, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := exists_effective_diagonalization X₀ a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he ht a₀ b₀ ch hAnalytic32 complexDimension2 pd J₀ gammaMatrix hγ hEightBlockHom sp
  rw [A_comp_eq_add] at complement_mul_add theta_structure_properties
  have X := X₀.quarterMin p
  replace he : e' = ((quarterMin R₀ P).ev e ^ k * exceptionRateNNReal C i₀ y)⁻¹ • e ^ k := he
  generalize quarterMin R₀ P = R, B₀ * P = B, P⁻¹ * G₀ = G, P.det * 1 = ν at X he cartanForm_map_one theta_structure_properties
  obtain ⟨c₁, f₁, H₁⟩ := effective_jet_size_of_diagonalized X a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he ht a₀ b₀ ch hAnalytic32 complexDimension2 pd J₀ gammaMatrix hγ li kf cartanForm_map_one complement_mul_add theta_structure_properties
  have hXProp := eval_wronskian_det_ne_zero X wo w h0 hI he ht
  have e0 := X.ne.1
  have hNe := X.ne.2
  have PD : ∀ α, D.EquivariantBasisChanges D α → modularAction D α y = y → ∃ ψ, R.Sub ψ (G * ratMatrixToComplex α * B) ∧ ∀ i (f : relMatrix D), f.1 = exists_lattice_matrix_factorization α k (exceptionRateNNReal C i) →
      e' * τ f = (G * ratMatrixToComplex α * B).det ^ k • ψ (e' * τ (t i)) := fun α a b => by
    obtain ⟨ψ, s, l, rfl, q, -⟩ := exists_stabilizer_differential_system X a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he ht a b
    exact ⟨ψ, s, q⟩
  choose ψ s1 s2 using PD
  obtain ⟨n, hn⟩ : ∃ n, n = (R.ev e ^ k * exceptionRateNNReal C i₀ y)⁻¹ := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ inv_ne_zero (mul_ne_zero (pow_ne_zero _ e0) h0)
  obtain ⟨z', hz⟩ : ∃ z', z' = z * n ^ ((c.N + 1) * k + 1) / (n ^ (c.N + 1) * ν) ^ k := ⟨_, rfl⟩
  have az : PureShimuraBounds2.flagWeightsSatisfy (PureShimuraBounds2.A 110 heightIndexData) z' := by
    obtain ⟨Q, weight_one, one_le_two_pow2, hQSpec33⟩ := J₀.levelProduct.2.2 I
    obtain ⟨M, k', -, -, -, -, -, -, -, hKProp, -⟩ := J₀.bounded_theta_product_expansions_of_setup
    have a1 : PureShimuraBounds2.flagWeightsSatisfy (PureShimuraBounds2.A 9 heightIndexData) (z * chartJetDet c (exceptionRateNNReal C ∘ I) y ^ k / exceptionRateNNReal C i₀ y ^ ((c.N + 1) * k + 1)) := by
      rw [hQSpec33 y h.1, div_eq_inv_mul, ← inv_pow, ← TranscendenceData.toFiltration_smul2 weight_one]
      exact height_bound_eval2 exists_model_with_given_periods ((Fintype.card_fin _).trans_le (standardProductBasis hRLe)) ⟨weight_one.totalDegree_le.trans (by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods), fun ν => height_bound_iterate (one_le_two_pow2 ν)⟩
        fun i => idealUnit (j := 1) (by have := height_bound_coord_div_coord exists_model_with_given_periods hKProp i i₀; rw [div_eq_inv_mul] at this; exact this)
    have := matchesActivity_rho exists_model_with_given_periods (idealUnit (k := 109) a1) (idealUnit (PureShimuraBounds2.AlgebraicHeight.bounded_inv (IsPadicLimit exists_model_with_given_periods (height_bound_det2 exists_model_with_given_periods ((Fintype.card_fin _).trans_le (by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)) theta_structure_properties) (standardProductBasis dvd_of_hat_eq_zero))))
    rw [inverseScale3 X wo w he ht, ← hn] at this
    convert this using 1
    replace hI : chartJetDet c (exceptionRateNNReal C ∘ I) y ≠ 0 := hI
    change _ = _ * ((_ * (_ * chartJetDet c (exceptionRateNNReal C ∘ I) y)) ^ k)⁻¹
    have hProdNe := mul_ne_zero (pow_ne_zero (c.N + 1) n0) hNe
    generalize n ^ (c.N + 1) * ν = μ, (c.N + 1) * k + 1 = j at hz hProdNe ⊢
    rw [hz, hn, inv_pow]
    simp only [mul_pow, ← pow_mul, mul_comm j k]
    field_simp
  rw [← hn] at he
  obtain ⟨k1_2, -, k2, -⟩ := kf _ (hundred_le_lam exists_model_with_given_periods (j := 110))
  have hHeightMono : ValuedField heightIndexData ≤ ValuedField (PureShimuraBounds2.A 110 heightIndexData) := PureShimuraBounds2.heightSubmodule.adjoin_bounded_elements_mono (standardProductBasis le_rfl)
  replace k2 := k2 _ az
  have m0 := Nat.factorial_pos (PureShimuraBounds2.A 110 heightIndexData + 1)
  have m1 : (PureShimuraBounds2.A 110 heightIndexData + 1).factorial ≤ PureShimuraBounds2.A 112 heightIndexData := PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods (PureShimuraBounds2.Setup6.ad exists_model_with_given_periods le_rfl (constantLift exists_model_with_given_periods (by decide)))
  replace k1_2 : HasBoundedDegreeAndSpanningSet _ (PureShimuraBounds2.A 250 heightIndexData) := k1_2.up (A_comp_eq_add.trans_le (ack_iterate_mono_index (by decide)))
  generalize (PureShimuraBounds2.A 110 heightIndexData + 1).factorial = m, ValuedField (PureShimuraBounds2.A 110 heightIndexData) = K at k1_2 k2 hHeightMono m0 m1 H₁
  obtain ⟨c₂, f₂, H₂⟩ := sz heightIndexData K c.N k exists_model_with_given_periods (by have := J₀.sd.2.2.2; omega)
  obtain ⟨c₀, f₀, H₀⟩ : ∃ c₀ ≤ PureShimuraBounds2.A 250 heightIndexData, IsPowerBounded2 c₀ fun W => (W + (2 * W ^ c₁ + m)) ^ c₂ :=
    ⟨(1 + (2 + 1 * c₁ + m + 1) + 1) * c₂, by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, (IsPowerBounded2.id2.add (((IsPowerBounded2.const 2).mul (IsPowerBounded2.id2.pow c₁)).add (.const m))).pow c₂⟩
  refine ⟨A, inferInstance, inferInstance, R, τ, e', K, c₀, t, X.dom, X.loc, fun q => ?_, ⟨k1_2, f₀⟩, fun f => (X.ev f).2, ht,
    ⟨I, (ev_wronskian_det_eq R _).trans_ne hXProp⟩, fun q M p => ?_⟩
  · have := congrArg R.ev (he.symm.trans q)
    rw [map_smul, map_pow, map_zero] at this
    exact mul_ne_zero n0 (pow_ne_zero _ e0) this
  obtain ⟨d₁, p₁, b₁, j₁⟩ := exists_bounded_denominator_of_sizeAtMost (H₁ (M + 1))
  have pp : 0 < d₁ * (q * m) := by positivity
  obtain ⟨d, u1, hDProp, hDSpec⟩ := H₂ A R _ {α // HasBoundedDenominator D q α ∧ modularAction D α y = y ∧ PureShimuraBounds2.heightSubmodule.extendedDegree (ValuedField heightIndexData) q g₀ α} (fun i => e' * τ (t i)) (fun α => ψ α α.2.1.1 α.2.2.1)
    (fun α => G * ratMatrixToComplex α.1 * B) z' M (2 * (M + q + 2) ^ c₁ + (q + m)) (fun α => s1 _ _ _) (sizeAtMost_of_isBoundedDatum pp (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (b₁.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
        (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)) (by
      rintro x (o | rfl | ⟨α, r, s, rfl⟩)
      · exact (j₁ x o).up (dvd_mul_right _ _) pp
      · exact isBoundedDatum.up k2 ⟨d₁ * q, by ring⟩ pp
      obtain ⟨l, l1, hLProp⟩ := α.2.2.2.up hHeightMono (B *ᵥ Pi.single s 1) (Λ s) (by
        rw [mulVec_mulVec, (X.slotDegree a₀ b₀).2.1, cartanForm_map_one, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul, ← Pi.single_smul]; rfl)
      have : (G * ratMatrixToComplex α.1 * B) *ᵥ Pi.single s 1 = l • Pi.single s 1 := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, hLProp, mulVec_smul, mulVec_mulVec, X.gb.1, one_mulVec]
      rw [show (G * ratMatrixToComplex α.1 * B) r s = l * (Pi.single s 1 : _ → ℂ) r from (congrFun (mulVec_single_one _ s) r).symm.trans (congrFun this r),
        Pi.single_apply]
      split_ifs
      · exact (mul_one l).symm ▸ isBoundedDatum.up l1 ⟨d₁ * m, by ring⟩ pp
      · exact (mul_zero l).symm ▸ isBoundedDatum_zero))
  have le : (2 : ℝ) ^ (M + (2 * (M + q + 2) ^ c₁ + (q + m)) + 2) ^ c₂ ≤ 2 ^ (M + q + 2) ^ c₀ :=
    pow_le_pow_right₀ one_le_two (le_of_eq_of_le (congrArg (· ^ c₂) (by ring)) (H₀ _ (by omega)))
  refine ⟨d, u1, hDProp.trans le, fun x o => (hDSpec x (o.imp_right ?_)).imp_right (And.imp_right fun q τ => (q τ).trans le)⟩
  rintro ⟨⟨f, α, a, weight_one, one_le_two_pow2, hQSpec33⟩, w', n', rfl⟩
  refine ⟨(⟨α, weight_one, one_le_two_pow2⟩, a), w', n', congrArg _ ?_⟩
  obtain ⟨M', -, d', f₂, -⟩ := exists_level_wronskian_automorphic c lv wo sl w weight_one.1
  have f₀ : ∀ i, D.IsAutomorphicForm M' k ((exceptionRateNNReal C ∘ a.1) i) := fun i => homogeneousCoeffs_of_level_dvd lv d' (automorphic_of_tuple_coord w (a.1 i))
  have tt : Subtype.val ∘ t = exceptionRateNNReal C := funext ht
  let w₁ : relMatrix D := ⟨_, (automorphic_wronskian c wo (hRowEq _ f₀ (f₂ a.2.2) a.2.1)).1⟩
  let w₂ : relMatrix D := ⟨_, (automorphic_wronskian c wo f₀).1⟩
  have e1 := X.dyadicScale he (Function.update (t ∘ a.1) a.2.1 ⟨_, (f₂ a.2.2).1⟩) w₁ (congrArg (chartJetDet c)
    ((Function.comp_update Subtype.val _ _ _).trans (by rw [← Function.comp_assoc, tt])).symm)
  have e2 := X.dyadicScale he (t ∘ a.1) w₂ (congrArg (chartJetDet c) (congrArg (· ∘ a.1) tt).symm)
  obtain rfl : f = z • (w₁ * w₂ ^ (k - 1)) := Subtype.ext hQSpec33
  refine Eq.trans ?_ (congrArg₂ (fun u v => z' • (u * v ^ (k - 1))) ((congrArg (fun F => (R.cVar F).det)
    ((congrArg (Function.update _ _) (s2 α weight_one.1 one_le_two_pow2.1 a.2.2 ⟨_, (f₂ a.2.2).1⟩ rfl).symm).trans
      (Function.comp_update (fun f => e' * τ f) (t ∘ a.1) _ _).symm)).trans e1) e2).symm
  change e' ^ ((c.N + 1) * k + 1) * τ (z • (w₁ * w₂ ^ (k - 1))) = _
  generalize (c.N + 1) * k + 1 = j at hz ⊢
  rw [he, smul_pow, ← pow_mul, mul_eq_add_pred_mul w.1, smul_pow, smul_mul_smul_comm, ← pow_succ', Nat.sub_add_cancel w.1, smul_smul, hz,
    div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) hNe)), map_smul, smul_mul_smul_comm, mul_comm z, map_mul, map_pow]
  exact congrArg _ (by ring)
end PureShimura2.heightSubmodule.P
