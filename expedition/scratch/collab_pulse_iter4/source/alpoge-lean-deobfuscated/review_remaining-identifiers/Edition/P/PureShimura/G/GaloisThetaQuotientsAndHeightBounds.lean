/- Reading edition
Transports Galois automorphisms fixing a suitable algebraic number across theta-function
quotients, then combines this with automorphy, model and counting inputs to bound heights
polynomially in the prime.
-/

import P.PureShimura.S.SupremumValuationsOfRelatedTuples
import P.SpecialPoints.A.AckermannGrowthAndDefinableCoordinates
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.centralizerSet
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.K PureShimura2.TangentSymplecticCorrespondence.Q Filter Topology IntermediateField
open Transfer4 (RulePiece digitIndex)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open W (IsBoundedAlgebraic ExplicitAbc AdmissibleExtension IntegralBoundedRelation)
open AlgebraicIdempotentExists.Q (le_of_mem_set valuation_le_sup_pow le_finrank_mul_of_valuation_le)
open PureShimuraBounds2 (flagWeightsSatisfy)
variable {D : Datum2} {C : D.ThetaFamilyData} {k R c : ℕ}

theorem finiteDimensional_adjoin_of_flagWeights {z : ℂ} (h : flagWeightsSatisfy R z) : FiniteDimensional ℚ ℚ⟮z⟯ ∧ Module.finrank ℚ ℚ⟮z⟯ ≤ R := by
  obtain ⟨P, p0, d, -, e⟩ := h
  have n : P.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 p0
  have r : Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) = 0 := (Polynomial.aeval_map_algebraMap ℚ z P).trans e
  have i : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨_, n, r⟩
  exact ⟨adjoin.finiteDimensional i, (adjoin.finrank i).trans_le
    ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z r) n).trans (Polynomial.natDegree_map_le.trans d))⟩
variable (C k) in
def levelPowerOperator (ζ : ℂ) : Prop := IsAlgebraic ℚ ζ ∧
  ∀ σ x x' x'' u u'' α β, σ ζ = ζ → D.EquivariantBasisChanges D α → D.EquivariantBasisChanges D β → C.GaloisCompatibleData σ x x' u → C.GaloisCompatibleData σ (H.modularAction D α x) x'' u'' → IsRationallyIntertwined u u'' α β →
    ∀ i j, σ (C.θ 3 (H.modularAction D α x) i / (D.idx5 (α.map Rat.cast) x ^ k * C.θ 3 x j)) =
      C.θ 3 (H.modularAction D β x') i / (D.idx5 (β.map Rat.cast) x' ^ k * C.θ 3 x' j)
theorem galois_transport_theta_quotient (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (fn : GaloisTransportOfHomomorphisms) (w : ∀ i, D.IsAutomorphicForm 3 k fun y => C.θ 3 y i) {ζ : ℂ} (z : levelPowerOperator C k ζ) (τ : ℂ ≃+* ℂ) (d β) (t : τ ζ = ζ)
    (t' : τ (C.ζ 3) = C.ζ 3) (h : IsBoundedIsogeny D D d β) : ∃ α, IsBoundedIsogeny D D d α ∧ ∀ y ∈ D.X, ∃ x ∈ D.X, ∀ i j,
      τ (Q.exists_lattice_matrix_factorization k β (C.θ 3 · i) y / C.θ 3 y j) = Q.exists_lattice_matrix_factorization k α (C.θ 3 · i) x / C.θ 3 x j := by
  obtain ⟨B, b⟩ := (absoluteHeight_iff.1 h).2.2.2.2.1
  have M0 : 0 < 3 * d ^ 2 := mul_pos three_pos (pow_pos h.1 2)
  obtain ⟨x₀, u, m, -⟩ := (C.ex 3 τ three_pos dvd_rfl t').1 _ EntrywiseAnalyticAt.P.base_point_mem_domain
  obtain ⟨A₀, -, l⟩ := C.lin _ _ _ _ _ M0 (dvd_mul_right _ _) m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  have k : ∀ y ∈ D.X, ∃ α A, IsBoundedIsogeny D D d α ∧ Transfer4.queryKey A = (d : ℚ) • α ∧ sameValueAt (3 * d ^ 2) A (u (3 * d ^ 2) * B * u' (3 * d ^ 2)) ∧ ∃ x ∈ D.X, ∀ i j,
      τ (Q.exists_lattice_matrix_factorization k β (C.θ 3 · i) y / C.θ 3 y j) = Q.exists_lattice_matrix_factorization k α (C.θ 3 · i) x / C.θ 3 x j := fun y q => by
    obtain ⟨x, s, s1, s2⟩ := (l y q).1
    obtain ⟨x', r, r1, r2⟩ := (l (translateWitt β y) (h.2.1.2 y q)).1
    obtain ⟨α, A, a1, a2, a3, hAlphaSpec⟩ := hIgnore fn h b s1 r1
    refine ⟨α, A, a1, a3, ?_, x, (C.wf _ _ _ _ s1).2.1, fun i j => by
      simp only [Q.exists_lattice_matrix_factorization, div_div]; exact z.2 τ y x x' s r β α t (hom_of_projective_height h) (hom_of_projective_height a1) s1 r1 a2 i j⟩
    have e1 := LinearGroup.congr_iff_reduce_eq2.1 (hAlphaSpec _ M0)
    have e2 := LinearGroup.congr_iff_reduce_eq2.1 (i _ M0)
    simp only [Matrix.map_mul, LinearGroup.congr_iff_reduce_eq2.1 s2, LinearGroup.congr_iff_reduce_eq2.1 r2, LinearGroup.congr_iff_reduce_eq2, Matrix.map_one _ (map_zero _) (map_one _)] at e1 e2 ⊢
    rw [e1, mul_assoc, mul_eq_one_comm.1 e2, mul_one]
  obtain ⟨α, A, a1, a2, a3, -⟩ := k _ EntrywiseAnalyticAt.P.base_point_mem_domain
  refine ⟨α, a1, fun y q => ?_⟩
  obtain ⟨α', A', c1, c2, hAlphaPrimeSpec, x, hXMem, hXSpec⟩ := k y q
  obtain ⟨γ, g, rfl⟩ := controlled_approx_of_same_point c1 a1 c2 a2 (LinearGroup.sameValueAt_trans hAlphaPrimeSpec (LinearGroup.sameValueAt_symm a3))
  exact ⟨x, hXMem, fun i j => by rw [hXSpec, slash_invariant_congruence cn (w i) g a1 hXMem]⟩

theorem heights_bounded_of_inputs (aut : Siegel2.F.domainAutomorphismProperties) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (sl : LinearGroup.SL) (hBridge3 : ModelValuationsAndHeights.ModelChartReductionBridge) (fn : GaloisTransportOfHomomorphisms) (hProd5 : ThetaCoordinateCompatibility)
    (exceptionRateNNReal : ∃ e w w' : ℕ, 0 < e ∧ 0 < w ∧ 0 < w' ∧ e + w + w' ≤ c ∧ ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧
      IsBoundedAlgebraic ((_root_.Real.log N + 2) ^ c) d ∧ ∀ α, AdmissibleExtension D D α N ((killingMatrix2 D.L ℤ).det.natAbs + 3) → (∀ i k, (α i k).den ∣ N) → ∃ j, D.IsHolomorphicAtIdentity j ∧
        ExplicitAbc D.X ((_root_.Real.log N + 2) ^ c) d w w' (fun y i => j y * C.θ 3 (W.reindexRat α y) i ^ e) (C.θ 3))
    (hZetaBounded : flagWeightsSatisfy R (C.ζ 3)) (nm' : ∀ k, (∀ i, D.IsAutomorphicForm 3 k fun y => C.θ 3 y i) → ∃ ζ, flagWeightsSatisfy R ζ ∧ levelPowerOperator C k ζ)
    (p : ℕ) [Fact p.Prime] (v : RulePiece p) (j : ℕ) (l : 2 < p) : HeightBounded C v j ((j * p + 2) ^ (2 * (R * R) + 2 + c)) := by
  obtain ⟨e₀, w, w', e0, baseIndicator, hWidthBound, -, t⟩ := exceptionRateNNReal
  obtain ⟨k, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨ζ, hZetaPrim, hZetaProp⟩ := nm' k (homogeneousCoefficients_component wt)
  obtain ⟨f1, n1⟩ := finiteDimensional_adjoin_of_flagWeights hZetaPrim
  obtain ⟨f2, hNorm⟩ := finiteDimensional_adjoin_of_flagWeights hZetaBounded
  have hn : (Module.finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮C.ζ 3⟯) : ℝ) ≤ R * R := by
    exact_mod_cast (finrank_sup_le _ _).trans (Nat.mul_le_mul n1 hNorm)
  refine ⟨k, homogeneousCoefficients_component wt, fun β h y m y' m' => ?_⟩
  obtain ⟨d, d1, d2, t⟩ := t _ h.1
  have hThreeLeP : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have num := scale2 (t := j * p + 2) (le_add_of_nonneg_left (by positivity)) 0 (2 * (R * R) + 2) c
  rw [Nat.cast_zero, add_zero, zero_add, one_mul] at num
  have hB : (_root_.Real.log (p ^ j : ℕ) + 2) ^ c ≤ (j * p + 2 : ℝ) ^ c :=
    pow_le_pow_left₀ (add_nonneg (_root_.Real.log_natCast_nonneg _) zero_le_two) (by
      rw [Nat.cast_pow, _root_.Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left (_root_.Real.log_le_self p.cast_nonneg) (j.cast_nonneg (α := ℝ))]) c
  have hOneLePow2 : 1 ≤ (j * p + 2 : ℝ) ^ c := one_le_pow₀ (le_add_of_nonneg_of_le (by positivity) one_le_two)
  replace d2 := W.CramerKernelSpan.mono d2 hB
  generalize (j * p + 2 : ℝ) ^ c = B at num d2 hOneLePow2
  obtain ⟨σ, s1, s2⟩ : ∃ σ : ℂ ≃+* ℂ, (∀ x ∈ ℚ⟮ζ⟯ ⊔ ℚ⟮C.ζ 3⟯, σ x = x) ∧ _root_.Real.exp (-(R * R * B + 1)) < v.ν (σ d) := by
    by_contra q
    have := le_finrank_mul_of_valuation_le aut _ v d1 d2 fun σ a => not_lt.1 fun b => q ⟨σ, a, b⟩
    linarith [mul_le_mul_of_nonneg_right hn (zero_le_one.trans hOneLePow2)]
  obtain ⟨v', hvExt⟩ := exists_twist_by_automorphism v σ
  obtain ⟨α, a, hAlphaProp⟩ := galois_transport_theta_quotient cn fn (homogeneousCoefficients_component wt) hZetaProp σ.symm _ β
    (σ.symm_apply_eq.2 (s1 _ (le_sup_left (a := ℚ⟮ζ⟯) (mem_adjoin_simple_self _ _))).symm)
    (σ.symm_apply_eq.2 (s1 _ (le_sup_right (a := ℚ⟮ζ⟯) (mem_adjoin_simple_self _ _))).symm) h
  obtain ⟨x, q, e⟩ := hAlphaProp y m
  obtain ⟨x', q', e'⟩ := hAlphaProp y' m'
  obtain ⟨J, hJ, t1, t2⟩ := t α (height_bound_and_den_dvd a).1 (height_bound_and_den_dvd a).2
  obtain ⟨A, hA⟩ := rowSchedule (v := v') cn sl hProd5 wt a
  have hSupMul : ∀ (s : ℂ), ∀ y ∈ D.X, ⨆ i, v'.ν (s * C.θ 3 y i ^ e₀) = v'.ν s * digitIndex C v' y ^ e₀ := fun s y m => by
    obtain ⟨-, i, r⟩ := pos_valuation (C := C) v' m
    have : Nonempty (Fin (C.r 3)) := ⟨i⟩
    simp only [map_mul, map_pow]
    exact le_antisymm (ciSup_le fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v'.ν.nonneg _) (theta_val_le_max v' y i) _) (v'.ν.nonneg _))
      (r ▸ le_ciSup (f := fun i => v'.ν s * v'.ν (C.θ 3 y i) ^ e₀) (Set.finite_range _).bddAbove i)
  have o : v'.ν d ^ 2 * translationRatio C k α x v' ^ (e₀ * w) ≤ translationRatio C k α x' v' ^ (e₀ * w) := sq_mul_le_of_two_sided_bound (C := C) (v := v') hBridge3
    (f := fun y => J y ^ w * D.idx5 (ratMatrixToComplex α) y ^ (k * (e₀ * w))) ((ModelValuationsAndHeights.K.holomorphicAtIdentitySubalgebra D).mul_mem
      ((ModelValuationsAndHeights.K.holomorphicAtIdentitySubalgebra D).pow_mem hJ _) ((ModelValuationsAndHeights.K.holomorphicAtIdentitySubalgebra D).pow_mem (EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth cn _).1 _)) (R := fun y => translationRatio C k α y v' ^ (e₀ * w)) (A := A ^ (e₀ * w))
    (e := e₀ * w) (e' := w') (v'.ν.pos d1) (fun y m => by
      have r := coord_ratio_pos (C := C) (k := k) (v := v') cn a m
      have hFirstEst := valuation_sup_pow_le_of_relation v' t1 baseIndicator hWidthBound m
      have hSecondEst := valuation_sup_pow_le_of_relation v' t2 hWidthBound baseIndicator m
      rw [hSupMul _ (W.reindexRat α y) (a.2.1.2 y m)] at hFirstEst hSecondEst
      have hMPos := v'.ν.pos (factor_ne_zero_and_cocycle cn a m).1
      have hNuMem := (pos_valuation (C := C) v' m).1
      have e1 : v'.ν (J y ^ w * D.idx5 (ratMatrixToComplex α) y ^ (k * (e₀ * w))) * translationRatio C k α y v' ^ (e₀ * w) * digitIndex C v' y ^ (e₀ * w) =
          (v'.ν (J y) * digitIndex C v' (translateWitt α y) ^ e₀) ^ w := by
        rw [translationRatio, div_pow]
        simp only [map_mul, map_pow, mul_pow, ← pow_mul]
        field_simp
      rw [e1]
      exact ⟨pow_pos r _, pow_le_pow_left₀ r.le (hA y m).1 _, by rw [← mul_pow]; exact one_le_pow₀ (hA y m).2, hFirstEst, hSecondEst⟩) q q'
  have r1 := translationRatio_le_of_valuation_eq (k := k) (v := v) (v' := v') cn h a m q fun i j => by rw [hvExt, ← e, σ.apply_symm_apply]
  have r2 := translationRatio_le_of_valuation_eq (k := k) (v := v') (v' := v) cn a h q' m' fun i j => by rw [hvExt, ← e', σ.apply_symm_apply]
  have hDenBound := coord_ratio_pos (C := C) (k := k) (v := v') cn a q'
  have hOneLe : 1 ≤ (p : ℝ) ^ (j * p + 2) ^ (2 * (R * R) + 2 + c) * v'.ν d ^ 2 := by
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (_root_.Real.exp_pos 1).le ((_root_.Real.exp_one_lt_d9.le.trans (by norm_num)).trans hThreeLeP) _)
      (pow_le_pow_left₀ (_root_.Real.exp_pos _).le (s2.le.trans_eq (hvExt d).symm) 2) (by positivity) (by positivity))
    rw [← _root_.Real.exp_nat_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_add]
    refine _root_.Real.one_le_exp ?_
    push_cast at num ⊢
    linarith
  have hOneLePow := one_le_pow₀ (n := (j * p + 2) ^ (2 * (R * R) + 2 + c)) (show (1 : ℝ) ≤ p by linarith)
  generalize (p : ℝ) ^ (_ : ℕ) = P at hOneLe hOneLePow ⊢
  have fin : translationRatio C k α x v' ≤ P * translationRatio C k α x' v' := le_of_pow_le_pow_left₀ (mul_pos e0 baseIndicator).ne' (by positivity) (by
    rw [mul_pow]
    refine (le_mul_of_one_le_left (pow_pos (coord_ratio_pos cn a q) _).le hOneLe).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_self_pow₀ hOneLePow (mul_pos e0 baseIndicator).ne') o (mul_pos (pow_pos (v'.ν.pos d1) _) (pow_pos (coord_ratio_pos cn a q) _)).le
      (by positivity))
  have := (r1.trans fin).trans (mul_le_mul_of_nonneg_left r2 (zero_le_one.trans hOneLePow))
  rwa [translationRatio, translationRatio, ← mul_div_assoc, div_le_div_iff₀ (factorial_mul_prod_pos cn h m) (factorial_mul_prod_pos cn h m'), mul_assoc P] at this

end PureShimura2.TangentSymplecticCorrespondence.centralizerSet
