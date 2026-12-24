/- Reading edition
Uses Gauss norms, normalized denominators, and characteristic polynomial scaling to
establish membership in the local parameter integral closure under valuation and
regularity hypotheses.
-/

module
public import P.Arithmetic.F.FrameOrderRingsAndIntegralCoefficients
public import P.Arithmetic.P.PlaneChartsAndHomogeneousEvaluation
import P.Arithmetic.P.PlaneModelsAndSeparatingParameters

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)}

variable (η l) in
structure IntegralPlaneModel (W : ValuationSubring K) (y : K) (G : F[X][Y]) : Prop where
  isPlaneModel : IsPlaneModel η.T y G
  algebra_map_mem : ∀ c : F, l.valuation F c ≤ 1 → algebraMap F K c ∈ W
  hTMem24 : η.T ∈ W
  yMem : y ∈ W
  hCoeffsMem4 : ∀ A : F[X][Y], A.natDegree < η.degree3 → aevalAeval η.T y A ∈ W →
    ∀ j, HasIntegralCoeffs l (A.coeff j)
  hInvDerivativeMem : (aevalAeval η.T y (derivative G))⁻¹ ∈ W

variable {W : ValuationSubring K} {y : K} {G : F[X][Y]}

private theorem IntegralPlaneModel.localParameterRing_le_valuationRing (h : η.IntegralPlaneModel l W y G) : η.localParameterRing l ≤ W.toSubring := by
  refine Subring.closure_le.2 ?_
  rintro _ (⟨c, hc, rfl⟩ | rfl)
  · exact h.algebra_map_mem c hc
  · exact h.hTMem24

theorem IntegralPlaneModel.mem_of_mem_local_integral_closure (h : η.IntegralPlaneModel l W y G) {u : K} (hu : u ∈ η.localIntegralClosure l) : u ∈ W := by
  obtain ⟨p, hm, hp⟩ := mem_local_integral_closure.1 hu
  have hW : IsIntegral W u :=
    ⟨p.map (Subring.inclusion h.localParameterRing_le_valuationRing), hm.map _, by rw [eval₂_map]; exact hp⟩
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hW
  exact hw ▸ w.2

private theorem valuation_le_one_iff_adic_abv_le_one (x : F) :
    l.valuation F x ≤ 1 ↔ NumberField.HeightOneSpectrum.adicAbv F l x ≤ 1 := by
  rw [NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)]

private theorem integral_coeffs_iff_gaussNorm_le_one (Q : F[X]) :
    HasIntegralCoeffs l Q ↔ Q.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 ≤ 1 := by
  refine ⟨fun h => ?_, fun h i => (valuation_le_one_iff_adic_abv_le_one _).2 ?_⟩
  · obtain ⟨i, hi⟩ := Q.exists_eq_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1
    rw [hi, one_pow, mul_one]
    exact (valuation_le_one_iff_adic_abv_le_one _).1 (h i)
  · simpa using (Q.le_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) zero_le_one i).trans h

private theorem integral_coeffs_of_pow_mul {D q : F[X]} (hD : HasIntegralCoeffs l D) {i : ℕ} (hi : D.coeff i = 1)
    (e : ℕ) (h : HasIntegralCoeffs l (D ^ e * q)) : HasIntegralCoeffs l q := by
  have hna := NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv F l
  have h1 : D.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 = 1 :=
    le_antisymm ((integral_coeffs_iff_gaussNorm_le_one D).1 hD) (by simpa [hi] using D.le_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) zero_le_one i)
  have key : ∀ e, (D ^ e * q).gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 =
      q.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 := by
    intro e
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ', mul_assoc, gaussNorm_mul hna one_pos, h1, one_mul, ih]
  rw [integral_coeffs_iff_gaussNorm_le_one] at h ⊢
  rwa [key] at h

private theorem charpoly_coeff_smul2 {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι L)
    (c : L) (j : ℕ) : (c • M).charpoly.coeff j = c ^ (Fintype.card ι - j) * M.charpoly.coeff j := by
  rcases le_or_gt j (Fintype.card ι) with hj | hj
  · have hReverseSmul : (c • M).charpoly.reverse = M.charpoly.reverse.comp (C c * X) := by
      rw [Matrix.reverse_charpoly, Matrix.reverse_charpoly, Matrix.charpolyRev, Matrix.charpolyRev,
        ← coe_compRingHom_apply, RingHom.map_det]
      congr 1
      refine Matrix.ext fun a b => ?_
      by_cases hab : a = b <;> simp [hab, sub_comp, mul_comp, C_mul] <;> ring
    have := congrArg (coeff · (Fintype.card ι - j)) hReverseSmul
    simp only [coeff_reverse, comp_C_mul_X_coeff, Matrix.charpoly_natDegree_eq_dim,
      revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hj] at this
    rw [this, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt, mul_zero] <;>
      rwa [Matrix.charpoly_natDegree_eq_dim]

private theorem charPoly_coeff_parameter_mul {D : F[X]} {u : K} (hu : η.IsIntegralOverParameter u) (hWitness : η.IsIntegralOverParameter (aeval η.T D * u))
    (j : ℕ) : (η.charPoly (aeval η.T D * u)).coeff j = D ^ (η.degree3 - j) * (η.charPoly u).coeff j := by
  have hinj : Function.Injective (aeval (AdjoinSimple.gen F η.T) : F[X] →ₐ[F] F⟮η.T⟯) := by
    refine Function.Injective.of_comp (f := algebraMap F⟮η.T⟯ K) ?_
    convert transcendental_iff_injective.1 η.transcendental using 1
    ext p
    exact (aeval_algebraMap_apply K _ p).symm.trans (by rw [AdjoinSimple.algebraMap_gen])
  have e : ∀ {w : K}, η.IsIntegralOverParameter w → ∀ j, aeval (AdjoinSimple.gen F η.T) ((η.charPoly w).coeff j) =
      (Algebra.lmul F⟮η.T⟯ K w).charpoly.coeff j := fun hw j => by
    rw [← hw.map_charPoly_eq_lmul_charpoly, coeff_map]
    rfl
  have hAevalSmul : aeval η.T D * u = aeval (AdjoinSimple.gen F η.T) D • u := by
    rw [Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  let b := Module.finBasis F⟮η.T⟯ K
  apply hinj
  rw [e hWitness, hAevalSmul, map_smul, ← LinearMap.charpoly_toMatrix _ b, map_smul, charpoly_coeff_smul2, Fintype.card_fin,
    LinearMap.charpoly_toMatrix, map_mul, map_pow, e hu]
  rfl

omit [NumberField F] in
private theorem exists_denominator_mul_eq_aeval_aeval (hp : IsPlaneModel η.T y G) (u : K) :
    ∃ D : F[X], aeval η.T D ≠ 0 ∧ ∃ A : F[X][Y], aeval η.T D * u = aevalAeval η.T y A := by
  obtain ⟨pb, hgen, -⟩ := hp.exists_power_basis
  have hu : u ∈ Algebra.adjoin F⟮η.T⟯ {y} := by rw [← hgen, pb.adjoin_gen_eq_top]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    exact ⟨1, by simp, Y, by simp⟩
  | algebraMap r =>
    obtain ⟨a, b, hr⟩ := (mem_adjoin_simple_iff _ _).1 r.2
    by_cases hb : aeval η.T b = 0
    · exact ⟨1, by simp, 0, by simp [IntermediateField.algebraMap_apply, hr, hb]⟩
    · exact ⟨b, hb, C a, by rw [aevalAeval_C, IntermediateField.algebraMap_apply, hr, mul_div_cancel₀ _ hb]⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨D, hD, A, hA⟩ := hx
    obtain ⟨D', hD', A', hA'⟩ := hx'
    refine ⟨D * D', by rw [map_mul]; exact mul_ne_zero hD hD', C D' * A + C D * A', ?_⟩
    simp only [map_add, map_mul, aevalAeval_C]
    rw [← hA, ← hA']
    ring
  | mul x x' _ _ hx hx' =>
    obtain ⟨D, hD, A, hA⟩ := hx
    obtain ⟨D', hD', A', hA'⟩ := hx'
    refine ⟨D * D', by rw [map_mul]; exact mul_ne_zero hD hD', A * A', ?_⟩
    rw [map_mul, map_mul, ← hA, ← hA']
    ring

private theorem exists_normalized_plane_fraction (hp : IsPlaneModel η.T y G) (u : K) :
    ∃ D : F[X], HasIntegralCoeffs l D ∧ (∃ i, D.coeff i = 1) ∧
      ∃ A : F[X][Y], A.natDegree < η.degree3 ∧ aeval η.T D * u = aevalAeval η.T y A := by
  obtain ⟨D, hD, A, hA⟩ := exists_denominator_mul_eq_aeval_aeval hp u
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  obtain ⟨i, hi, hmax⟩ := D.support.exists_max_image (fun i => l.valuation F (D.coeff i))
    (nonempty_support_iff.2 hD0)
  have hci : D.coeff i ≠ 0 := mem_support_iff.1 hi
  have hModEval : ∀ B : F[X][Y], aevalAeval η.T y (B %ₘ G) = aevalAeval η.T y B := fun B => by
    conv_rhs => rw [← modByMonic_add_div B G]
    rw [map_add, map_mul, hp.aeval_eq_zero, zero_mul, add_zero]
  refine ⟨C (D.coeff i)⁻¹ * D, fun j => ?_, ⟨i, by simp [hci]⟩, (C (C (D.coeff i)⁻¹) * A) %ₘ G, ?_, ?_⟩
  · rw [coeff_C_mul, map_mul, map_inv₀, mul_comm, ← div_eq_mul_inv,
      div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hci))]
    by_cases hj : j ∈ D.support
    · exact hmax j hj
    · rw [notMem_support_iff.1 hj, map_zero]
      exact zero_le
  · have hGNeOne : G ≠ 1 := fun h1 => by simpa [h1] using hp.nat_degree_pos
    exact (natDegree_modByMonic_lt _ hp.monic hGNeOne).trans_eq hp.natDegree_eq
  · rw [hModEval, map_mul, map_mul, aevalAeval_C, aeval_C, mul_assoc, hA]

private theorem eval_mem_parameterClosure (hy : y ∈ η.localIntegralClosure l) {A : F[X][Y]}
    (hA : ∀ j, HasIntegralCoeffs l (A.coeff j)) : aevalAeval η.T y A ∈ η.localIntegralClosure l := by
  rw [A.as_sum_range_C_mul_X_pow, map_sum]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  exact Subring.mul_mem _ (aeval_mem_order_ring (hA j)) (Subring.pow_mem _ hy _)

private theorem IntegralPlaneModel.y_integral_of_plane_equation (h : η.IntegralPlaneModel l W y G) : y ∈ η.localIntegralClosure l := by
  have hG := h.isPlaneModel.monic
  refine mem_order_ring_iff_monic_equation.2 ⟨G, hG, fun j => ?_, h.isPlaneModel.aeval_eq_zero⟩
  rcases eq_or_ne j G.natDegree with rfl | hj
  · intro i
    rw [hG.coeff_natDegree, coeff_one]
    split_ifs <;> simp
  · have hEraseLeadEval : aevalAeval η.T y G.eraseLead = -(y ^ G.natDegree) := by
      have e := congrArg (aevalAeval η.T y) G.eraseLead_add_monomial_natDegree_leadingCoeff
      rw [map_add, h.isPlaneModel.aeval_eq_zero, hG.leadingCoeff, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
        aevalAeval_C, aevalAeval_Y, map_one, one_mul] at e
      linear_combination e
    have hEraseLeadDeg : G.eraseLead.natDegree < η.degree3 := by
      refine lt_of_lt_of_eq ?_ h.isPlaneModel.natDegree_eq
      rcases G.eraseLead_natDegree_lt_or_eraseLead_eq_zero with hlt | h0
      · exact hlt
      · rw [h0, natDegree_zero]
        exact h.isPlaneModel.nat_degree_pos
    have := h.hCoeffsMem4 _ hEraseLeadDeg (by rw [hEraseLeadEval]; exact neg_mem (pow_mem h.yMem _)) j
    rwa [eraseLead_coeff_of_ne _ hj] at this

theorem IntegralPlaneModel.mem_local_integral_closure (h : η.IntegralPlaneModel l W y G) {u : K} (hu : η.IsIntegralOverParameter u) (hW : u ∈ W) :
    u ∈ η.localIntegralClosure l := by
  obtain ⟨D, hD, ⟨i, hi⟩, A, hADegree, hA⟩ := exists_normalized_plane_fraction (l := l) h.isPlaneModel u
  have hDMem : aeval η.T D ∈ W := h.mem_of_mem_local_integral_closure (aeval_mem_order_ring hD)
  have hCoeffMemW := h.hCoeffsMem4 A hADegree (by rw [← hA]; exact mul_mem hDMem hW)
  have hWitness : aeval η.T D * u ∈ η.localIntegralClosure l := hA ▸ eval_mem_parameterClosure h.y_integral_of_plane_equation hCoeffMemW
  refine mem_order_ring_iff_monic_equation.2 ⟨η.charPoly u, charPoly_monic u, fun j => ?_, hu.aevalAeval_charPoly_eq_zero⟩
  have := charpoly_coeff_integral_coeffs hWitness j
  rw [charPoly_coeff_parameter_mul hu (integral_of_mem_order_ring hWitness)] at this
  exact integral_coeffs_of_pow_mul hD hi _ this

theorem IntegralPlaneModel.y_mem_parameterClosure (h : η.IntegralPlaneModel l W y G) : y ∈ η.localIntegralClosure l :=
  h.mem_local_integral_closure (integral_iff_exists_monic_equation.2 ⟨G, h.isPlaneModel.monic, h.isPlaneModel.aeval_eq_zero⟩) h.yMem

end Frame

end ArithmeticCore.FrobeniusProjectiveFiltration
