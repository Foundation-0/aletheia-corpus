/- Reading edition
Combines a derivation chain rule and a norm denominator degree bound to establish
derivative norm conditions, absolute irreducibility, and height control after
dehomogenization.
-/

import P.Arithmetic.P.PlaneCurveModelsAndGenusZeroReductions
import P.Arithmetic.A.AdjoinRootNormBaseChange
import P.Arithmetic.D.DehomogenizationOfBinaryForms
import P.Arithmetic.I.IntegralLiftsAndHouseBounds
import P.Arithmetic.C.CoefficientHouseSumsAndSubstitutions

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open NumberField Polynomial IntermediateField Module
open PlaneModel2 (AlgNumbers SaturatedFiltration)
open D (BinaryPolynomial WeightedMonicForm dehomogenizePermuted dehomogenize2 coeffwiseDerivative2)

namespace DehomogenizedEquationBounds
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω]

theorem derivation_eval_bivariate2 (C : SaturatedFiltration Ω) (i : K →+* AlgNumbers) (s : Ω) (P : K[X][X]) :
    C.d (P.eval₂ (eval₂RingHom ((algebraMap AlgNumbers Ω).comp i) C.t) s) =
      (coeffwiseDerivative2 P).eval₂ (eval₂RingHom ((algebraMap AlgNumbers Ω).comp i) C.t) s +
        (derivative P).eval₂ (eval₂RingHom ((algebraMap AlgNumbers Ω).comp i) C.t) s * C.d s := by
  set ψ := eval₂RingHom ((algebraMap AlgNumbers Ω).comp i) C.t with hψ
  have hρ : ∀ f : K[X], ψ f = aeval C.t (f.map i) := fun f => by rw [aeval_def, eval₂_map]; rfl
  have e1 : P.eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * s ^ j := eval₂_eq_sum
  have e2 : (coeffwiseDerivative2 P).eval₂ ψ s = ∑ j ∈ P.support, ψ (derivative (P.coeff j)) * s ^ j := by
    simp only [coeffwiseDerivative2, Polynomial.sum_def, eval₂_finsetSum, eval₂_monomial]
  have hDerivativeEvalSum : (derivative P).eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * j * s ^ (j - 1) := by
    rw [derivative_apply, Polynomial.sum_def, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_natCast, eval₂_natCast]
  rw [e1, e2, hDerivativeEvalSum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hρ (P.coeff j), Derivation.map_aeval, C.hDOne5, derivative_map, ← hρ,
    ← hρ]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem dehomogenized_height_le [NumberField K] {F : BinaryPolynomial K} {n : ℕ} (hF : F.IsHomogeneous n) : D.univariateCoeffHeightSum (dehomogenize2 F) ≤ D.multivariateCoeffHeightSum F := by
  classical
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 1) F.support := fun m hm m' hm' h => by
    have h1 := D.IntegralRootLifting.support_exponent_sum_eq_of_homogeneous hF hm
    have h2 := D.IntegralRootLifting.support_exponent_sum_eq_of_homogeneous hF hm'
    have h3 : m 1 = m' 1 := h
    ext j
    fin_cases j
    · show m 0 = m' 0
      omega
    · exact h3
  have hCoeffEq : ∀ j, (dehomogenize2 F).coeff j = ∑ m ∈ F.support, if j = m 1 then F.coeff m else 0 := fun j => by
    rw [D.dehomogenize_eq_sum, finset_sum_coeff]
    simp only [coeff_C_mul_X_pow]
  have hsub : (dehomogenize2 F).support ⊆ F.support.image fun m => m 1 := fun j hj => by
    rw [Polynomial.mem_support_iff, hCoeffEq] at hj
    obtain ⟨m, hm, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact Finset.mem_image.2 ⟨m, hm, (ite_ne_right_iff.1 h).1.symm⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => D.TranscendenceBasisAlgSize.height_nonneg4 _).trans ?_
  rw [Finset.sum_image hinj]
  refine le_of_eq (Finset.sum_congr rfl fun m hm => ?_)
  rw [hCoeffEq, Finset.sum_eq_single_of_mem m hm fun m' hm' hMNe => if_neg fun h => hMNe (hinj hm' hm h.symm), if_pos rfl]

theorem degree_bound_and_absolute_irreducibility (i : K →+* AlgNumbers) [Algebra.IsAlgebraic K (AlgebraicClosure K)] (C : SaturatedFiltration Ω) (s : Ω) (l : ℕ) {G : K[X][X]}
    (hm : G.Monic) (hDegEq : G.natDegree = C.coveringDegree) (h2 : 2 ≤ C.coveringDegree) (htSpec : AlgNumbers⟮C.t, s⟯ = ⊤)
    (hs : G.eval₂ (eval₂RingHom ((algebraMap AlgNumbers Ω).comp i) C.t) s = 0)
    (hR : ∀ A B : AlgNumbers[X], B ≠ 0 → (Algebra.norm AlgNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      C.coveringDegree < B.natDegree) :
    norm2 G (derivative G) ≠ 0 ∧ (∀ h : K[X], h ∣ norm2 G (derivative G) →
      h ∣ norm2 G ((l : K[X][X]) * derivative G - coeffwiseDerivative2 G) → h.natDegree + C.coveringDegree < (norm2 G (derivative G)).natDegree) ∧
      Irreducible (G.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) := by
  have : FiniteDimensional AlgNumbers⟮C.t⟯ Ω := C.finite
  let evalHom : K[X] →+* AlgNumbers⟮C.t⟯ := eval₂RingHom ((algebraMap AlgNumbers AlgNumbers⟮C.t⟯).comp i) (AdjoinSimple.gen AlgNumbers C.t)
  set ψ : K[X] →+* Ω := eval₂RingHom ((algebraMap AlgNumbers Ω).comp i) C.t with hPsiEq
  have hψ : (algebraMap AlgNumbers⟮C.t⟯ Ω).comp evalHom = ψ := Polynomial.ringHom_ext (fun r => by simp [evalHom, ψ]) (by simp [evalHom, ψ])
  have hAevalMap : ∀ P : K[X][X], aeval s (P.map evalHom) = P.eval₂ ψ s := fun P => by rw [aeval_def, eval₂_map, hψ]
  have htop : AlgNumbers⟮C.t⟯⟮s⟯ = ⊤ :=
    restrictScalars_eq_top_iff.1 (by rw [adjoin_adjoin_left, Set.singleton_union]; exact htSpec)
  have hsi : IsIntegral AlgNumbers⟮C.t⟯ s := .of_finite _ s
  have hMapEqMinpoly : G.map evalHom = minpoly AlgNumbers⟮C.t⟯ s := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsi) (hm.map evalHom)
      (minpoly.dvd _ s (by rw [hAevalMap]; exact hs)) ?_
    have := IntermediateField.adjoin.finrank hsi
    rw [htop, IntermediateField.finrank_top'] at this
    rw [hm.natDegree_map, hDegEq, ← this]
    rfl
  have hnorm : ∀ p : AlgNumbers⟮C.t⟯[X], Algebra.norm AlgNumbers⟮C.t⟯ (AdjoinRoot.mk (minpoly AlgNumbers⟮C.t⟯ s) p) =
      Algebra.norm AlgNumbers⟮C.t⟯ (aeval s p) := by
    intro p
    let e : AdjoinRoot (minpoly AlgNumbers⟮C.t⟯ s) ≃ₐ[AlgNumbers⟮C.t⟯] Ω :=
      (adjoinRootEquivAdjoin _ hsi).trans ((equivOfEq htop).trans topEquiv)
    have he : e (AdjoinRoot.mk _ p) = aeval s p := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      congr 1
      simp [e, adjoinRootEquivAdjoin_apply_root]
    rw [← he, Algebra.norm_eq_of_algEquiv]
  have hres : ∀ H : K[X][X], evalHom (norm2 G H) = Algebra.norm AlgNumbers⟮C.t⟯ (H.eval₂ ψ s) := fun H => by
    rw [norm2, D.map_adjoin_root_norm_mk evalHom hm, hMapEqMinpoly, hnorm, hAevalMap]
  have hd := derivation_eval_bivariate2 C i s G
  rw [← hPsiEq, hs, map_zero] at hd
  have hf : ((l : K[X][X]) * derivative G - coeffwiseDerivative2 G).eval₂ ψ s = (derivative G).eval₂ ψ s * ((l : Ω) + C.d s) := by
    rw [eval₂_sub, eval₂_mul, eval₂_natCast]
    linear_combination hd
  have hG' : (derivative G).eval₂ ψ s ≠ 0 := by
    rw [← hAevalMap, ← derivative_map, hMapEqMinpoly]
    exact (Algebra.IsSeparable.isSeparable _ s).aeval_derivative_ne_zero (minpoly.aeval _ s)
  have hΔ : evalHom (norm2 G (derivative G)) ≠ 0 := by
    rw [hres]
    exact Algebra.norm_ne_zero_iff.2 hG'
  have hρ : ∀ P, ((evalHom P : AlgNumbers⟮C.t⟯) : Ω) = aeval C.t (P.map i) := fun P => by
    rw [aeval_def, eval₂_map]
    exact congrArg (fun f => f P) hψ
  refine ⟨fun h => hΔ (by rw [h, map_zero]), ?_, ?_⟩
  · rintro h ⟨k, hk⟩ ⟨m, hm'⟩
    have hΦ := hres ((l : K[X][X]) * derivative G - coeffwiseDerivative2 G)
    rw [hf, map_mul, ← hres, hk, hm', map_mul, map_mul, mul_assoc] at hΦ
    rw [hk, map_mul] at hΔ
    have hCancel := mul_left_cancel₀ (left_ne_zero_of_mul hΔ) hΦ
    have hHNeZero : h ≠ 0 := fun h0 => left_ne_zero_of_mul hΔ (by rw [h0, map_zero])
    have hKNeZero : k ≠ 0 := fun h0 => right_ne_zero_of_mul hΔ (by rw [h0, map_zero])
    have hN := hR (m.map i) (k.map i) (Polynomial.map_ne_zero hKNeZero) (by rw [← hρ, ← hρ, hCancel]; push_cast; ring)
    rw [natDegree_map] at hN
    rw [hk, natDegree_mul hHNeZero hKNeZero]
    omega
  · let _ : Algebra K AlgNumbers := i.toAlgebra
    let j : AlgebraicClosure K →ₐ[K] AlgNumbers := IsAlgClosed.lift
    let closureEval : (AlgebraicClosure K)[X] →+* AlgNumbers⟮C.t⟯ :=
      eval₂RingHom ((algebraMap AlgNumbers AlgNumbers⟮C.t⟯).comp j.toRingHom) (AdjoinSimple.gen AlgNumbers C.t)
    have hcomp : closureEval.comp (mapRingHom (algebraMap K (AlgebraicClosure K))) = evalHom := by
      refine Polynomial.ringHom_ext (fun r => ?_) (by simp [closureEval, evalHom])
      simp only [closureEval, evalHom, RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom, eval₂_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
      rfl
    refine Monic.irreducible_of_irreducible_map closureEval _ (hm.map _) ?_
    rw [Polynomial.map_map, hcomp, hMapEqMinpoly]
    exact minpoly.irreducible hsi

end DehomogenizedEquationBounds

theorem data_from_norm_denominator_bound : DehomogenizedEquationBounds := by
  intro K _ _ i Ω _ _ C s a l G ha h2 hF htSpec hs hR
  have hs' : (dehomogenizePermuted G).eval₂ (eval₂RingHom ((algebraMap AlgNumbers Ω).comp i) C.t) s = 0 := by
    rw [dehomogenizePermuted, eval₂_map, ← hs]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun n => ?_
    fin_cases n <;> simp
  obtain ⟨h0, h1, hirr⟩ := DehomogenizedEquationBounds.degree_bound_and_absolute_irreducibility i C s l (D.dehomogenize_permuted_monic hF) (D.nat_degree_dehomogenize_permuted hF) h2 htSpec hs' hR
  have hhom : ∀ j, (G.coeff j).IsHomogeneous (a * (C.coveringDegree - j)) := fun j => by
    rcases le_or_gt j C.coveringDegree with h | h
    · exact hF.hom j h
    · rw [coeff_eq_zero_of_natDegree_lt (hF.deg ▸ h)]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  refine ⟨⟨ha, h2, ⟨D.dehomogenize_permuted_monic hF, D.nat_degree_dehomogenize_permuted hF, fun j => ?_⟩, h0, h1⟩, hirr, ?_, fun t₀ s₀ => ?_⟩
  · rw [D.coeff_dehomogenizePermuted]
    exact D.nat_degree_dehomogenize_le2 (hhom j)
  · refine (Finset.sum_le_sum fun j _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _)
      fun j _ _ => Finset.sum_nonneg fun _ _ => D.TranscendenceBasisAlgSize.height_nonneg4 _)
    rw [D.coeff_dehomogenizePermuted]
    exact DehomogenizedEquationBounds.dehomogenized_height_le (hhom j)
  · rw [D.evalBivariate8, dehomogenizePermuted, eval_map, ← coe_evalRingHom, hom_eval₂, coe_evalRingHom, eval_C]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun n => ?_
    fin_cases n <;> simp

end ArithmeticCore.EffectiveDiophantineBounds
