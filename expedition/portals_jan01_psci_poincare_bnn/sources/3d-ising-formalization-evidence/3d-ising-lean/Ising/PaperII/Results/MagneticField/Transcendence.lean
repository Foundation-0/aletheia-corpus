import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Results.Arithmetic.CyclicTrace
import Ising.PaperII.Results.Pressure.Uniqueness
import Ising.PaperII.DifferentialAlgebra.Layers.KDT

set_option autoImplicit false

/-!
# Paper II challenge: C25 to C28

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs use the library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

universe u

open Ising3D

/-! ### Spin reversal: transport to the library's model of `E(t)` -/

/-- `Φ (Q(x)) = (ψ Q)(Φ x)`. -/
theorem chT_aux_Phi_aeval (Q : Ey[X]) (x : RatFn Ey) :
    chB_aux_Phi (aeval x Q) = aeval (chB_aux_Phi x) (Q.map (chB_aux_psi : Ey →+* RatFunc ℚ)) := by
  rw [aeval_def, aeval_def, eval₂_map]
  change (chB_aux_Phi : RatFn Ey →+* RatFunc (RatFunc ℚ)) (eval₂ _ x Q) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun c ↦ chB_aux_Phi_C c

/-- The challenge's `Q_V` over `E` is the library's `p2B_QV`. -/
theorem chT_aux_QE_map (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (QE L).map (chB_aux_psi : Ey →+* RatFunc ℚ) = p2B_QV L := by
  rw [QE, Polynomial.map_map, p2B_QV, ch_QV_eq L hL]
  congr 1
  refine RingHom.ext fun p ↦ ?_
  change chB_aux_psi (algebraMap ℚ[X] Ey _) = _
  rw [AlgEquiv.commutes]
  rfl

/-! ### Differential transcendence: transport to the library's series -/

/-- A ring map `ℚ[y] → K` on a polynomial with integer coefficients is evaluation at the image
of `y`. -/
theorem chT_aux_map_intPoly {K : Type*} [Field K] (φ : ℚ[X] →+* K) (p : ℤ[X]) :
    φ (p.map (Int.castRingHom ℚ)) = aeval (φ X) p := by
  have h : φ.comp (mapRingHom (Int.castRingHom ℚ)) = (aeval (φ X)).toRingHom :=
    Polynomial.ringHom_ext (fun a ↦ by simp) (by simp)
  exact congrArg (fun f : ℤ[X] →+* K ↦ f p) h

/-- A ring map `ℚ[y] → K` on a constant. -/
theorem chT_aux_map_C {K : Type*} [Field K] [Algebra ℚ K] (φ : ℚ[X] →+* K) (c : ℚ) :
    φ (C c) = algebraMap ℚ K c :=
  congrArg (fun f : ℚ →+* K ↦ f c) (Subsingleton.elim (φ.comp C) (algebraMap ℚ K))

/-- The challenge's `𝓕` read through a ring map `φ` is the library's `p2Q_calF` at `φ y`. -/
theorem chT_aux_calF_map {K : Type*} [Field K] [Algebra ℚ K] (φ : ℚ[X] →+* K) :
    calF.map φ = p2Q_calF K (φ X) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, calF, p2Q_calF, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [smul_eq_C_mul, map_mul, ch_Bpoly_eq n hn, chT_aux_map_intPoly, chT_aux_map_C]

/-- The challenge's `𝓑` read through a ring map `φ` is the library's `p2Q_calB` at `φ y`. -/
theorem chT_aux_calB_map {K : Type*} [Field K] (φ : ℚ[X] →+* K) :
    calB.map φ = p2Q_calB K (φ X) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, calB, p2Q_calB, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [p2Q_B_zero]
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h (by omega)), ch_Bpoly_eq n hn, chT_aux_map_intPoly]

/-- The challenge's differential algebraicity over `K(ξ)` is the library's `p2Q_DAlg`. -/
theorem chT_aux_DAlg_of {K : Type*} [Field K] {Gs : K⟦X⟧} (h : IsDiffAlgebraicOver Gs) :
    p2Q_DAlg Gs := by
  obtain ⟨P, hP0, hP⟩ := h
  exact ⟨P, hP0, hP⟩

/-- If `φ y` is transcendental over `ℚ`, neither `𝓕` nor `𝓑` read through `φ` is differentially
algebraic. -/
theorem chT_aux_not_DAlg {K : Type*} [Field K] [Algebra ℚ K] (φ : ℚ[X] →+* K)
    (hy : Transcendental ℚ (φ X)) :
    ¬ IsDiffAlgebraicOver (calF.map φ) ∧ ¬ IsDiffAlgebraicOver (calB.map φ) := by
  have H := p2Q_kernels_transcendental hy
  rw [chT_aux_calF_map, chT_aux_calB_map]
  exact ⟨fun h ↦ H.1 (chT_aux_DAlg_of h), fun h ↦ H.2 (chT_aux_DAlg_of h)⟩

/-- An injective ring map `ℚ[y] → K` sends `y` to a transcendental element. -/
theorem chT_aux_transcendental {K : Type*} [Field K] [Algebra ℚ K] (φ : ℚ[X] →+* K)
    (hφ : Function.Injective φ) : Transcendental ℚ (φ X) :=
  p2Q_transcendental_map φ hφ (Polynomial.transcendental_X ℚ)

/-- Ring maps commute with substitution of power series. -/
theorem chT_aux_map_subst {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) {a : R⟦X⟧}
    (ha : PowerSeries.HasSubst a) (f : R⟦X⟧) :
    PowerSeries.map h (f.subst a) = (PowerSeries.map h f).subst (PowerSeries.map h a) :=
  PowerSeries.map_subst ha f

/-- The challenge's kernel germ read in `ℂ((y))` is the library's `p2Q_calK`. -/
theorem chT_aux_kernelGerm_map : kernelGerm.map toE0 = p2Q_calK E0 (toE0 X) := by
  have hs : PowerSeries.HasSubst (-(PowerSeries.X * (2 + PowerSeries.X)) : (ℚ[X])⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [kernelGerm, p2Q_calK, map_mul, chT_aux_map_subst _ hs]
  congr 1
  · simp
  · congr 1
    · simp [map_ofNat]
    · refine PowerSeries.ext fun j ↦ ?_
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk, p2Q_mom, map_mul,
        map_mul, map_pow, map_mul, map_sub, map_one, map_ofNat, ch_Bpoly_eq (j + 1) (by omega),
        chT_aux_map_intPoly, chT_aux_map_C]

/-- **C25 (eq:model-reversal and eq:invariant-ratio, spin reversal).** On the periodic cube of side
`L ≥ 3`, `Q_V(t, y)` has degree `V = L³` in `t`, `Q_V(t, y) = t^V Q_V(t⁻¹, y)` in `E(t)`, and the
ratio `R_V = Q_V(t, y)/(1 + t)^V` lies in the fixed field `E(ξ)`. -/
theorem spin_reversal (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (QV L).natDegree = L ^ 3 ∧
      aeval tE (QE L) = tE ^ (L ^ 3) * aeval tE⁻¹ (QE L) ∧
      aeval tE (QE L) / (1 + tE) ^ (L ^ 3) ∈ xiField := by
  have hQ : chB_aux_Phi (aeval tE (QE L)) =
      algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_QV L) := by
    rw [chT_aux_Phi_aeval, chT_aux_QE_map L hL, chB_aux_Phi_t, RatFunc.aeval_X_left_eq_algebraMap]
  refine ⟨by rw [ch_QV_eq L hL, exAH_Q_natDegree], chB_aux_Phi.injective ?_, ?_⟩
  · have hs : p2B_sigma (RatFunc ℚ) (algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_QV L)) =
        aeval (RatFunc.X : RatFunc (RatFunc ℚ))⁻¹ (p2B_QV L) :=
      p2B_ratAut_algebraMap _ _ _ _ _
    rw [map_mul, map_pow, hQ, chB_aux_Phi_t, chT_aux_Phi_aeval, chT_aux_QE_map L hL, map_inv₀,
      chB_aux_Phi_t, ← hs]
    exact p2B_reciprocity L
  · rw [chB_aux_mem_xiField, map_div₀, map_pow, map_add, map_one, hQ, chB_aux_Phi_t]
    exact p2B_RV_mem L

/-- **C26 (Corollary `cor:fieldext` of `5e01aa5`, an instance of `lem:magnetic-specialization`,
extension of the field of constants).** For every field `E' ⊇ ℂ(y)` of constants for `∂_ξ`, neither
`𝓕` nor `𝓑`, with coefficients read in `E'`, is differentially algebraic in `ξ` over `E'(ξ)`. -/
theorem constant_field_extension (E' : Type u) [Field E'] [Algebra (RatFn ℂ) E'] :
    ¬ IsDiffAlgebraicOver (calF.map ((algebraMap (RatFn ℂ) E').comp toRatFnC)) ∧
      ¬ IsDiffAlgebraicOver (calB.map ((algebraMap (RatFn ℂ) E').comp toRatFnC)) := by
  let _ : Algebra ℚ E' := ((algebraMap (RatFn ℂ) E').comp (toRatFnC.comp C)).toAlgebra
  have hinj : Function.Injective toRatFnC :=
    (IsFractionRing.injective ℂ[X] (RatFn ℂ)).comp
      (Polynomial.map_injective _ (algebraMap ℚ ℂ).injective)
  exact chT_aux_not_DAlg _
    (chT_aux_transcendental _ ((algebraMap (RatFn ℂ) E').injective.comp hinj))

/-- **C27 (Corollary `cor:transcendental-y` of `5e01aa5`, an instance of
`lem:magnetic-specialization`, specialization at transcendental values).** For each complex `y₀`
transcendental over `ℚ`, neither `𝓕(ξ, y₀)` nor `𝓑(ξ, y₀)` is differentially algebraic in `ξ` over
`ℂ(ξ)`. -/
theorem transcendental_specialization (y₀ : ℂ) (hy : Transcendental ℚ y₀) :
    ¬ IsDiffAlgebraicOver (calF.map (specAt y₀)) ∧
      ¬ IsDiffAlgebraicOver (calB.map (specAt y₀)) := by
  refine chT_aux_not_DAlg (specAt y₀) ?_
  change Transcendental ℚ (aeval y₀ X)
  rwa [aeval_X]

/-- **C28 (Corollary `cor:KDT`, indeterminate `y`; the integral kernel).** The formal germ at `u =
1` of the integral kernel `𝒦(y, u)` of (eq:Kpressure), with `y` indeterminate, is differentially
transcendental in `u` over `ℂ((y))(u)`. -/
theorem kernel_transcendence : ¬ IsDiffAlgebraic (kernelGerm.map toE0) := by
  have hy : toE0 X = p2Q_yL ℂ := by
    rw [chU_aux_toE0_eq, aeval_X]
  rw [chT_aux_kernelGerm_map, hy]
  exact fun h ↦ (p2Q_calK_transcendental (p2Q_transcendental_yL ℂ)).1 (chU_aux_DAlg_of h)

end IsingGalois
