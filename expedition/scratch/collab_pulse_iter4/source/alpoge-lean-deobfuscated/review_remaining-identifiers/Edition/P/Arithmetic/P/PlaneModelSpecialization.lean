/- Reading edition
Develops denominators, pseudo-division, coefficient subrings and localization lifts for a
plane model G(t,y)=0, then uses them to specialize the model to another field while
preserving its polynomial relations.
-/

module
public import P.Arithmetic.R.RegularDifferentialSpecialization

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial IntermediateField ArithmeticCore.V ArithmeticResults.Curves2

namespace ModelSpecializationExistence

section Field
variable {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}

theorem adjoin_gen_eq_top_of_model (hM : importedIsModel G t y) : adjoin (↥k⟮t⟯) {y} = ⊤ := by
  have h := adjoin_simple_adjoin_simple k t y
  rw [hM.adjoin_eq] at h
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  have hx : x ∈ (⊤ : IntermediateField k K) := IntermediateField.mem_top
  rw [← h] at hx
  exact hx

theorem finite_dimensional_of_model (hM : importedIsModel G t y) : FiniteDimensional k⟮t⟯ K :=
  Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)

theorem nat_degree_minpoly_eq_of_model (hM : importedIsModel G t y) : (minpoly k⟮t⟯ y).natDegree = G.natDegree := by
  have := finite_dimensional_of_model hM
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite _ y), adjoin_gen_eq_top_of_model hM,
    IntermediateField.finrank_top', hM.natDegree_eq]

def toGeneralPosition2 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) : k[X] →+* k⟮t⟯ :=
  (aeval (AdjoinSimple.gen k t)).toRingHom

theorem algebraMap_comp_toAdjoin : (algebraMap k⟮t⟯ K).comp (toGeneralPosition2 k t) = (aeval t).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [toGeneralPosition2]
  · simp [toGeneralPosition2]

theorem eq_zero_of_nat_degree_lt_model_of_eval_zero (hM : importedIsModel G t y) {r : k[X][X]} (hr : r.natDegree < G.natDegree)
    (h : r.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0) : r = 0 := by
  by_contra hNonzero
  have hinj : Function.Injective (toGeneralPosition2 k t) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    apply (transcendental_iff.mp hM.transcendental) p
    have := congrArg (algebraMap k⟮t⟯ K) hp
    rw [map_zero, ← RingHom.comp_apply, algebraMap_comp_toAdjoin] at this
    exact this
  have hq : r.map (toGeneralPosition2 k t) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hy : aeval y (r.map (toGeneralPosition2 k t)) = 0 := by
    rw [aeval_def, eval₂_map, algebraMap_comp_toAdjoin]
    exact h
  have := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hq hy)
  rw [nat_degree_minpoly_eq_of_model hM, natDegree_map_eq_of_injective hinj] at this
  omega

theorem exists_denominator_poly_expr (hM : importedIsModel G t y) (g : K) : ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
    aeval t Q * g = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y := by
  have := finite_dimensional_of_model hM
  let S : Subalgebra k⟮t⟯ K :=
    { carrier := {g | ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
        aeval t Q * g = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y}
      mul_mem' := by
        rintro a b ⟨Q₁, hQ₁, P₁, h₁⟩ ⟨Q₂, hQ₂, P₂, h₂⟩
        refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, P₁ * P₂, ?_⟩
        rw [eval₂_mul, ← h₁, ← h₂, map_mul]
        ring
      one_mem' := ⟨1, one_ne_zero, 1, by simp⟩
      add_mem' := by
        rintro a b ⟨Q₁, hQ₁, P₁, h₁⟩ ⟨Q₂, hQ₂, P₂, h₂⟩
        refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, C Q₂ * P₁ + C Q₁ * P₂, ?_⟩
        rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, ← h₁, ← h₂, map_mul]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        ring
      zero_mem' := ⟨1, one_ne_zero, 0, by simp⟩
      algebraMap_mem' := by
        intro c
        obtain ⟨r, s, hc⟩ := (mem_adjoin_simple_iff k (c : K)).mp c.2
        show ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
          aeval t Q * (c : K) = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y
        by_cases hs : aeval t s = 0
        · exact ⟨1, one_ne_zero, 0, by simp [hc, hs]⟩
        · refine ⟨s, fun h => hs (by simp [h]), C r, ?_⟩
          rw [hc, eval₂_C]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          field_simp }
  have hy : y ∈ S := ⟨1, one_ne_zero, X, by simp⟩
  have htop : Algebra.adjoin k⟮t⟯ {y} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite _ y).isAlgebraic,
      adjoin_gen_eq_top_of_model hM, top_toSubalgebra]
  have hg : g ∈ Algebra.adjoin k⟮t⟯ {y} := htop ▸ Algebra.mem_top
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy) hg

end Field

section Pseudo
variable {R : Type} [CommRing R]

theorem exists_pseudo_remainder (G : R[X]) (hG : 0 < G.natDegree) (n : ℕ) : ∀ p : R[X], p.natDegree ≤ n →
    ∃ (e : ℕ) (q : R[X]), (C G.leadingCoeff ^ e * p - q * G).natDegree < G.natDegree := by
  induction n with
  | zero => exact fun p hp => ⟨0, 0, by simpa using hp.trans_lt hG⟩
  | succ n ih =>
    intro p hp
    by_cases hlt : p.natDegree < G.natDegree
    · exact ⟨0, 0, by simpa using hlt⟩
    rw [not_lt] at hlt
    set d := p.natDegree with hd
    set p' := C G.leadingCoeff * p - C p.leadingCoeff * (G * X ^ (d - G.natDegree)) with hp'
    have hle : p'.natDegree ≤ d := by
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
      refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
      have := natDegree_X_pow_le (R := R) (d - G.natDegree)
      omega
    have hcoeff : p'.coeff d = 0 := by
      rw [hp', coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow']
      split_ifs with h
      · rw [show d - (d - G.natDegree) = G.natDegree by omega, coeff_natDegree]
        exact sub_eq_zero.mpr (mul_comm _ _)
      · omega
    obtain ⟨e, q, h⟩ := ih p' ((natDegree_le_pred hle hcoeff).trans (by omega))
    refine ⟨e + 1, q + C G.leadingCoeff ^ e * C p.leadingCoeff * X ^ (d - G.natDegree), ?_⟩
    convert h using 2
    rw [hp']
    ring

end Pseudo

section Coeffs
variable {k F : Type} [Field k] [Field F]

def bivariateCoeffs3 [DecidableEq k] (p : k[X][X]) : Finset k := p.support.biUnion fun i => (p.coeff i).coeffs

theorem coeff_mem_of_coeffs_subset2 {A : Subring k} {p : k[X]} (h : ∀ c ∈ p.coeffs, c ∈ A) (j : ℕ) : p.coeff j ∈ A := by
  by_cases hj : p.coeff j = 0
  · rw [hj]
    exact A.zero_mem
  · exact h _ (coeff_mem_coeffs hj)

theorem coeff_coeff_mem_of_bivariateCoeffs [DecidableEq k] {A : Subring k} {p : k[X][X]} (h : ∀ c ∈ bivariateCoeffs3 p, c ∈ A) (i j : ℕ) :
    (p.coeff i).coeff j ∈ A := by
  by_cases hi : p.coeff i = 0
  · rw [hi, coeff_zero]
    exact A.zero_mem
  · exact coeff_mem_of_coeffs_subset2 (fun c hc => h c (Finset.mem_biUnion.mpr ⟨i, mem_support_iff.mpr hi, hc⟩)) j

theorem exists_preimage_exactWeight (A : Subring k) (p : k[X]) (h : ∀ j, p.coeff j ∈ A) : ∃ q : A[X], q.map A.subtype = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr fun n => ⟨⟨_, h n⟩, rfl⟩)

theorem exists_bivariate_lift_subring (A : Subring k) (p : k[X][X]) (h : ∀ i j, (p.coeff i).coeff j ∈ A) :
    ∃ q : A[X][X], q.map (mapRingHom A.subtype) = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr fun n => exists_preimage_exactWeight A _ (h n))

theorem sum_monomial_eq_of_coeff {R : Type} [Semiring R] (s : Finset ℕ) (f : ℕ → R) (q : R[X]) (hs : ∀ i ∉ s, f i = 0)
    (hq : ∀ i, q.coeff i = f i) : ∑ i ∈ s, monomial i (f i) = q := by
  ext n
  rw [finsetSum_coeff, hq]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hs n h).symm

theorem val_coe (z : RationalPoint2 k F) (a : z.A) : z.val (a : k) = z.φ a := by
  simp [RationalPoint2.val]

theorem specialize_polynomial_map_subtype (z : RationalPoint2 k F) (p : z.A[X]) : specializePolynomial z (p.map z.A.subtype) = p.map z.φ := by
  unfold specializePolynomial
  simp only [coeff_map, Subring.coe_subtype, val_coe]
  apply sum_monomial_eq_of_coeff
  · intro i hi
    rw [mem_support_iff, not_not, coeff_map, Subring.coe_subtype, ZeroMemClass.coe_eq_zero] at hi
    rw [hi, map_zero]
  · intro i
    rw [coeff_map]

theorem spec_map_subtype (z : RationalPoint2 k F) (p : z.A[X][X]) :
    spec z (p.map (mapRingHom z.A.subtype)) = p.map (mapRingHom z.φ) := by
  unfold spec
  simp only [coeff_map, coe_mapRingHom, specialize_polynomial_map_subtype]
  apply sum_monomial_eq_of_coeff
  · intro i hi
    rw [mem_support_iff, not_not, coeff_map, coe_mapRingHom,
      Polynomial.map_eq_zero_iff (Subring.subtype_injective _)] at hi
    rw [hi, Polynomial.map_zero]
  · intro i
    rw [coeff_map, coe_mapRingHom]

theorem eval_eval_map_eq_eval_two3 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x y : S) (p : R[X][X]) :
    (p.map (mapRingHom f)).evalEval x y = p.eval₂ (eval₂RingHom f x) y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, evalEval_add]
  | monomial n a => simp [evalEval, eval_map]

end Coeffs

section Kernel
variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] {G : k[X][X]} {t y : K}

theorem hEvalZero7 (hM : importedIsModel G t y) {A : Type} [CommRing A] {ι : A →+* k} (hι : Function.Injective ι)
    (φ : A →+* F) {G₁ : A[X][X]} (hG₁ : G₁.map (mapRingHom ι) = G) {t' y' : F}
    (hRoot40 : G₁.eval₂ (eval₂RingHom φ t') y' = 0) (hℓ : G₁.leadingCoeff.eval₂ φ t' ≠ 0) (p : A[X][X])
    (hp : p.eval₂ ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom ι)) y = 0) :
    p.eval₂ (eval₂RingHom φ t') y' = 0 := by
  have hinj : Function.Injective (mapRingHom ι) := map_injective ι hι
  have hG1Deg : G₁.natDegree = G.natDegree := by rw [← hG₁, natDegree_map_eq_of_injective hinj]
  have hEvalEqZero2 : G₁.eval₂ ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom ι)) y = 0 := by
    rw [← eval₂_map, hG₁]
    exact hM.root
  obtain ⟨e, q, hr⟩ := exists_pseudo_remainder G₁ (hG1Deg ▸ hM.natDegree_pos) p.natDegree p le_rfl
  set r := C G₁.leadingCoeff ^ e * p - q * G₁ with hrDef2
  have hr0 : r.map (mapRingHom ι) = 0 := by
    apply eq_zero_of_nat_degree_lt_model_of_eval_zero hM
    · rw [natDegree_map_eq_of_injective hinj, ← hG1Deg]
      exact hr
    · rw [eval₂_map, hrDef2, eval₂_sub, eval₂_mul, eval₂_mul, hp, hEvalEqZero2, mul_zero, mul_zero, sub_zero]
  rw [Polynomial.map_eq_zero_iff hinj, hrDef2, sub_eq_zero] at hr0
  have h := congrArg (eval₂ (eval₂RingHom φ t') y') hr0
  rw [eval₂_mul, eval₂_mul, hRoot40, mul_zero, eval₂_pow, eval₂_C, coe_eval₂RingHom] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hℓ)

end Kernel

section Loc
variable {D K F : Type} [CommRing D] [Field K] [Field F] (toK2 : D →+* K) (toF2 : D →+* F) (b : D)

def awayLift3 (hb : toK2 b ≠ 0) : Localization.Away b →+* K :=
  IsLocalization.lift (M := Submonoid.powers b) (g := toK2) fun s => by
    obtain ⟨n, hn⟩ := s.2
    rw [← hn, map_pow]
    exact (pow_ne_zero n hb).isUnit

variable {toK2 toF2 b}

theorem awayLift_algebraMap (hb : toK2 b ≠ 0) (p : D) : awayLift3 toK2 b hb (algebraMap D _ p) = toK2 p :=
  IsLocalization.lift_eq _ _

theorem awayLift_eq_zero_of_ker_le (hK : toK2 b ≠ 0) (hF : toF2 b ≠ 0) (hKernelEq : ∀ p, toK2 p = 0 → toF2 p = 0)
    (x : Localization.Away b) (hx : awayLift3 toK2 b hK x = 0) : awayLift3 toF2 b hF x = 0 := by
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers b) x
  have h1 := congrArg (awayLift3 toK2 b hK) hs
  have h2 := congrArg (awayLift3 toF2 b hF) hs
  rw [map_mul, awayLift_algebraMap, awayLift_algebraMap] at h1 h2
  rw [hx, zero_mul] at h1
  rw [hKernelEq p h1.symm] at h2
  obtain ⟨n, hn⟩ := s.2
  rw [← hn, map_pow] at h2
  exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hF)

def kernelSpecialization (hK : toK2 b ≠ 0) (hF : toF2 b ≠ 0) (hKernelEq : ∀ p, toK2 p = 0 → toF2 p = 0) : RationalPoint2 K F where
  A := (awayLift3 toK2 b hK).range
  φ := (Ideal.Quotient.lift _ (awayLift3 toF2 b hF) fun x hx => awayLift_eq_zero_of_ker_le hK hF hKernelEq x hx).comp
    (RingHom.quotientKerEquivRange (awayLift3 toK2 b hK)).symm.toRingHom

variable (hK : toK2 b ≠ 0) (hF : toF2 b ≠ 0) (hKernelEq : ∀ p, toK2 p = 0 → toF2 p = 0)

theorem kernelSpecialization_val_eval (p : D) : (kernelSpecialization hK hF hKernelEq).val (toK2 p) = toF2 p := by
  have hx := awayLift_algebraMap hK p
  have hmem : toK2 p ∈ (kernelSpecialization hK hF hKernelEq).A := ⟨_, hx⟩
  have hsymm : (RingHom.quotientKerEquivRange (awayLift3 toK2 b hK)).symm ⟨toK2 p, hmem⟩ =
      Ideal.Quotient.mk _ (algebraMap D _ p) := by
    rw [RingEquiv.symm_apply_eq]
    exact Subtype.ext hx.symm
  rw [RationalPoint2.val]
  split_ifs
  change Ideal.Quotient.lift _ (awayLift3 toF2 b hF) (fun x hx => awayLift_eq_zero_of_ker_le hK hF hKernelEq x hx)
    ((RingHom.quotientKerEquivRange (awayLift3 toK2 b hK)).symm ⟨toK2 p, hmem⟩) = toF2 p
  rw [hsymm, Ideal.Quotient.lift_mk]
  exact awayLift_algebraMap hF p

theorem eval_mem_specialization_domain (p : D) : toK2 p ∈ (kernelSpecialization hK hF hKernelEq).A :=
  ⟨algebraMap D _ p, IsLocalization.lift_eq _ _⟩

theorem mem_domain_of_mul_eq {g : K} {p : D} (h : toK2 p = toK2 b * g) : g ∈ (kernelSpecialization hK hF hKernelEq).A :=
  ⟨IsLocalization.mk' _ p (⟨b, Submonoid.mem_powers b⟩ : Submonoid.powers b),
    (IsLocalization.lift_mk'_spec _ _ _ _).mpr h⟩

end Loc

end ModelSpecializationExistence

open ModelSpecializationExistence in
theorem model_specialization_exists : ModelSpecializationExistence := by
  intro k K _ _ _ _ G t y hM Γ hGamma
  classical
  choose Q hQ P hP using exists_denominator_poly_expr hM
  have hEvalEqZero2 : G ≠ 0 := by
    rintro rfl
    exact absurd hM.natDegree_pos (by simp)
  set ℓ := G.leadingCoeff with hEllDef
  have hℓ : ℓ ≠ 0 := leadingCoeff_ne_zero.mpr hEvalEqZero2
  set H := ℓ * ∏ g ∈ Γ, Q g with hHDef
  have hH : H ≠ 0 := mul_ne_zero hℓ (Finset.prod_ne_zero_iff.mpr fun g _ => hQ g)
  set W := (∏ g ∈ Γ, Q g) * C H.leadingCoeff⁻¹ with hWDef5
  set B := ℓ * W with hBDef
  have hBMonic : B.Monic := by
    have : B = H * C H.leadingCoeff⁻¹ := by rw [hBDef, hWDef5, hHDef]; ring
    rw [this]
    exact monic_mul_leadingCoeff_inv hH
  set N : K → k[X][X] := fun g => C (ℓ * (∏ h ∈ Γ.erase g, Q h) * C H.leadingCoeff⁻¹) * P g with hNSpec
  have hN : ∀ g ∈ Γ, (N g).eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = aeval t B * g := by
    intro g hg
    have hB' : B = Q g * (ℓ * (∏ h ∈ Γ.erase g, Q h) * C H.leadingCoeff⁻¹) := by
      rw [hBDef, hWDef5, ← Finset.mul_prod_erase Γ Q hg]
      ring
    rw [hNSpec, eval₂_mul, eval₂_C, ← hP g, hB']
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    ring
  set Γ₀ : Finset k := insert 0 (hGamma ∪ bivariateCoeffs3 G ∪ B.coeffs ∪ W.coeffs ∪ Γ.biUnion fun g => bivariateCoeffs3 (N g)) with hGammaZeroDef
  refine ⟨Γ₀, B, fun c hc => by simp [hGammaZeroDef, hc], hBMonic, fun i => ?_, ?_⟩
  · by_cases hi : B.coeff i = 0
    · simp [hGammaZeroDef, hi]
    · simp [hGammaZeroDef, coeff_mem_coeffs hi]
  intro F _ z₀ hz₀ t' y' hRoot40 hBt
  have hmem : ∀ c ∈ Γ₀, c ∈ z₀.A := hz₀.1
  obtain ⟨G₁, hG₁⟩ := exists_bivariate_lift_subring z₀.A G (coeff_coeff_mem_of_bivariateCoeffs fun c hc => hmem c (by simp [hGammaZeroDef, hc]))
  obtain ⟨W₁, hW₁⟩ := exists_preimage_exactWeight z₀.A W (coeff_mem_of_coeffs_subset2 fun c hc => hmem c (by simp [hGammaZeroDef, hc]))
  have hN₁ : ∀ g ∈ Γ, ∃ N₁ : z₀.A[X][X], N₁.map (mapRingHom z₀.A.subtype) = N g := fun g hg =>
    exists_bivariate_lift_subring z₀.A _ (coeff_coeff_mem_of_bivariateCoeffs fun c hc => hmem c (by
      simp only [hGammaZeroDef, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr (Or.inr ⟨g, hg, hc⟩)))
  set toK2 : z₀.A[X][X] →+* K :=
    eval₂RingHom ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom z₀.A.subtype)) y with hEstimate23
  set toF2 : z₀.A[X][X] →+* F := eval₂RingHom (eval₂RingHom z₀.φ t') y' with hEvalFormula3
  have hEvalMap7 : ∀ p : z₀.A[X][X], toK2 p = (p.map (mapRingHom z₀.A.subtype)).eval₂ (aeval t).toRingHom y :=
    fun p => (eval₂_map _ _ _).symm
  set b₁ := G₁.leadingCoeff * W₁ with hb₁
  have hB1Map : b₁.map z₀.A.subtype = B := by
    rw [hb₁, Polynomial.map_mul, hW₁, hBDef, hEllDef, ← hG₁, leadingCoeff_map_of_injective
      (map_injective _ (Subring.subtype_injective _)), coe_mapRingHom]
  have hK : toK2 (C b₁) ≠ 0 := by
    rw [hEstimate23, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, hB1Map]
    intro h
    exact hBMonic.ne_zero ((transcendental_iff.mp hM.transcendental) B h)
  have hF : toF2 (C b₁) ≠ 0 := by
    rw [hEvalFormula3, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, ← eval_map, ← specialize_polynomial_map_subtype, hB1Map]
    exact hBt
  have hKernelEq : ∀ p, toK2 p = 0 → toF2 p = 0 := fun p hp =>
    hEvalZero7 hM (Subring.subtype_injective _) z₀.φ hG₁
      (by rw [← eval_eval_map_eq_eval_two3, ← spec_map_subtype, hG₁]; exact hRoot40)
      (fun h => hF (by rw [hEvalFormula3, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, hb₁, eval₂_mul, h, zero_mul]))
      p hp
  have hconst : ∀ c (hc : c ∈ z₀.A), toK2 (C (C ⟨c, hc⟩)) = algebraMap k K c ∧ toF2 (C (C ⟨c, hc⟩)) = z₀.val c := by
    intro c hc
    refine ⟨by simp [hEstimate23], ?_⟩
    rw [hEvalFormula3, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, eval₂_C, ← val_coe]
  have hOver : Over (kernelSpecialization hK hF hKernelEq) z₀ := fun c hc => by
    rw [← (hconst c hc).1, ← (hconst c hc).2]
    exact ⟨eval_mem_specialization_domain hK hF hKernelEq _, kernelSpecialization_val_eval hK hF hKernelEq _⟩
  refine ⟨kernelSpecialization hK hF hKernelEq, ⟨fun g hg => ?_, fun q => ?_⟩, hOver, ?_, ?_⟩
  · obtain ⟨N₁, hNOneSpec⟩ := hN₁ g hg
    apply mem_domain_of_mul_eq hK hF hKernelEq (p := N₁)
    rw [hEvalMap7, hNOneSpec, hN g hg, hEstimate23, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, hB1Map]
    rfl
  · rw [← map_ratCast (algebraMap k K)]
    exact (hOver _ (hz₀.2 q)).1
  · have h := kernelSpecialization_val_eval hK hF hKernelEq (C X)
    rwa [show toK2 (C X) = t by simp [hEstimate23], show toF2 (C X) = t' by simp [hEvalFormula3]] at h
  · have h := kernelSpecialization_val_eval hK hF hKernelEq X
    rwa [show toK2 X = y by simp [hEstimate23], show toF2 X = y' by simp [hEvalFormula3]] at h

end ArithmeticCore.HankelDeterminantsAndCurves
