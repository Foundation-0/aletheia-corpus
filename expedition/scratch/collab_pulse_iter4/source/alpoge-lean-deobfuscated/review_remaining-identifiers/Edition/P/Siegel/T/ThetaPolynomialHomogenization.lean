/- Reading edition
Clears denominators in polynomials of theta-value coordinates by multiplying with powers
of a base theta value and a product over a size-4^g set, yielding homogeneous polynomials
whose evaluations match up to a nonzero factor.
-/

import Mathlib
import P.Siegel.A.AlgebraicLocusUniformizationBranch
set_option autoImplicit false

noncomputable section
namespace Siegel2.AnalyticUniformization
open MvPolynomial

private lemma eval_smul_of_homogeneous35 {σ : Type*} {P : MvPolynomial σ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (r : ℂ) (x : σ → ℂ) : eval (r • x) P = r ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hd]
  ring

variable {g M : ℕ}

private def prodMonomial (T : Finset (LayeredIndex g M)) : MvPolynomial (LayeredIndex g M) ℂ := ∏ i ∈ T, X i

private lemma prodMonomial_isHomogeneous (T : Finset (LayeredIndex g M)) :
    (prodMonomial T).IsHomogeneous T.card := by
  have h := IsHomogeneous.prod T (fun i => (X i : MvPolynomial (LayeredIndex g M) ℂ)) (fun _ => 1)
    (fun i _ => isHomogeneous_X ℂ i)
  simpa [prodMonomial] using h

private lemma eval_prodMonomial (T : Finset (LayeredIndex g M)) (τ : CoordinateFamily g) :
    eval (thetaConstantAtLevel M τ) (prodMonomial T) = ratIndicator M T τ := by
  simp [prodMonomial, ratIndicator, map_prod]

private def monomialProd (c₀ : LayeredIndex g M) (T : Finset (LayeredIndex g M)) (K : ℕ) (d : Option (LayeredIndex g M) →₀ ℕ) :
    MvPolynomial (LayeredIndex g M) ℂ :=
  X c₀ ^ (K + 4 ^ g * d none - ∑ c, d (some c)) * prodMonomial T ^ (K - d none) *
    ∏ c, X c ^ d (some c)

private lemma homogenizedMonomial_isHomogeneous (c₀ : LayeredIndex g M) {T : Finset (LayeredIndex g M)} (hT : T.card = 4 ^ g)
    {K : ℕ} {d : Option (LayeredIndex g M) →₀ ℕ} (ha : d none ≤ K) (hb : ∑ c, d (some c) ≤ K) :
    (monomialProd c₀ T K d).IsHomogeneous ((4 ^ g + 1) * K) := by
  have h := (((isHomogeneous_X_pow c₀ (K + 4 ^ g * d none - ∑ c, d (some c))).mul
    ((prodMonomial_isHomogeneous T).pow (K - d none))).mul
    (IsHomogeneous.prod Finset.univ (fun c => (X c : MvPolynomial (LayeredIndex g M) ℂ) ^ d (some c))
      (fun c => d (some c)) (fun c _ => isHomogeneous_X_pow c _)))
  rw [monomialProd]
  convert h using 1
  rw [hT, Nat.mul_sub]
  have h1 : 4 ^ g * d none ≤ 4 ^ g * K := Nat.mul_le_mul_left _ ha
  generalize 4 ^ g * d none = u at h1 ⊢
  generalize ∑ c, d (some c) = b at hb ⊢
  generalize 4 ^ g = N at h1 ⊢
  rw [Nat.add_mul, one_mul]
  omega

private lemma eval_homogenizedMonomial (c₀ : LayeredIndex g M) (T : Finset (LayeredIndex g M)) {K : ℕ}
    {d : Option (LayeredIndex g M) →₀ ℕ} (ha : d none ≤ K) (hb : ∑ c, d (some c) ≤ K) {v : Point3 g}
    (h₀ : thetaConstantAtLevel M (sym v) c₀ ≠ 0) (hχ : ratIndicator M T (sym v) ≠ 0) :
    eval (thetaConstantAtLevel M (sym v)) (monomialProd c₀ T K d) =
      (thetaConstantAtLevel M (sym v) c₀ * ratIndicator M T (sym v)) ^ K * ∏ j, thetaCoordinates3 M c₀ T v j ^ d j := by
  have hb' : ∑ c, d (some c) ≤ K + 4 ^ g * d none := le_add_right hb
  simp only [monomialProd, map_mul, map_pow, map_prod, eval_X, eval_prodMonomial,
    Fintype.prod_option, thetaCoordinates3, Option.elim, valueRatio, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ h₀ hb', pow_sub₀ _ hχ ha]
  rw [pow_add, pow_mul]
  field_simp
  ring

private def dehomogenize14 (c₀ : LayeredIndex g M) (T : Finset (LayeredIndex g M)) (f : MvPolynomial (Option (LayeredIndex g M)) ℂ) :
    MvPolynomial (LayeredIndex g M) ℂ :=
  ∑ d ∈ f.support, C (f.coeff d) * monomialProd c₀ T f.totalDegree d

private lemma support_degree_bounds {f : MvPolynomial (Option (LayeredIndex g M)) ℂ} {d : Option (LayeredIndex g M) →₀ ℕ}
    (hd : d ∈ f.support) : d none ≤ f.totalDegree ∧ ∑ c, d (some c) ≤ f.totalDegree := by
  have h := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option] at h
  omega

private lemma clearDenominators_isHomogeneous (c₀ : LayeredIndex g M) {T : Finset (LayeredIndex g M)} (hT : T.card = 4 ^ g)
    (f : MvPolynomial (Option (LayeredIndex g M)) ℂ) :
    (dehomogenize14 c₀ T f).IsHomogeneous ((4 ^ g + 1) * f.totalDegree) :=
  IsHomogeneous.sum _ _ _ fun _ hd =>
    (homogenizedMonomial_isHomogeneous c₀ hT (support_degree_bounds hd).1 (support_degree_bounds hd).2).C_mul _

private lemma eval_clearDenominators (c₀ : LayeredIndex g M) (T : Finset (LayeredIndex g M))
    (f : MvPolynomial (Option (LayeredIndex g M)) ℂ) {v : Point3 g}
    (h₀ : thetaConstantAtLevel M (sym v) c₀ ≠ 0) (hχ : ratIndicator M T (sym v) ≠ 0) :
    eval (thetaConstantAtLevel M (sym v)) (dehomogenize14 c₀ T f) =
      (thetaConstantAtLevel M (sym v) c₀ * ratIndicator M T (sym v)) ^ f.totalDegree * eval (thetaCoordinates3 M c₀ T v) f := by
  rw [dehomogenize14, map_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_mul, eval_C, eval_homogenizedMonomial c₀ T (support_degree_bounds hd).1 (support_degree_bounds hd).2 h₀ hχ]
  ring

theorem ladder_compactness_holds : ThetaPolynomialCorrespondence := by
  intro g M c₀ T hT
  refine ⟨fun f => ?_, fun F hF => ?_⟩
  · refine ⟨fun τ => eval (thetaConstantAtLevel M τ) (X c₀ * prodMonomial T * dehomogenize14 c₀ T f),
      ⟨_, _, (((isHomogeneous_X ℂ c₀).mul (prodMonomial_isHomogeneous T)).mul
        (clearDenominators_isHomogeneous c₀ hT f)), fun _ => Set.mem_univ _, rfl⟩, fun v hWitness => ?_⟩
    simp only [map_mul, eval_X, eval_prodMonomial]
    by_cases h : thetaConstantAtLevel M (sym v) c₀ ≠ 0 ∧ ratIndicator M T (sym v) ≠ 0
    · have hv' : v ∈ SampleDomain M c₀ T := ⟨hWitness, h⟩
      rw [eval_clearDenominators c₀ T f h.1 h.2]
      simp [hv', h.1, h.2]
    · have hv' : v ∉ SampleDomain M c₀ T := fun hO => h hO.2
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h <;> simp [h, hv']
  · obtain ⟨k, P, hP, -, rfl⟩ := hF
    refine ⟨rename some P, fun v hWitness => ?_⟩
    have h₀ : thetaConstantAtLevel M (sym v) c₀ ≠ 0 := hWitness.2.1
    have hx : thetaCoordinates3 M c₀ T v ∘ some = (thetaConstantAtLevel M (sym v) c₀)⁻¹ • thetaConstantAtLevel M (sym v) := by
      funext c
      simp [thetaCoordinates3, valueRatio, div_eq_inv_mul]
    rw [eval_rename, hx, eval_smul_of_homogeneous35 hP]
    simp [h₀]

end Siegel2.AnalyticUniformization
