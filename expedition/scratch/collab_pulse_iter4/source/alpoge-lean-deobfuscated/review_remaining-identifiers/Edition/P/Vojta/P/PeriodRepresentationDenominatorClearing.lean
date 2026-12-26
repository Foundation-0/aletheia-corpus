/- Reading edition
Constructs a period representation with defining polynomial X by adjoining a variable and
clearing denominators in Hasse derivative expressions, then verifies the required
evaluation identities.
-/

module
public import P.Vojta.U.UnramifiedPeriodReductionFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.PeriodRepresentation
open AuxiliaryTheory ArithmeticCore.V Polynomial

namespace DenominatorClearing2

section Algebra
variable {S : Type} [CommRing S]

theorem cancel_common_unit_factors {d w b t β cofactor3 : S} {K : ℕ} (hD : IsUnit (d * w ^ K * b * t))
    (h : d * w ^ K * b * t * β = w ^ K * b * t * cofactor3) : d * β = cofactor3 :=
  hD.mul_left_cancel (by linear_combination d * h)

theorem cancel_to_scaled_inverse_power {d w b t u Z c P : S} {K j : ℕ} (hjLeK2 : j ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w hjLeK2
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq + (d * b * t * c * P * u ^ j) * hK)

theorem cancel_to_factor_inverse_power {d w b' cofactor3 t u Z c P : S} {K j : ℕ} (hjLeK2 : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * cofactor3) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * cofactor3) * t * Z = d * w ^ (K - j) * b' * t * c * P) : cofactor3 * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w hjLeK2
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination cofactor3 * h - (d * b' * cofactor3 * t * c * P * w ^ (K - j)) * hq + (d * b' * cofactor3 * t * c * P * u ^ j) * hK)

theorem cancel_to_inverse_power {d w b t u Z g : S} {K e : ℕ} (heLeK2 : e ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w heLeK2
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

theorem cancel_to_reciprocal_identity {d w b t u Z : S} {K N m : ℕ} (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

theorem factor_positive_power_product {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem raise_inverse_power {g w u : S} {e j N : ℕ} (hu : u * w = 1) (hN : e + j = N) :
    g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

theorem reverse_sum_mul_inv_pow (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m = ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s hk'
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

theorem map_aeval_int {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B)
    (g : ι → A) (τ : MvPolynomial ι ℤ) : φ (MvPolynomial.aeval g τ) = MvPolynomial.aeval (φ ∘ g) τ := by
  have : φ.comp (MvPolynomial.aeval g).toRingHom = (MvPolynomial.aeval (φ ∘ g)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r : ℤ => by simp) (fun i => by simp)
  exact RingHom.congr_fun this τ

end Algebra

def genericFiberProjection (γ σ ν : Type) : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

variable {γ σ ν : Type}

def flattenPolynomial (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (genericFiberProjection γ σ ν) (MvPolynomial.X (.inr (.inr none)))

theorem eval_comp_variable_inclusion {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) :
    (evaluationHom2 c x).comp (genericFiberProjection γ σ ν) = evaluationHom2 c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [evaluationHom2, genericFiberProjection])
    (fun i => by rcases i with g | l <;> simp [evaluationHom2, genericFiberProjection])

theorem eval_flattenPolynomial {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S)
    (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    evaluationHom2 c x (flattenPolynomial a) = (a.map (evaluationHom2 c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [flattenPolynomial, hom_eval₂, eval_comp_variable_inclusion, eval_map]
  congr 1
  simp [evaluationHom2]

theorem eval_coeff_poly_zero_const {ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : MvPolynomial (γ ⊕ ι) ℤ) :
    evalCoeffPoly c x 0 (C a) = evaluationHom2 c x a :=
  eval₂_C _ _

variable {ζ φ : Type} (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def flattenedDerivative : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := flattenPolynomial (derivative 𝒜.W)

def to_exp_poly : ℕ := 𝒜.W.natDegree + M + 1

def signedHasseNumerator (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * flattenPolynomial (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    flattenPolynomial 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def scaledSubstitutionPolynomial : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (signedHasseNumerator 𝒜 j * flattenedDerivative 𝒜 ^ (j : ℕ)) * X) τ

def clearedSubstitution2 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((scaledSubstitutionPolynomial 𝒜 τ).natDegree + 1),
    (scaledSubstitutionPolynomial 𝒜 τ).coeff k * (flattenedDerivative 𝒜 ^ 𝒜.W.natDegree) ^ ((scaledSubstitutionPolynomial 𝒜 τ).natDegree - k)

theorem eval_clearedSubstitution {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) {u : S}
    (hu : u * evaluationHom2 c x (flattenedDerivative 𝒜) = 1) :
    evaluationHom2 c x (clearedSubstitution2 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (scaledSubstitutionPolynomial 𝒜 τ).natDegree =
      MvPolynomial.aeval (fun j => evaluationHom2 c x (signedHasseNumerator 𝒜 j * flattenedDerivative 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * evaluationHom2 c x (flattenedDerivative 𝒜) ^ 𝒜.W.natDegree = 1 := by rw [← mul_pow, hu, one_pow]
  have h1 := map_aeval_int (eval₂RingHom (evaluationHom2 c x) (u ^ 𝒜.W.natDegree))
    (fun j => C (signedHasseNumerator 𝒜 j * flattenedDerivative 𝒜 ^ (j : ℕ)) * X) τ
  simp only [coe_eval₂RingHom] at h1
  calc evaluationHom2 c x (clearedSubstitution2 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (scaledSubstitutionPolynomial 𝒜 τ).natDegree
      = ∑ k ∈ Finset.range ((scaledSubstitutionPolynomial 𝒜 τ).natDegree + 1),
          evaluationHom2 c x ((scaledSubstitutionPolynomial 𝒜 τ).coeff k) * (u ^ 𝒜.W.natDegree) ^ k := by
        rw [clearedSubstitution2, map_sum]
        simp only [map_mul, map_pow]
        exact reverse_sum_mul_inv_pow _ _ _ _ hs
    _ = (scaledSubstitutionPolynomial 𝒜 τ).eval₂ (evaluationHom2 c x) (u ^ 𝒜.W.natDegree) := (eval₂_eq_sum_range _ _).symm
    _ = _ := by
        rw [scaledSubstitutionPolynomial, h1]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        simp only [Function.comp_apply, eval₂_mul, eval₂_C, eval₂_X]

variable [Fintype φ]

def flattenedBetaProduct : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, flattenPolynomial (𝒜.β f)

def reductionDenominator : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  genericFiberProjection γ σ ν 𝒜.D * flattenedDerivative 𝒜 ^ to_exp_poly 𝒜 M * flattenedBetaProduct 𝒜 * clearedSubstitution2 𝒜 τ

def reductionNumerator (f : φ) : Base 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => genericFiberProjection γ σ ν 𝒜.D * flattenedDerivative 𝒜 ^ (to_exp_poly 𝒜 M - (𝒜.W.natDegree - j)) * flattenedBetaProduct 𝒜 * clearedSubstitution2 𝒜 τ *
      signedHasseNumerator 𝒜 j
  | .inr (.inl (some i, j)) => flattenedDerivative 𝒜 ^ (to_exp_poly 𝒜 M - j) * flattenedBetaProduct 𝒜 * clearedSubstitution2 𝒜 τ *
      flattenPolynomial (hasseDeriv j (𝒜.z f i)) * (-flattenPolynomial 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => genericFiberProjection γ σ ν 𝒜.D * flattenedDerivative 𝒜 ^ (to_exp_poly 𝒜 M - j) *
      (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, flattenPolynomial (𝒜.β g)) * clearedSubstitution2 𝒜 τ *
      flattenPolynomial (hasseDeriv j (𝒜.β f)) * (-flattenPolynomial 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => genericFiberProjection γ σ ν 𝒜.D * flattenedDerivative 𝒜 ^ to_exp_poly 𝒜 M * flattenedBetaProduct 𝒜 *
      (flattenedDerivative 𝒜 ^ 𝒜.W.natDegree) ^ (scaledSubstitutionPolynomial 𝒜 τ).natDegree

def base_proof : PeriodRepresentation γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ where
  D := reductionDenominator 𝒜 M τ
  W := X
  z f w := C (reductionNumerator 𝒜 M τ f w)
  β f := C (flattenedDerivative 𝒜 ^ to_exp_poly 𝒜 M * flattenedBetaProduct 𝒜 * clearedSubstitution2 𝒜 τ * flattenPolynomial (𝒜.β f))
  monic := monic_X

theorem cleared_representation_spec : IsTrivialReduction 𝒜 M τ (base_proof 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (evaluationHom2 c x (reductionDenominator 𝒜 M τ)) := hD
    simp only [reductionDenominator, map_mul, map_pow] at hD'
    have hLeftProdUnit := isUnit_of_mul_isUnit_left hD'
    have hLeftUnit := isUnit_of_mul_isUnit_left hLeftProdUnit
    have hb := isUnit_of_mul_isUnit_right hLeftProdUnit
    have hd := isUnit_of_mul_isUnit_left hLeftUnit
    have hw := (isUnit_pow_iff (by unfold to_exp_poly; omega : to_exp_poly 𝒜 M ≠ 0)).mp (isUnit_of_mul_isUnit_right hLeftUnit)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have hEvalFlatten : ∀ a, (a.map (evaluationHom2 c (x ∘ Sum.map id some))).eval (x (.inr none)) = evaluationHom2 c x (flattenPolynomial a) :=
      fun a => (eval_flattenPolynomial c x a).symm
    have hχ : ∀ q, evaluationHom2 c (x ∘ Sum.map id some) q = evaluationHom2 c x (genericFiberProjection γ σ ν q) :=
      fun q => (RingHom.congr_fun (eval_comp_variable_inclusion c x) q).symm
    refine ⟨u, ?_, ?_, fun f => ?_⟩
    · rw [derivative_map, hEvalFlatten]
      exact hu
    · rw [hχ]
      exact hd
    have hbf : IsUnit (evaluationHom2 c x (flattenPolynomial (𝒜.β f))) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun g => flattenPolynomial (𝒜.β g)) (Finset.mem_univ f))) hb
    refine ⟨by rw [hEvalFlatten]; exact hbf, fun β hβ => ?_, fun Z hZ => ?_⟩
    · have h : evaluationHom2 c x (reductionDenominator 𝒜 M τ) * β =
          evalCoeffPoly c x 0 (C (flattenedDerivative 𝒜 ^ to_exp_poly 𝒜 M * flattenedBetaProduct 𝒜 * clearedSubstitution2 𝒜 τ * flattenPolynomial (𝒜.β f))) := hβ
      rw [eval_coeff_poly_zero_const] at h
      simp only [reductionDenominator, map_mul, map_pow] at h
      rw [hχ, hEvalFlatten]
      exact cancel_common_unit_factors hD' h
    have h : ∀ w, evaluationHom2 c x (reductionDenominator 𝒜 M τ) * Z w = evaluationHom2 c x (reductionNumerator 𝒜 M τ f w) := fun w => by
      have h' : evaluationHom2 c x (reductionDenominator 𝒜 M τ) * Z w = evalCoeffPoly c x 0 (C (reductionNumerator 𝒜 M τ f w)) := hZ w
      rwa [eval_coeff_poly_zero_const] at h'
    have hY : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = evaluationHom2 c x (signedHasseNumerator 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      intro j
      have hj := h (.inl j)
      simp only [reductionNumerator, reductionDenominator, map_mul, map_pow] at hj
      exact cancel_to_inverse_power (by unfold to_exp_poly; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · have hjLt8 := j.isLt
      rw [hY j]
      simp only [hasseDeriv_map, hEvalFlatten, signedHasseNumerator, map_mul, map_pow, map_neg, map_one]
      exact factor_positive_power_product (by omega)
    · have hjLt7 := j.isLt
      have hj := h (.inr (.inl (some i, j)))
      simp only [reductionNumerator, reductionDenominator, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, hEvalFlatten, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact cancel_to_scaled_inverse_power (by unfold to_exp_poly; omega) hD' hu hj
    · have hjLt7 := j.isLt
      have hsplit : evaluationHom2 c x (flattenedBetaProduct 𝒜) =
          evaluationHom2 c x (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, flattenPolynomial (𝒜.β g)) *
            evaluationHom2 c x (flattenPolynomial (𝒜.β f)) := by
        let _ : DecidableEq φ := Classical.decEq φ
        rw [flattenedBetaProduct, ← Finset.prod_erase_mul Finset.univ (fun g => flattenPolynomial (𝒜.β g)) (Finset.mem_univ f), map_mul]
      have hj := h (.inr (.inl (none, j)))
      simp only [reductionNumerator, reductionDenominator, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj
      have hDeriv := hD'
      rw [hsplit] at hDeriv
      simp only [hasseDeriv_map, hEvalFlatten]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact cancel_to_factor_inverse_power (by unfold to_exp_poly; omega) hDeriv hu hj
    · have hj := h (.inr (.inr ()))
      simp only [reductionNumerator, reductionDenominator, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          evaluationHom2 c x (clearedSubstitution2 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (scaledSubstitutionPolynomial 𝒜 τ).natDegree := by
        rw [eval_clearedSubstitution 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        have hjLt8 := j.isLt
        rw [hY j, map_mul, map_pow]
        exact raise_inverse_power hu (by omega)
      rw [hτ]
      exact cancel_to_reciprocal_identity hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    show evaluationHom2 c x (reductionDenominator 𝒜 M τ) ≠ 0
    have hw : evaluationHom2 c x (flattenedDerivative 𝒜) ≠ 0 := by
      rw [flattenedDerivative, eval_flattenPolynomial, ← derivative_map]
      exact hW'
    have hEvalW : evaluationHom2 c x (flattenPolynomial 𝒜.W) = 0 := by
      rw [eval_flattenPolynomial]
      exact hW
    obtain ⟨u, hu⟩ : ∃ u, u * evaluationHom2 c x (flattenedDerivative 𝒜) = 1 := ⟨_, inv_mul_cancel₀ hw⟩
    have hFlattenDeriv : flattenPolynomial (derivative 𝒜.W) = flattenedDerivative 𝒜 := rfl
    have hY : ∀ j : Fin 𝒜.W.natDegree, evaluationHom2 c x (signedHasseNumerator 𝒜 j * flattenedDerivative 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
        if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hjLt8 := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by
          rw [← pow_succ]
          congr 1
          omega
        have hq : (u * evaluationHom2 c x (flattenedDerivative 𝒜)) ^ ((j : ℕ) + 1) = 1 := by rw [hu, one_pow]
        simp only [signedHasseNumerator, h1, Nat.sub_self, pow_zero, pow_one, hasseDeriv_one, hFlattenDeriv, map_mul, map_pow, map_neg,
          map_one, mul_one]
        linear_combination (-(evaluationHom2 c x (flattenedDerivative 𝒜) * evaluationHom2 c x (flattenedDerivative 𝒜) ^ (j : ℕ))) * hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [signedHasseNumerator, map_mul, map_pow, hEvalW, zero_pow h1, mul_zero, zero_mul]
    have ht : evaluationHom2 c x (clearedSubstitution2 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := eval_clearedSubstitution 𝒜 τ c x hu
      rw [h0, zero_mul] at h2
      apply hτ
      calc _ = MvPolynomial.aeval
            (fun j => evaluationHom2 c x (signedHasseNumerator 𝒜 j * flattenedDerivative 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
            refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
            exact (hY j).symm
        _ = 0 := h2.symm
    have hb : evaluationHom2 c x (flattenedBetaProduct 𝒜) ≠ 0 := by
      rw [flattenedBetaProduct, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [eval_flattenPolynomial]; exact hβ f
    have hd : evaluationHom2 c x (genericFiberProjection γ σ ν 𝒜.D) ≠ 0 := by
      rw [← RingHom.comp_apply, eval_comp_variable_inclusion]
      exact hD0
    simp only [reductionDenominator, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

end DenominatorClearing2

theorem exists_cleared_representation : TrivialReductionExists := fun _ _ _ _ _ _ _ 𝒜 M τ => ⟨DenominatorClearing2.base_proof 𝒜 M τ, DenominatorClearing2.cleared_representation_spec 𝒜 M τ⟩

end ArithmeticCore.V.PeriodRepresentation
