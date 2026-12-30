import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part06
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open MvPolynomial

private lemma eval_smul_of_isHomogeneous {σ : Type*} {P : MvPolynomial σ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (r : ℂ) (x : σ → ℂ) : eval (r • x) P = r ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hd]
  ring

variable {g M : ℕ}

private def prodVariables (T : Finset (LevelCharacteristic g M)) : MvPolynomial (LevelCharacteristic g M) ℂ := ∏ i ∈ T, X i

private lemma isHomogeneous_prodVariables (T : Finset (LevelCharacteristic g M)) :
    (prodVariables T).IsHomogeneous T.card := by
  have h := IsHomogeneous.prod T (fun i => (X i : MvPolynomial (LevelCharacteristic g M) ℂ)) (fun _ => 1)
    (fun i _ => isHomogeneous_X ℂ i)
  simpa [prodVariables] using h

private lemma eval_prodVariables (T : Finset (LevelCharacteristic g M)) (τ : Pt g) :
    eval (thetaNull₂ M τ) (prodVariables T) = chi M T τ := by
  simp [prodVariables, chi, map_prod]

private def clearedMonomial (c₀ : LevelCharacteristic g M) (T : Finset (LevelCharacteristic g M)) (K : ℕ) (d : Option (LevelCharacteristic g M) →₀ ℕ) :
    MvPolynomial (LevelCharacteristic g M) ℂ :=
  X c₀ ^ (K + 4 ^ g * d none - ∑ c, d (some c)) * prodVariables T ^ (K - d none) *
    ∏ c, X c ^ d (some c)

private lemma isHomogeneous_clearedMonomial (c₀ : LevelCharacteristic g M) {T : Finset (LevelCharacteristic g M)} (hT : T.card = 4 ^ g)
    {K : ℕ} {d : Option (LevelCharacteristic g M) →₀ ℕ} (ha : d none ≤ K) (hb : ∑ c, d (some c) ≤ K) :
    (clearedMonomial c₀ T K d).IsHomogeneous ((4 ^ g + 1) * K) := by
  have h := (((isHomogeneous_X_pow c₀ (K + 4 ^ g * d none - ∑ c, d (some c))).mul
    ((isHomogeneous_prodVariables T).pow (K - d none))).mul
    (IsHomogeneous.prod Finset.univ (fun c => (X c : MvPolynomial (LevelCharacteristic g M) ℂ) ^ d (some c))
      (fun c => d (some c)) (fun c _ => isHomogeneous_X_pow c _)))
  rw [clearedMonomial]
  convert h using 1
  rw [hT, Nat.mul_sub]
  have h1 : 4 ^ g * d none ≤ 4 ^ g * K := Nat.mul_le_mul_left _ ha
  generalize 4 ^ g * d none = u at h1 ⊢
  generalize ∑ c, d (some c) = b at hb ⊢
  generalize 4 ^ g = N at h1 ⊢
  rw [Nat.add_mul, one_mul]
  omega

private lemma eval_clearedMonomial (c₀ : LevelCharacteristic g M) (T : Finset (LevelCharacteristic g M)) {K : ℕ}
    {d : Option (LevelCharacteristic g M) →₀ ℕ} (ha : d none ≤ K) (hb : ∑ c, d (some c) ≤ K) {v : SymmetricCoordinateSpace g}
    (h₀ : thetaNull₂ M (sym v) c₀ ≠ 0) (hχ : chi M T (sym v) ≠ 0) :
    eval (thetaNull₂ M (sym v)) (clearedMonomial c₀ T K d) =
      (thetaNull₂ M (sym v) c₀ * chi M T (sym v)) ^ K * ∏ j, thetaAffineCoord M c₀ T v j ^ d j := by
  have hb' : ∑ c, d (some c) ≤ K + 4 ^ g * d none := le_add_right hb
  simp only [clearedMonomial, map_mul, map_pow, map_prod, eval_X, eval_prodVariables,
    Fintype.prod_option, thetaAffineCoord, Option.elim, ratio, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ h₀ hb', pow_sub₀ _ hχ ha]
  rw [pow_add, pow_mul]
  field_simp
  ring

private def clearedPolynomial (c₀ : LevelCharacteristic g M) (T : Finset (LevelCharacteristic g M)) (f : MvPolynomial (Option (LevelCharacteristic g M)) ℂ) :
    MvPolynomial (LevelCharacteristic g M) ℂ :=
  ∑ d ∈ f.support, C (f.coeff d) * clearedMonomial c₀ T f.totalDegree d

private lemma exponents_le_totalDegree {f : MvPolynomial (Option (LevelCharacteristic g M)) ℂ} {d : Option (LevelCharacteristic g M) →₀ ℕ}
    (hd : d ∈ f.support) : d none ≤ f.totalDegree ∧ ∑ c, d (some c) ≤ f.totalDegree := by
  have h := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option] at h
  omega

private lemma isHomogeneous_clearedPolynomial (c₀ : LevelCharacteristic g M) {T : Finset (LevelCharacteristic g M)} (hT : T.card = 4 ^ g)
    (f : MvPolynomial (Option (LevelCharacteristic g M)) ℂ) :
    (clearedPolynomial c₀ T f).IsHomogeneous ((4 ^ g + 1) * f.totalDegree) :=
  IsHomogeneous.sum _ _ _ fun _ hd =>
    (isHomogeneous_clearedMonomial c₀ hT (exponents_le_totalDegree hd).1 (exponents_le_totalDegree hd).2).C_mul _

private lemma eval_clearedPolynomial (c₀ : LevelCharacteristic g M) (T : Finset (LevelCharacteristic g M))
    (f : MvPolynomial (Option (LevelCharacteristic g M)) ℂ) {v : SymmetricCoordinateSpace g}
    (h₀ : thetaNull₂ M (sym v) c₀ ≠ 0) (hχ : chi M T (sym v) ≠ 0) :
    eval (thetaNull₂ M (sym v)) (clearedPolynomial c₀ T f) =
      (thetaNull₂ M (sym v) c₀ * chi M T (sym v)) ^ f.totalDegree * eval (thetaAffineCoord M c₀ T v) f := by
  rw [clearedPolynomial, map_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_mul, eval_C, eval_clearedMonomial c₀ T (exponents_le_totalDegree hd).1 (exponents_le_totalDegree hd).2 h₀ hχ]
  ring

theorem thetaForms_polynomial_thetaCoordinates : F5 := by
  intro g M c₀ T hT
  refine ⟨fun f => ?_, fun F hF => ?_⟩
  · refine ⟨fun τ => eval (thetaNull₂ M τ) (X c₀ * prodVariables T * clearedPolynomial c₀ T f),
      ⟨_, _, (((isHomogeneous_X ℂ c₀).mul (isHomogeneous_prodVariables T)).mul
        (isHomogeneous_clearedPolynomial c₀ hT f)), fun _ => Set.mem_univ _, rfl⟩, fun v hv => ?_⟩
    simp only [map_mul, eval_X, eval_prodVariables]
    by_cases h : thetaNull₂ M (sym v) c₀ ≠ 0 ∧ chi M T (sym v) ≠ 0
    · have hv' : v ∈ ThetaModelDomain M c₀ T := ⟨hv, h⟩
      rw [eval_clearedPolynomial c₀ T f h.1 h.2]
      simp [hv', h.1, h.2]
    · have hv' : v ∉ ThetaModelDomain M c₀ T := fun hO => h hO.2
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h <;> simp [h, hv']
  · obtain ⟨k, P, hP, -, rfl⟩ := hF
    refine ⟨rename some P, fun v hv => ?_⟩
    have h₀ : thetaNull₂ M (sym v) c₀ ≠ 0 := hv.2.1
    have hx : thetaAffineCoord M c₀ T v ∘ some = (thetaNull₂ M (sym v) c₀)⁻¹ • thetaNull₂ M (sym v) := by
      funext c
      simp [thetaAffineCoord, ratio, div_eq_inv_mul]
    rw [eval_rename, hx, eval_smul_of_isHomogeneous hP]
    simp [h₀]

end SiegelZilberPink.AxSchanuelOnArc
