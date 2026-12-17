/- Reading edition
Clears Laurent exponents and common denominators to construct a monic presentation, verify
its coordinate evaluation formulas and establish cubic complexity bounds.
-/

import P.ExplicitBounds.L.LaurentFramesAndWittEliminationConditions
import P.ExplicitBounds.I.IntegerPolynomialCoefficientNorm

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Vojta
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section VariableIndex
variable {σ : Type}

private def coeffNorm5 (q : Polynomial (MvPolynomial σ ℤ)) : ℕ := ∑ k ∈ q.support, coeffL1Norm (q.coeff k)

private theorem coeff_norm_eq_sum_of_support_subset4 {q : Polynomial (MvPolynomial σ ℤ)} {t : Finset ℕ}
    (h : q.support ⊆ t) : coeffNorm5 q = ∑ k ∈ t, coeffL1Norm (q.coeff k) := by
  unfold coeffNorm5
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.1 hk, coeff_l1_norm_zero]

private theorem coeff_l1_norm_le_coeffAbsSum (q : Polynomial (MvPolynomial σ ℤ)) (k : ℕ) :
    coeffL1Norm (q.coeff k) ≤ coeffNorm5 q := by
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => coeffL1Norm (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk, coeff_l1_norm_zero]
    exact Nat.zero_le _

private theorem coeff_norm_add_le4 (p q : Polynomial (MvPolynomial σ ℤ)) :
    coeffNorm5 (p + q) ≤ coeffNorm5 p + coeffNorm5 q := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset4 (Polynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    coeff_norm_eq_sum_of_support_subset4 (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    coeff_norm_eq_sum_of_support_subset4 (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact coeff_l1_norm_add_le _ _

private theorem coeff_norm_sum_le5 {ι : Type} (t : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    coeffNorm5 (∑ i ∈ t, f i) ≤ ∑ i ∈ t, coeffNorm5 (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [coeffNorm5]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_norm_add_le4 _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_norm_monomial_le (n : ℕ) (P : MvPolynomial σ ℤ) :
    coeffNorm5 (Polynomial.monomial n P) ≤ coeffL1Norm P := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset4 (Polynomial.support_monomial_subset n P), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]

private theorem coeff_norm_mul_le2 (p q : Polynomial (MvPolynomial σ ℤ)) :
    coeffNorm5 (p * q) ≤ coeffNorm5 p * coeffNorm5 q := by
  calc coeffNorm5 (p * q)
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, coeffL1Norm (p.coeff i) * coeffL1Norm (q.coeff j) := by
        rw [Polynomial.mul_eq_sum_sum]
        refine (coeff_norm_sum_le5 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Polynomial.sum_def]
        refine (coeff_norm_sum_le5 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact (coeff_norm_monomial_le _ _).trans (coeff_l1_norm_mul_le _ _)
    _ = coeffNorm5 p * coeffNorm5 q := by unfold coeffNorm5; rw [Finset.sum_mul_sum]

private def UnivariateDegreeAndNormBound (d t w : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ d ∧ (∀ k, (q.coeff k).totalDegree ≤ t) ∧ coeffNorm5 q ≤ 2 ^ w

private theorem UnivariateDegreeAndNormBound.mono {d t w d' t' w' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h :
    UnivariateDegreeAndNormBound d t
    w q)
    (hd : d ≤ d') (ht : t ≤ t') (hw : w ≤ w') : UnivariateDegreeAndNormBound d' t' w' q :=
  ⟨h.1.trans hd, fun k => (h.2.1 k).trans ht, h.2.2.trans (Nat.pow_le_pow_right two_pos hw)⟩

private theorem UnivariateDegreeAndNormBound.mul {d t w d' t' w' : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)} (h :
    UnivariateDegreeAndNormBound d t
    w p)
    (h' : UnivariateDegreeAndNormBound d' t' w' q) : UnivariateDegreeAndNormBound (d + d') (t + t') (w + w') (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1), fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_mul]
    exact totalDegree_finsetSum_le fun x _ =>
      (totalDegree_mul _ _).trans (Nat.add_le_add (h.2.1 _) (h'.2.1 _))
  · rw [pow_add]
    exact (coeff_norm_mul_le2 p q).trans (Nat.mul_le_mul h.2.2 h'.2.2)

private theorem sized_C {t w : ℕ} {P : MvPolynomial σ ℤ} (ht : P.totalDegree ≤ t) (hw : coeffL1Norm P ≤
    2 ^ w) :
    UnivariateDegreeAndNormBound 0 t w (Polynomial.C P) := by
  refine ⟨(Polynomial.natDegree_C P).le, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    exacts [ht, by simp]
  · rw [← Polynomial.monomial_zero_left]
    exact (coeff_norm_monomial_le 0 P).trans hw

private theorem UnivariateDegreeAndNormBound.pow {d t w : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h :
    UnivariateDegreeAndNormBound d t w q) (n :
    ℕ) :
    UnivariateDegreeAndNormBound (n * d) (n * t) (n * w) (q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, ← Polynomial.C_1]
    simpa using sized_C (σ := σ) (t := 0) (w := 0) (P := 1) (by simp) (by rw [coeff_l1_norm_one]; simp)
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul h).mono (Nat.succ_mul n d).ge (Nat.succ_mul n t).ge (Nat.succ_mul n w).ge

private theorem sized_of_univariate_bound {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : UnivariateCoefficientBound g
    q) :
    UnivariateDegreeAndNormBound g g (2 * g) q := by
  refine ⟨h.1, fun k => (h.2 k).1, ?_⟩
  calc coeffNorm5 q = ∑ k ∈ Finset.range (g + 1), coeffL1Norm (q.coeff k) :=
        coeff_norm_eq_sum_of_support_subset4 fun k hk => Finset.mem_range.2
          (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans h.1))
    _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (h.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem UnivariateDegreeAndNormBound.univariate_bound {d t w B : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : UnivariateDegreeAndNormBound d t
    w q)
    (hd : d ≤ B) (ht : t ≤ B) (hw : w ≤ B) : UnivariateCoefficientBound B q :=
  ⟨h.1.trans hd, fun k => ⟨(h.2.1 k).trans ht,
    ((coeff_l1_norm_le_coeffAbsSum q k).trans h.2.2).trans (Nat.pow_le_pow_right two_pos hw)⟩⟩

private theorem coeff_norm_rename_le3 {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) :
    coeffL1Norm (rename f P) ≤ coeffL1Norm P := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (coeff_l1_norm_sum_le _ _).trans ?_
  change _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs
  exact Finset.sum_le_sum fun a _ => by rw [rename_monomial, coeff_l1_norm_monomial]

private theorem UnivariateDegreeAndNormBound.map_rename2 {τ : Type} (e : σ → τ) {d t w : ℕ} {q : Polynomial (MvPolynomial σ
    ℤ)}
    (h : UnivariateDegreeAndNormBound d t w q) : UnivariateDegreeAndNormBound d t w (q.map (rename e).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans h.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (totalDegree_rename_le _ _).trans (h.2.1 k)
  · refine le_trans ?_ h.2.2
    rw [coeff_norm_eq_sum_of_support_subset4 (Polynomial.support_map_subset _ q)]
    exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_map]; exact coeff_norm_rename_le3 _ _

private theorem coeff_norm_X (i : σ) : coeffL1Norm (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, coeff_l1_norm_monomial]
  rfl

end VariableIndex

section Construction
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ}

private def baseVariableEmbedding (η : Type) : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ η) := Sum.map id Sum.inl

private def extendBasePolynomial (η : Type) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  q.map (rename (baseVariableEmbedding η)).toRingHom

private def extraVariableMonomial (k : η → ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ := ∏ j, X (Sum.inr (Sum.inr j))
    ^ k j

private def commonDenominator2 (η : Type) [Fintype η] (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ :=
  rename (baseVariableEmbedding η) dl ^ (g + 2) * extraVariableMonomial (fun _ => g * g + g + 1)

private def shiftedPairPowerProduct (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) (g : ℕ) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ)
    (k : η → ℤ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  extendBasePolynomial η (𝓜.el φ₁) ^ a₁ * extendBasePolynomial η (𝓜.el φ₂) ^ a₂ *
    Polynomial.C (rename (baseVariableEmbedding η) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
      extraVariableMonomial fun j => (k j + (g * g + g + 1 : ℕ)).toNat)

private def laurentPresentation (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) (𝒞 : LaurentFrameData Φ η ψ ζ) (b D g : ℕ)
    :
    MonicEquationData γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ) where
  D := commonDenominator2 η 𝓜.dl g
  W := extendBasePolynomial η 𝓜.W
  z f := Sum.elim (fun i => (𝒞.z f.1 i).elim 0 fun μ => shiftedPairPowerProduct 𝓜 g μ.1 1 μ.1 0 μ.2)
    fun o => o.elim (shiftedPairPowerProduct 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) fun φ => shiftedPairPowerProduct 𝓜 g φ 1 (𝓜.inv f.2) 1 0
  β f := shiftedPairPowerProduct 𝓜 g (𝒞.β f.1).1 b f.2 D fun j => (b : ℤ) * (𝒞.β f.1).2 j
  monic := 𝓜.monic.1.map _

section Values
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ η → S)

omit [Fintype η] in
private theorem eval_rename_base_variables (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evalParamsAndVars c x (rename (baseVariableEmbedding η) P) = evalParamsAndVars c (fun l => x (.inl l)) P := by
  have h : Sum.elim c x ∘ baseVariableEmbedding η = Sum.elim c fun l => x (.inl l) := by
    funext i
    rcases i with i | i <;> rfl
  simp only [evalParamsAndVars, coe_eval₂Hom, eval₂_rename, h]

omit [Fintype η] in
private theorem eval_at_root_extend_base_polynomial (Θ : S) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalAtRoot c x Θ (extendBasePolynomial η q) = evalAtRoot c (fun l => x (.inl l)) Θ q := by
  unfold evalAtRoot extendBasePolynomial
  rw [Polynomial.eval₂_map, show (evalParamsAndVars c x).comp (rename (baseVariableEmbedding η)).toRingHom =
    evalParamsAndVars c (fun l => x (.inl l)) from RingHom.ext fun P => eval_rename_base_variables c x P]

private theorem eval_extra_variable_monomial (k : η → ℕ) : evalParamsAndVars c x (extraVariableMonomial k) = ∏ j, x (.inr j) ^ k
    j := by
  simp only [extraVariableMonomial, map_prod, map_pow, evalParamsAndVars, eval₂Hom_X', Sum.elim_inr]

private theorem eval_common_denominator (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    evalParamsAndVars c x (commonDenominator2 η dl g) =
      evalParamsAndVars c (fun l => x (.inl l)) dl ^ (g + 2) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
  rw [commonDenominator2, map_mul, map_pow, eval_rename_base_variables, eval_extra_variable_monomial]

omit [Fintype η] in
private theorem eval_at_root_mul (Θ : S) (p q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) :
    evalAtRoot c x Θ (p * q) = evalAtRoot c x Θ p * evalAtRoot c x Θ q :=
        Polynomial.eval₂_mul _ _

omit [Fintype η] in
private theorem eval_at_root_pow (Θ : S) (p : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) (n : ℕ) :
    evalAtRoot c x Θ (p ^ n) = evalAtRoot c x Θ p ^ n := Polynomial.eval₂_pow _ _ _

omit [Fintype η] in
private theorem eval_at_root_C (Θ : S) (P : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :
    evalAtRoot c x Θ (Polynomial.C P) = evalParamsAndVars c x P := Polynomial.eval₂_C _ _

variable (u : η → Sˣ) (hx : ∀ j, x (.inr j) = u j) (Θ : S) (v : Φ → S)
include hx

omit [Fintype η] in
private theorem unit_zpow_mul_pow_eq_shifted_pow {M : ℕ} (k : η → ℤ) (hk : ∀ j, 0 ≤ k j + M) (j : η) :
    ((u j ^ k j : Sˣ) : S) * x (.inr j) ^ M = x (.inr j) ^ (k j + M).toNat := by
  rw [hx, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (hk j)]

private theorem eval_at_root_coordinate_numerator (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) (g : ℕ)
    (hWitness : ∀ f, evalParamsAndVars c
             (fun l => x (.inl l)) 𝓜.dl * v f = evalAtRoot c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, 0 ≤ k j + (g * g + g + 1 : ℕ)) :
    evalAtRoot c x Θ (shiftedPairPowerProduct 𝓜 g φ₁ a₁ φ₂ a₂ k) =
      evalParamsAndVars c x (commonDenominator2 η 𝓜.dl g) * (v φ₁ ^ a₁ * v φ₂ ^ a₂ * ((∏ j, u j ^ k j : Sˣ) :
          S)) := by
  have hShiftedProd : ∏ j, x (.inr j) ^ (k j + (g * g + g + 1 : ℕ)).toNat =
      ((∏ j, u j ^ k j : Sˣ) : S) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
    rw [Units.coe_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (unit_zpow_mul_pow_eq_shifted_pow x u hx k hk j).symm
  have hK : evalParamsAndVars c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2) =
      evalParamsAndVars c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
        evalParamsAndVars c
            (fun l => x (.inl l)) 𝓜.dl ^ a₁ * evalParamsAndVars c (fun l => x (.inl l)) 𝓜.dl ^ a₂ := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [shiftedPairPowerProduct, eval_at_root_mul, eval_at_root_mul, eval_at_root_pow, eval_at_root_pow,
      eval_at_root_C, eval_at_root_extend_base_polynomial,
    eval_at_root_extend_base_polynomial, map_mul, map_pow, eval_rename_base_variables, eval_extra_variable_monomial,
        eval_common_denominator, ←
        hWitness, ← hWitness,
    hShiftedProd, hK]
  ring

variable [Fintype ψ] [Fintype ζ]

private theorem eval_at_root_presentation_beta (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) (𝒞 : LaurentFrameData Φ η ψ ζ) {b D
    g : ℕ} (h𝒞 :
    𝒞.IsBounded3 g)
    (hSumLe22 : b + D ≤ g)
    (hWitness : ∀ f, evalParamsAndVars c
             (fun l => x (.inl l)) 𝓜.dl * v f = evalAtRoot c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (f : ψ × Φ) :
    evalAtRoot c x Θ ((laurentPresentation 𝓜 𝒞 b D g).β f) =
      evalParamsAndVars c x (commonDenominator2 η 𝓜.dl g) * 𝒞.homogeneousFactor b D v u f := by
  have hk : ∀ j, 0 ≤ (b : ℤ) * (𝒞.β f.1).2 j + (g * g + g + 1 : ℕ) := by
    intro j
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  have hUnitProdPow : ((∏ j, u j ^ (𝒞.β f.1).2 j : Sˣ) ^ b) = ∏ j, u j ^ ((b : ℤ) * (𝒞.β f.1).2 j) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  change evalAtRoot c x Θ (shiftedPairPowerProduct 𝓜 g (𝒞.β f.1).1 b f.2 D
      fun j => (b : ℤ) * (𝒞.β f.1).2 j) = _
  rw [eval_at_root_coordinate_numerator c x u hx Θ v 𝓜 g hWitness _ _ _ _ _ (by omega) hk]
  unfold LaurentFrameData.homogeneousFactor LaurentFrameData.evalBeta evalLaurentTerm
  rw [mul_pow, ← Units.val_pow_eq_pow_val, hUnitProdPow]
  ring

private theorem eval_at_root_presentation_z (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) (𝒞 : LaurentFrameData Φ η ψ ζ) {b D g :
    ℕ} (h𝒞 :
    𝒞.IsBounded3 g)
    (hWitness : ∀ f, evalParamsAndVars c
             (fun l => x (.inl l)) 𝓜.dl * v f = evalAtRoot c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    evalAtRoot c x Θ ((laurentPresentation 𝓜 𝒞 b D g).z f i) =
      evalParamsAndVars c x (commonDenominator2 η 𝓜.dl g) * 𝒞.extendedCoordinates 𝓜.inv v u f i := by
  have h0 : ∀ j, 0 ≤ (0 : η → ℤ) j + (g * g + g + 1 : ℕ) := fun j => by
    rw [Pi.zero_apply, zero_add]
    exact Int.natCast_nonneg _
  rcases i with i | o
  · change evalAtRoot c x Θ ((𝒞.z f.1 i).elim 0
      fun μ => shiftedPairPowerProduct 𝓜 g μ.1 1 μ.1 0 μ.2) = _ * 𝒞.chartCoordinate v u
      f.1 i
    unfold LaurentFrameData.chartCoordinate
    cases hz : 𝒞.z f.1 i with
    | none => simp [evalAtRoot]
    | some μ =>
      have hk : ∀ j, 0 ≤ μ.2 j + (g * g + g + 1 : ℕ) := by
        intro j
        have := (h𝒞.2 f.1 j).2 i μ hz
        have : g ≤ g * g + g + 1 := by omega
        omega
      simp only [Option.elim]
      rw [eval_at_root_coordinate_numerator c x u hx Θ v 𝓜 g hWitness _ _ _ _ _ (by omega) hk, evalLaurentTerm]
      ring
  · cases o with
    | none =>
      change evalAtRoot c x Θ (shiftedPairPowerProduct 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) = _ * (1 * v (𝓜.inv
          f.2))
      rw [eval_at_root_coordinate_numerator c x u hx Θ v 𝓜 g hWitness _ _ _ _ _ (by omega) h0]
      simp
    | some φ =>
      change evalAtRoot c x Θ (shiftedPairPowerProduct 𝓜 g φ 1 (𝓜.inv f.2) 1 0) = _ * (v φ * v (𝓜.inv f.2))
      rw [eval_at_root_coordinate_numerator c x u hx Θ v 𝓜 g hWitness _ _ _ _ _ (by omega) h0]
      simp

end Values
end Construction

section Bounds
variable {γ Φ η ψ ζ : Type} [Fintype γ] [Fintype Φ] [Fintype η] {s : ℕ}

omit [Fintype γ] [Fintype Φ] in
private theorem totalDegree_extra_variable_monomial_le (k : η → ℕ) :
    (extraVariableMonomial (γ := γ) (s := s) k).totalDegree ≤ ∑ j, k j :=
  (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one]))

omit [Fintype γ] [Fintype Φ] in
private theorem l1_norm_extra_variable_monomial_le (k : η → ℕ) : coeffL1Norm (extraVariableMonomial (γ := γ) (s := s) k) ≤ 1 :=
  (coeff_l1_norm_prod_le _ _).trans ((Finset.prod_le_prod fun j _ =>
    (coeff_l1_norm_pow_le _ _).trans (by rw [coeff_norm_X, one_pow])).trans (by rw [Finset.prod_const_one]))

private theorem denominator_monomial_bounds (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) {g : ℕ} (hModel5 :
    EffectiveChain.frameSpecializationBounded g 𝓜) (r : ℕ) (k : η → ℕ)
    :
    (rename (baseVariableEmbedding η) 𝓜.dl ^ r * extraVariableMonomial k).totalDegree ≤ r * g + ∑ j, k j ∧
      coeffL1Norm (rename (baseVariableEmbedding η) 𝓜.dl ^ r * extraVariableMonomial k) ≤ 2 ^ (r * g) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ((totalDegree_rename_le _ _).trans hModel5.2.1.1))) (totalDegree_extra_variable_monomial_le
        k)), ?_⟩
  calc _ ≤ coeffL1Norm (rename (baseVariableEmbedding η) 𝓜.dl ^ r) * coeffL1Norm (extraVariableMonomial (γ := γ) (s := s) k) :=
      coeff_l1_norm_mul_le _ _
    _ ≤ (2 ^ g) ^ r * 1 := Nat.mul_le_mul ((coeff_l1_norm_pow_le _ _).trans
        (Nat.pow_le_pow_left ((coeff_norm_rename_le3 _ _).trans hModel5.2.1.2) r)) (l1_norm_extra_variable_monomial_le k)
    _ = 2 ^ (r * g) := by rw [mul_one, ← pow_mul, mul_comm]

private theorem coordinate_numerator_sized (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) {g : ℕ} (hModel5 :
    EffectiveChain.frameSpecializationBounded g 𝓜) (φ₁ : Φ) (a₁ : ℕ)
    (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) :
    UnivariateDegreeAndNormBound (a₁ * g + a₂ * g + 0)
      (a₁ * g + a₂ * g + ((g + 2 - a₁ - a₂) * g + ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat))
      (a₁ * (2 * g) + a₂ * (2 * g) + (g + 2 - a₁ - a₂) * g) (shiftedPairPowerProduct 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have hElBound : ∀ f, UnivariateDegreeAndNormBound g g (2 * g) (extendBasePolynomial η (𝓜.el f)) := fun f =>
    (sized_of_univariate_bound (hModel5.2.2.2.1 f)).map_rename2 _
  have hC := denominator_monomial_bounds 𝓜 hModel5 (g + 2 - a₁ - a₂) fun j => (k j + (g * g + g + 1 : ℕ)).toNat
  exact (((hElBound φ₁).pow a₁).mul ((hElBound φ₂).pow a₂)).mul (sized_C hC.1 hC.2)

private theorem coordinate_numerator_bound (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) {g : ℕ} (hModel5 :
    EffectiveChain.frameSpecializationBounded g 𝓜)
    (hη : Fintype.card η ≤ g) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, (k j).natAbs ≤ g * g + g + 1) :
    UnivariateCoefficientBound (8 * (g + 2) ^ 3) (shiftedPairPowerProduct 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have hsum : ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat ≤ g * (2 * (g * g + g + 1)) :=
    calc _ ≤ ∑ _j : η, 2 * (g * g + g + 1) := Finset.sum_le_sum fun j _ => by have := hk j; omega
      _ = Fintype.card η * (2 * (g * g + g + 1)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hη
  have hA : a₁ * g + a₂ * g ≤ (g + 2) * g := by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha
  have hR : (g + 2 - a₁ - a₂) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have hA2 : a₁ * (2 * g) + a₂ * (2 * g) = 2 * (a₁ * g + a₂ * g) := by ring
  have hP : (g + 2) * g + (g + 2) * g + g * (2 * (g * g + g + 1)) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  have hP' : 3 * ((g + 2) * g) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  refine (coordinate_numerator_sized 𝓜 hModel5 φ₁ a₁ φ₂ a₂ k).univariate_bound ?_ ?_ ?_ <;> omega

private theorem common_denominator_bound (𝓜 : Construction6.FrameSpecialization γ s Φ Unit) {g : ℕ} (hModel5 :
    EffectiveChain.frameSpecializationBounded g 𝓜)
    (hη : Fintype.card η ≤ g) : Bounded2 (8 * (g + 2) ^ 3) (commonDenominator2 η 𝓜.dl g) := by
  have h := denominator_monomial_bounds (η := η) 𝓜 hModel5 (g + 2) fun _ => g * g + g + 1
  have hsum : ∑ _j : η, (g * g + g + 1) ≤ g * (g * g + g + 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hη
  have hP : (g + 2) * g + g * (g * g + g + 1) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  exact ⟨h.1.trans (by omega), h.2.trans (Nat.pow_le_pow_right two_pos (by nlinarith))⟩

end Bounds

private theorem univariate_coefficient_bound_mono {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h :
    UnivariateCoefficientBound a q)
    (hab : a ≤ b) : UnivariateCoefficientBound b q :=
  ⟨h.1.trans hab, fun k => ⟨(h.2 k).1.trans hab, (h.2 k).2.trans (Nat.pow_le_pow_right two_pos
      hab)⟩⟩

private theorem eight_mul_add_two_cube_le_forward {a : ℕ} {G G' : ℕ → ℕ} (h : ForwardStep a G G') (g : ℕ) : 8 * (g + 2) ^ 3 ≤ G' g
    := by
  obtain ⟨⟨hmono, hGrowth⟩, hGrowthAux⟩ := h
  have hLeG : ∀ y, y ≤ G y := fun y =>
    le_trans (by unfold baseGrowth; exact le_trans (by omega) (Nat.le_self_pow (by positivity) (a + y +
        2)))
      (hGrowth y)
  have hLeIterate : ∀ n y, y ≤ G^[n] y := by
    intro n y
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hLeG _)
  have hEightLeCube : 8 ≤ (g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by
      omega) 3)
  have hSixLeSquare : 6 ≤ (a + 10) ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by
      omega) 2)
  calc 8 * (g + 2) ^ 3 ≤ (g + 2) ^ 3 * (g + 2) ^ 3 := Nat.mul_le_mul_right _ hEightLeCube
    _ = (g + 2) ^ 6 := by ring
    _ ≤ (g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) hSixLeSquare
    _ ≤ baseGrowth a g := Nat.pow_le_pow_left (by omega) _
    _ ≤ G g := hGrowth g
    _ ≤ G (G^[8] g) := hmono (hLeIterate 8 g)
    _ = G^[9] g := (Function.iterate_succ_apply' G 8 g).symm
    _ ≤ G' g := hGrowthAux g

theorem bounded_laurent_presentation_exists : holdsAfterForwardStep boundedMonicEquationConstruction := by
  intro a G G' growthParam γ Φ η ψ ζ _ _ _ _ _ s 𝓜 𝒞 b D g hModel5 h𝒞 hSumLe22
  have hN := eight_mul_add_two_cube_le_forward growthParam g
  have hη : Fintype.card η ≤ g := by have := h𝒞.1; omega
  refine ⟨laurentPresentation 𝓜 𝒞 b D g, ⟨?_, ?_, fun f i => ?_, fun f => ?_⟩, ?_, ?_, ?_⟩
  · have h := common_denominator_bound 𝓜 hModel5 hη
    exact ⟨h.1.trans hN, h.2.trans (Nat.pow_le_pow_right two_pos hN)⟩
  · have hg : 2 * g ≤ G' g :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 2); omega) hN
    exact ((sized_of_univariate_bound hModel5.2.2.1).map_rename2 _).univariate_bound (by omega) (by omega) hg
  · refine univariate_coefficient_bound_mono ?_ hN
    rcases i with i | _ | φ
    · change UnivariateCoefficientBound _ ((𝒞.z f.1 i).elim 0 fun μ => shiftedPairPowerProduct 𝓜 g μ.1 1 μ.1 0 μ.2)
      cases hz : 𝒞.z f.1 i with
      | none => exact ⟨by simp, fun k => ⟨by simp, by simp⟩⟩
      | some μ =>
        refine coordinate_numerator_bound 𝓜 hModel5 hη _ _ _ _ _ (by omega) fun j => ?_
        have := (h𝒞.2 f.1 j).2 i μ hz
        omega
    · exact coordinate_numerator_bound 𝓜 hModel5 hη _ _ _ _ _ (by omega) fun j => by simp
    · exact coordinate_numerator_bound 𝓜 hModel5 hη _ _ _ _ _ (by omega) fun j => by simp
  · refine univariate_coefficient_bound_mono (coordinate_numerator_bound 𝓜 hModel5 hη _ _ _ _ _ (by omega) fun j => ?_) hN
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  · intro I hI S _ c x Θ hc hD hW
    have hdl : evalParamsAndVars c (fun l => x (.inl l)) 𝓜.dl ≠ 0 := by
      intro h0
      apply hD
      change evalParamsAndVars c x (commonDenominator2 η 𝓜.dl g) = 0
      rw [eval_common_denominator, h0, zero_pow (by omega), zero_mul]
    have hW' : evalAtRoot c (fun l => x (.inl l)) Θ 𝓜.W = 0 := (eval_at_root_extend_base_polynomial c x Θ
        𝓜.W).symm.trans hW
    obtain ⟨h1, -⟩ := hI S c _ Θ (fun f => evalAtRoot c (fun l => x (.inl l)) Θ (𝓜.el f) /
      evalParamsAndVars c (fun l => x (.inl l)) 𝓜.dl) hc (isUnit_iff_ne_zero.2 hdl) hW' fun f =>
          mul_div_cancel₀ _ hdl
    change evalAtRoot c x Θ (Polynomial.derivative (extendBasePolynomial η 𝓜.W)) ≠ 0
    rw [extendBasePolynomial, Polynomial.derivative_map, ← extendBasePolynomial, eval_at_root_extend_base_polynomial]
    exact h1.ne_zero
  · intro p _ n e c hFrameCond
    obtain ⟨m, A, P, h, hh, hWeight, hAAux, hsum⟩ := hFrameCond
    choose R hR hAction using fun i => (hAAux i).2
    refine ⟨m, A, R, h, hh, hWeight, fun i => ⟨(hAAux i).1, hR i⟩, ?_⟩
    intro S _ _ _ x Θ β Z c' hD hW hZ hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) S).injective p
    have hEvalUnit : IsUnit (evalParamsAndVars c' x (commonDenominator2 η 𝓜.dl g)) :=
        WittVector.isUnit_of_coeff_zero_ne_zero
        _ hD
    have hEstRewritten := hEvalUnit
    rw [eval_common_denominator] at hEstRewritten
    have hdl : IsUnit (evalParamsAndVars c' (fun l => x (.inl l)) 𝓜.dl) :=
      isUnit_of_dvd_unit (dvd_mul_of_dvd_left (dvd_pow_self _ (show g + 2 ≠ 0 by omega)) _) hEstRewritten
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => isUnit_of_dvd_unit (dvd_mul_of_dvd_right
      ((dvd_pow_self (x (.inr j)) (show g * g + g + 1 ≠ 0 by omega)).trans (Finset.dvd_prod_of_mem
          (fun j => x (.inr j) ^ (g * g + g + 1)) (Finset.mem_univ j))) _) hEstRewritten
    let u : η → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    let v : CoordinateFamily p Φ S :=
        fun f => ↑hdl.unit⁻¹ * evalAtRoot c' (fun l => x (.inl l)) Θ (𝓜.el f)
    have hWitness : ∀ f, evalParamsAndVars c' (fun l => x (.inl l)) 𝓜.dl * v f =
        evalAtRoot c' (fun l => x (.inl l)) Θ (𝓜.el f) := fun f => by
      simp only [v]
      rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
    have hFrame : isWittFrameRealization 𝓜 p c (fun l => x (.inl l)) Θ v :=
      ⟨hdl, (eval_at_root_extend_base_polynomial c' x Θ 𝓜.W).symm.trans hW, hWitness⟩
    refine ⟨fun i => ev (PrimeFieldClosure p) _ v (P i), fun i f => ?_, hsum S _ Θ v hFrame⟩
    change ev (PrimeFieldClosure p) _ v (P i) = _
    rw [hAction i f S _ Θ v u hFrame]
    have hBetaEq : β f = 𝒞.homogeneousFactor b D v u f :=
      hEvalUnit.mul_left_cancel ((hβ f).trans (eval_at_root_presentation_beta c' x u hx Θ v 𝓜 𝒞 h𝒞 hSumLe22 hWitness f))
    have hZPointwise : ∀ i, Z f i = 𝒞.extendedCoordinates 𝓜.inv v u f i := fun i => by
      have h1 : evalParamsAndVars c' x (commonDenominator2 η 𝓜.dl g) * Z f i = evalAtRoot c' x Θ
          ((laurentPresentation 𝓜 𝒞 b D
          g).z f i) :=
        hZ f i
      rw [eval_at_root_presentation_z c' x u hx Θ v 𝓜 𝒞 h𝒞 hWitness f i] at h1
      exact hEvalUnit.mul_left_cancel h1
    have hZEq : Z f = 𝒞.extendedCoordinates 𝓜.inv v u f := funext hZPointwise
    rw [hBetaEq, hZEq]
  · intro F _ c t ϑ v u hP x
    have hdl : evalParamsAndVars c t 𝓜.dl ≠ 0 := hP.1.ne_zero
    have hx : ∀ j, x (.inr j) = u j := fun j => rfl
    have hWitness : ∀ f, evalParamsAndVars c (fun l => x (.inl l)) 𝓜.dl * v f =
        evalAtRoot c (fun l => x (.inl l)) ϑ (𝓜.el f) := hP.2.2
    have hD0 : evalParamsAndVars c x (commonDenominator2 η 𝓜.dl g) ≠ 0 := by
      rw [eval_common_denominator]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by rw [hx]; exact (u j).ne_zero))
    refine ⟨hD0, (eval_at_root_extend_base_polynomial c x ϑ 𝓜.W).trans hP.2.1, fun f i => ?_, fun f => ?_⟩
    · rw [eval_at_root_presentation_z c x u hx ϑ v 𝓜 𝒞 h𝒞 hWitness f i]
      exact mul_div_cancel_left₀ _ hD0
    · rw [eval_at_root_presentation_beta c x u hx ϑ v 𝓜 𝒞 h𝒞 hSumLe22 hWitness f]
      exact mul_div_cancel_left₀ _ hD0

end ArithBounds.ProjectiveEstimates.OrderedLevels
