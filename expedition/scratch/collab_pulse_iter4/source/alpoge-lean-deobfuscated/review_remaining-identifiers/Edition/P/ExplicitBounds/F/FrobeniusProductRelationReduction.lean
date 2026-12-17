/- Reading edition
Combines Witt substitution factorization and refinement hypotheses with Frobenius product
relations to obtain a polynomial decomposition with bounded multiplier weights.
-/

import P.ExplicitBounds.W.WittFinitePlaceResidualFamilies
import P.ExplicitBounds.F.FrobeniusLiftedRelationMembership
import P.ExplicitBounds.W.WittSubstitutionAndCorrectionBounds
import P.ExplicitBounds.W.WittWeightFiltrationEvaluation
import P.ExplicitBounds.W.WeightedProductDivisibility

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem weight_at_most_le_of_le {a b : ℝ} (h : a ≤ b) : weightAtMost p dep K 1 a ≤ weightAtMost p dep K 1 b :=
  fun _ hQ => mem_weightAtMost_iff.2 fun c hc => (mem_weightAtMost_iff.1 hQ c hc).trans h

private theorem weight_at_most_mul_le_add (a b : ℝ) : weightAtMost p dep K 1 a * weightAtMost p dep K 1 b ≤
    weightAtMost p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_weightAtMost hx hy

private theorem span_mul_weight_sup_mul_weight_mono (v : CoordPolynomial K dep) (J : Submodule K (CoordPolynomial K dep)) {D D' : ℝ}
    (h : D ≤ D') :
    Submodule.span K {v} * weightAtMost p dep K 1 D ⊔ J * weightAtMost p dep K 1 D ≤
      Submodule.span K {v} * weightAtMost p dep K 1 D' ⊔ J * weightAtMost p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (weight_at_most_le_of_le p h)) (mul_le_mul' le_rfl (weight_at_most_le_of_le p h))

private theorem frobenius_lift_x_eq_pow (m : ℕ) (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) = X (zeroCoordIdx3 m l) ^ p ^ m := by
  rw [wittFrobeniusSubstitution, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem frobenius_lift_x_mem_weight_one (m : ℕ) (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) ∈ weightAtMost p _ K 1 1 := by
  rw [frobenius_lift_x_eq_pow, X_pow_eq_monomial, mem_weightAtMost_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), index_weight_single_pow_eq_one]
end sub

section num
private theorem reduction_cost_le_multiplier_bound (N q d t : ℕ) :
    (substitutionPower N q t + 1) * (baseWeightBound N q d t + 1) + (typeCount N q t + 1) * initialExponent N q d
             t * (1 + typeCount N q t * scalarExponent N q t) +
      initialExponent N q d t ≤ localWeightBudget N q d t := by
  unfold localWeightBudget
  have hr : substitutionPower N q t + 1 ≤ initialExponent N q d t := by
    unfold initialExponent
    nlinarith [Nat.zero_le ((4 * wittOrder N q t + 3) * (wittOrder N q t + 1) * (substitutionPower N q t + 1)),
        Nat.zero_le (wittOrder N q t)]
  set T := initialExponent N q d t
  set degreeParam := baseWeightBound N q d t
  set scaleParam := scalarExponent N q t
  set x := typeCount N q t
  set e := weightDenominator N q d t
  set B := T * (e + 1) + degreeParam + scaleParam + x + 4 with hB
  have hTLeB : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : scaleParam + 1 ≤ B := by omega
  have hSumAddThreeLeB : degreeParam + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hBLeCube : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (substitutionPower N q t + 1) * (degreeParam + 1) ≤ B ^ 3 * (degreeParam + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans hTLeB).trans hBLeCube)
  have h2 : (x + 1) * T * (1 + x * scaleParam) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * scaleParam ≤ (x + 1) * (scaleParam + 1) := by nlinarith
    have e2 : T * ((x + 1) * (scaleParam + 1)) ≤ B * (B * B) := Nat.mul_le_mul hTLeB (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * scaleParam) ≤ (x + 1) * (T * ((x + 1) * (scaleParam + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := hTLeB.trans hBLeCube
  calc (substitutionPower N q t + 1) * (degreeParam + 1) + (x + 1) * T * (1 + x * scaleParam) + T
      ≤ B ^ 3 * (degreeParam + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (degreeParam + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ hSumAddThreeLeB
    _ = B ^ 4 := by ring

private theorem baseWeightBound_le_complexityBound (N q d t u : ℕ) : baseWeightBound N q d t ≤ complexityBound N q d t u := by
  unfold complexityBound
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem one_le_complexityBound (N q d t u : ℕ) : 1 ≤ complexityBound N q d t u := by
  unfold complexityBound
  exact Nat.one_le_pow _ _ (by omega)

end num


def frobeniusUProduct (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (i : Fin d) (g : Fin q) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1 :=
  ∏ k, wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.u g k, i)) ^ complementProductExponent N q t

section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem square_interp_sub_energy_prod_mem_relation :
    wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
        (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.squareInterp, i)) -
            wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.energy, i)) *
              ∏ g, frobeniusUProduct p N q d t i g ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
        (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)) := by
  have h := lifted_relation_membership N q d t u p R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (.inr (.inr (.inl 1))) i
      (one_le_complexityBound N q d t u)
  convert h using 1
  simp [auxiliaryRelations, presentationEquationPolynomial, poweredRowProduct, frobeniusUProduct, map_sub, map_mul, map_prod, map_pow]

private theorem sum_mul_prod_erase_sub_constant_mem_relation :
    (∑ g : Fin q, wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d =>
        wittOrder N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
        (X (PresentationVariable.A g, i)) * ∏ g' ∈ Finset.univ.erase g, frobeniusUProduct p N q d t i g') -
        C ((M : PrimeCoordinates.PrimeFieldClosure p) ^ scalarExponent N q t) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
        (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)) := by
  have h := lifted_relation_membership N q d t u p R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (one_le_complexityBound N q d t u)
  convert h using 1
  simp [auxiliaryRelations, presentationEquationPolynomial, poweredRowProduct, frobeniusUProduct, poweredProductExcept,
      map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem pow_mul_mem_span_pow_sup_of_relation (J : Submodule K (CoordPolynomial K dep)) {φ' ψ' V : CoordPolynomial K dep} {S D : ℝ}
    (T : ℕ) (hS : 0 ≤ S)
    (hD : 0 ≤ D) (hφ : φ' ∈ weightAtMost p dep K 1 1) (hψ : ψ' ∈ weightAtMost p dep K 1 1) (hV : V ∈ weightAtMost p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : CoordPolynomial K dep}
    (hDataZ : Z ∈ Submodule.span K {V ^ T} * weightAtMost p dep K 1 D ⊔ J * weightAtMost p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * weightAtMost p dep K 1 (D + T * (1 + S)) ⊔
      J * weightAtMost p dep K 1 (D + T * (1 + S)) := by
  have hWeightBoundNonneg : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have hPsiPowWeight : ψ' ^ T ∈ weightAtMost p dep K 1 T := by simpa using pow_mem_weight_le hψ T
  have hSumWeight : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ weightAtMost p dep K 1
      (T * (1 + S)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < T := Finset.mem_range.1 hj
    have h1 := mul_mem_weightAtMost (pow_mem_weight_le hφ j) (pow_mem_weight_le (mul_mem_weightAtMost hψ hV) (T - 1 - j))
    refine weight_at_most_le_of_le p ?_ h1
    have hExponentSumLe : (j : ℝ) + ((T - 1 - j : ℕ) : ℝ) ≤ T := by
      have : j + (T - 1 - j) ≤ T := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((T - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff : φ' ^ T - (ψ' * V) ^ T ∈ J * weightAtMost p dep K 1 (T * (1 + S)) := by
    rw [(geom_sum₂_mul φ' (ψ' * V) T).symm.trans (mul_comm _ _)]
    exact Submodule.mul_mem_mul hrel hSumWeight
  have hPowSpanLe : Submodule.span K {(ψ' * V) ^ T} ≤
      Submodule.span K {φ' ^ T} ⊔ J * weightAtMost p dep K 1 (T * (1 + S)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : (ψ' * V) ^ T = φ' ^ T - (φ' ^ T - (ψ' * V) ^ T) := by ring
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right hdiff)
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K
      {V ^ T} * weightAtMost p dep K 1 D ⊔ J * weightAtMost p dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * weightAtMost p dep K 1 (D + T * (1 + S)) ⊔ J * weightAtMost p dep K 1
          (D + T * (1 + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton,
        ← mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * weightAtMost p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * weightAtMost p dep K 1 (T * (1 + S))) * weightAtMost p dep K 1 D :=
            mul_le_mul' hPowSpanLe le_rfl
        _ = Submodule.span K {φ' ^ T} * weightAtMost p dep K 1 D ⊔
              J * (weightAtMost p dep K 1 (T * (1 + S)) * weightAtMost p dep K 1 D) := by
                rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (weight_at_most_le_of_le p (by linarith)))
              (mul_le_mul' le_rfl ?_)
          refine (weight_at_most_mul_le_add p _ _).trans (weight_at_most_le_of_le p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * weightAtMost p dep K 1 D) =
            J * (Submodule.span K {ψ' ^ T} * weightAtMost p dep K 1 D) := by
            rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * weightAtMost p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (weight_at_most_mul_le_add p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact hPsiPowWeight
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (weight_at_most_le_of_le p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hDataZ)
end phi


section frame
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)

private theorem ev_substitution_eq_iterated_ev (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittOrder N q t + 1) :
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (inverseMatrixScaledFamily p N q d t σ B M i g a) Q =
      ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => wittOrder N q t + 1)
          (fun k => wittVariables p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
          (PrimeCoordinates.PrimeFieldClosure p) (PresentationVariable.u g k, i) ^ substitutionPower N q t *
              rescaledWittLinearCombination p N q d t M i g a k)
        (ev (PrimeCoordinates.PrimeFieldClosure p) _ (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p)
            (wittOrder N q t) N (inverseWittMatrix p N q d σ B i g))
            Q) := by
  rw [inverseMatrixScaledFamily]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← ev_map_eq]

private theorem prod_mem_weight_at_most_card_mul {α : Type} (i : Fin d) (s : Finset α) {c : ℝ}
    {f : α → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1}
    (h : ∀ x, f x ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 c) :
    ∏ x ∈ s, f x ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (pow_mem_weight_le (frobenius_lift_x_mem_weight_one p (K := PrimeCoordinates.PrimeFieldClosure p) (ι :=
        PresentationVariable N q d × Fin d) (wittOrder N q t)
        (PresentationVariable.energy, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.card_insert_of_notMem hg, Nat.cast_succ, add_one_mul,
        add_comm _ c]
    exact mul_mem_weightAtMost (h g) ih

private theorem frobeniusUProduct_mem_weightAtMost (i : Fin d) (g : Fin q) :
    frobeniusUProduct p N q d t i g ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (scalarExponent N q t) := by
  refine weight_at_most_le_of_le p ?_ (prod_mem_weight_at_most_card_mul p N q d t i _ fun k =>
      pow_mem_weight_le (frobenius_lift_x_mem_weight_one p _ _) _)
  rw [Finset.card_univ, Fintype.card_fin, mul_one]
  exact_mod_cast (Nat.mul_le_mul_left N (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans_eq
      (by unfold scalarExponent; ring)

private theorem substitution_mem_product_sup_relations (chart2 : WittSubstitutionFactorization) (hExists10 :
    DerivativePreservesLowerWeight) (hN : 1 ≤ N)
    (hM : ¬ (p : ℤ) ∣ M)
    (hDetCoeffNeZero3 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittOrder N q t + 1) (γ :
        ℝ) (hP : P ∈ exactWeight p _ _ 1 γ)
    (hGammaNonneg10 : 0 ≤ γ) (hγ : γ ≤ complexityBound N q d t u)
    (hEval12 : ∀ f j, ev (PrimeCoordinates.PrimeFieldClosure p) _ (matrixActionFamily p
        (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t) N
        (inverseWittMatrix p N q d σ B i f)) P ∈
      weightAtLeast p _ _ (indicatorWeight2 {j}) (importedKappa9 N q t * initialExponent N q d t + 1)) (g : Fin q) :
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (wittLinearCombination p N q d (wittOrder N q t + 1) i a) P ∈
      Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {frobeniusUProduct p N q d t i g ^ initialExponent N q d t} *
          weightAtMost p _ _ 1
          ((substitutionPower N q t + 1) * (γ + 1)) ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
          (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)) * weightAtMost p _ _ 1
              ((substitutionPower N q t + 1) * (γ + 1)) := by
  classical
  haveI : CharP (PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective p
  have hr0 : (0 : ℝ) ≤ (substitutionPower N q t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (substitutionPower N q t : ℝ) := Nat.cast_nonneg _
  have hx : ev (PrimeCoordinates.PrimeFieldClosure p) _ (wittLinearCombination p N q d (wittOrder N q t + 1) i a) P =
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (inverseMatrixScaledFamily p N q d t σ B M i g a +
          finitePlaceResidualFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i
          g a) P :=
    DFunLike.congr_fun (ev_eq_of_truncate_eq fun j => truncate_y_eq_substitution_add_error p N q d t σ B
        matrixIndex M M₀ shiftCoeff2 j₁ j₂ hM hDetCoeffNeZero3
        i g a j) P
  have hsplit := ev_add_sub_linear_mem_relation (k := complexityBound N q d t u) P hP hγ hr0
    (inverseMatrixScaledFamily p N q d t σ B M i g a) (finitePlaceResidualFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a)
    (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1))
        (formalFinitePlaceResidualFamily p N q d t σ B M i g a)
    (fun j l hl => substitution_coeff_mem_weightAtMost p N q d t σ B M i g a j hl)
    (fun j l hl => formal_correction_coeff_exactWeight p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (PrimeCoordinates.PrimeFieldClosure p) _ (inverseMatrixScaledFamily p N q d t σ B M i g a +
    finitePlaceResidualFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a) P)
        (∑ I ∈ (wittAdditionPullback p _ (PrimeCoordinates.PrimeFieldClosure p) P).support with indexWeight p 1 I < 1,
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (inverseMatrixScaledFamily p N q d t σ B M i g a)
          (D p (PrimeCoordinates.PrimeFieldClosure p) I P) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (finitePlaceResidualFamily p N q d t σ B matrixIndex M M₀
            shiftCoeff2 j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (weight_at_most_le_of_le p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : indexWeight p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hDepthLe : wittOrder N q t ≤ substitutionPower N q t :=
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans
        (Nat.le_mul_of_pos_right _ t.succ_pos)
  have hDepthAux := ev_mem_weightAtMost_of_scaled (fun _ : Fin N => wittOrder N q t + 1)
      (fun _ : Fin N => wittOrder N q t + 1) _ zero_le_one
    (fun k l hl => by simpa using matrix_action_coeff_mem_weightAtMost p N (inverseWittMatrix p N q d σ B i g) k hl)
    (mem_weightAtMost_iff.2 fun b hb => (mem_exactWeight_iff.1 (diff_mem_weight_eq I hP) b hb).le.trans (sub_le_self γ hI0))
  obtain ⟨Q', hQPrimeAux, hQ'⟩ := chart2 p (PrimeCoordinates.PrimeFieldClosure p) _ N _ _ (importedKappa9 N q t * initialExponent N q d t)
      (fun k => (PresentationVariable.u g k, i)) _ _ _ hDepthLe
    (fun k l hl => scaled_y_coeff_mem_weightAtMost p N q d t M i g a k hl) hDepthAux fun k => by
      simpa using hExists10 p (PrimeCoordinates.PrimeFieldClosure p) N _ _ P _ 1
        (inverse_matrix_det_coeff_zero_ne (p := p) (N := N) (q := q) (d := d) σ B hDetCoeffNeZero3 i g)
            (hEval12 g) I hI1.le k
  have hbase : ev (PrimeCoordinates.PrimeFieldClosure p) _ (inverseMatrixScaledFamily p N q d t σ B M i g a)
      (D p (PrimeCoordinates.PrimeFieldClosure p) I P) =
      frobeniusUProduct p N q d t i g ^ initialExponent N q d t * Q' := by
    rw [ev_substitution_eq_iterated_ev, hQ', frobeniusUProduct, ← Finset.prod_pow]
    simp only [← pow_mul, complementProductExponent, mul_assoc]
  have hEvalMonomialMem : ev (PrimeCoordinates.PrimeFieldClosure p) _ (finitePlaceResidualFamily p N q d t σ
      B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a) (monomial I 1) ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (substitutionPower N q t + 1) := by
    have hMonomialWeight : (monomial I (1 : PrimeCoordinates.PrimeFieldClosure p)) ∈ weightAtMost p (fun _ : Fin N => wittOrder N q t + 1)
        (PrimeCoordinates.PrimeFieldClosure p) 1
        (indexWeight p 1 I) := mem_weightAtMost_iff.2 fun b hb => by
          rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := ev_mem_weightAtMost_of_scaled (fun _ : Fin N => wittOrder N q t + 1)
      (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1) (finitePlaceResidualFamily p N q d
          t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a) hr0
      (fun j l hl => correction_coeff_mem_weightAtMost p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a j hl) hMonomialWeight
    exact weight_at_most_le_of_le p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact weight_at_most_le_of_le p (by nlinarith) (mul_mem_weightAtMost hQPrimeAux hEvalMonomialMem)
end frame


section top

theorem reduction_of_chart_and_refinement : EvaluationDivisibilityReduction := by
  intro chart2 hExists10 N q d t u hN hd p _ hkp R _ σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hM hDetCoeffNeZero3 i a P γ hP hγ hEval12
  classical
  haveI : CharP (PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, energyWeightedEvaluation, map_zero, mul_zero]
    exact zero_mem _
  have hGammaNonneg10 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← mem_exactWeight_iff.1 hP b (mem_support_iff.2 hb)]
    exact indexWeight_nonneg (fun _ => zero_le_one) b
  have hGammaLe : γ ≤ complexityBound N q d t u := hγ.trans (by exact_mod_cast baseWeightBound_le_complexityBound N q d t u)
  have hr0 : (0 : ℝ) ≤ (substitutionPower N q t : ℝ) := Nat.cast_nonneg _
  set J := relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittOrder N q t + 1) (complexityBound N q d t u)
    (wittRelationFamily2 p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittOrder N q t + 1)) with hIndexJ
  set D : ℝ := ((substitutionPower N q t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (PrimeCoordinates.PrimeFieldClosure p) _ (wittLinearCombination p N q d (wittOrder N q t + 1) i a) P ∈ weightAtMost p _
      (PrimeCoordinates.PrimeFieldClosure p) 1 D := by
    have hPWeight : P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 γ := mem_weightAtMost_iff.2 fun b hb =>
        (mem_exactWeight_iff.1 hP b hb).le
    have h := ev_mem_weightAtMost_of_scaled (fun _ : Fin N => wittOrder N q t + 1)
      (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
      (wittLinearCombination p N q d (wittOrder N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using y_combination_coeff_mem_weightAtMost p N q d t i a j hl) hPWeight
    refine weight_at_most_le_of_le p ?_ h
    nlinarith
  have hc : ((M : PrimeCoordinates.PrimeFieldClosure p) ^ scalarExponent N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p M).1 h)
  have h4 := product_power_mem_of_factor_powers p J (frobeniusUProduct p N q d t i)
    (fun g => wittFrobeniusSubstitution p (fun _ : PresentationVariable N q d × Fin d => wittOrder N q t + 1)
        (PrimeCoordinates.PrimeFieldClosure p) (X (PresentationVariable.A g, i)))
    (fun _ => scalarExponent N q t) (initialExponent N q d t) _ hc (frobeniusUProduct_mem_weightAtMost p N q d t i)
        (fun g => frobenius_lift_x_mem_weight_one p _ _)
    (sum_mul_prod_erase_sub_constant_mem_relation p N q d t u σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i) hPx
    (fun g => substitution_mem_product_sup_relations p N q d t u σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ chart2 hExists10
        (by omega) hM hDetCoeffNeZero3 i a P γ hP hGammaNonneg10 hGammaLe hEval12 g)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul] at h4
  have hS0 : (0 : ℝ) ≤ q * scalarExponent N q t := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hDegreeSumNonneg : (0 : ℝ) ≤ D + q * initialExponent N q d t * (1 + q * scalarExponent N q t) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith))
  have h5 := pow_mul_mem_span_pow_sup_of_relation p J (initialExponent N q d t) hS0 hDegreeSumNonneg
      (frobenius_lift_x_mem_weight_one p _ _)
      (frobenius_lift_x_mem_weight_one p _ _)
    (by simpa using prod_mem_weight_at_most_card_mul p N q d t i Finset.univ (frobeniusUProduct_mem_weightAtMost p N q d t i))
    (square_interp_sub_energy_prod_mem_relation p N q d t u σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine span_mul_weight_sup_mul_weight_mono p _ _ ?_ h5
  have hq : (q : ℝ) ≤ typeCount N q t := Nat.cast_le.2 (Nat.le_mul_of_pos_right q (by omega))
  have hQMulLe := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (scalarExponent N q t))
  have hProductSumBound : (((substitutionPower N q t + 1) * (baseWeightBound N q d t + 1) + (typeCount N q t +
      1) * initialExponent N q d t *
      (1 + typeCount N q t * scalarExponent N q t) + initialExponent N q d t : ℕ) : ℝ) ≤ localWeightBudget N q d t := by
    exact_mod_cast reduction_cost_le_multiplier_bound N q d t
  push_cast at hProductSumBound
  rw [hD]
  have hT : (0 : ℝ) ≤ initialExponent N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ typeCount N q t := Nat.cast_nonneg _
  have h1 : ((substitutionPower N q t : ℝ) + 1) * (γ + 1) ≤ ((substitutionPower N q t : ℝ) + 1) * (baseWeightBound N q d t + 1) := by
    have : γ ≤ baseWeightBound N q d t := hγ
    nlinarith
  have h2 : (q : ℝ) * initialExponent N q d t * (1 + q * scalarExponent N q t) ≤
      typeCount N q t * initialExponent N q d t * (1 + typeCount N q t * scalarExponent N q t) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hq hT) (by linarith) (by linarith) (mul_nonneg hn hT)
  have h3 : (initialExponent N q d t : ℝ) * (1 + q * scalarExponent N q t) ≤
      initialExponent N q d t * (1 + typeCount N q t * scalarExponent N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
