/- Reading edition
Builds numerator and denominator polynomials for tangent direction ratios over a rational
function field, checks monicity and algebraic independence, and combines valuation and
derivation inputs to produce uniform monic integral relations of bounded degree.
-/

module
public import P.Arithmetic.S.SubstitutedTotalDegreeBoundsPart2
public import P.Arithmetic.G.GenericLogDerivativeIntegralityPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.LogDerivIntegralRelations
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open Fintype (card)
open ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.LogDerivIntegralRelations.isTangentSolution ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.LogDerivIntegralRelations.boundCondition ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.LogDerivIntegralRelations.ForGenericSequence

section MinorPolynomials
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ}
  (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (coeffs11 : γ → k)

def integralityNumerators (derivCoeffs4 : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Option (Fin s → σ ⊕ Fin r) → MvPolynomial (Option (Fin s)) k :=
  fun o => Option.elim o (eliminatedLogDerivNumerator 𝒮 coeffs11 derivCoeffs4 I l) fun I' => commonDenominator4 𝒮 coeffs11 * jacobianMinorNumerator 𝒮 coeffs11 I'

def integralityDenominator (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k := commonDenominator4 𝒮 coeffs11 * jacobianMinorNumerator 𝒮 coeffs11 I

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem eval2_option_equiv_left_eq_aeval5 {S : Type} [CommRing S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (p : MvPolynomial (Option (Fin s)) k) :
    (optionEquivLeft k (Fin s) p).eval₂ (aeval t).toRingHom ϑ = aeval (trivialAbelianVariety t ϑ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases n with
    | none => simp [optionEquivLeft_X_none, trivialAbelianVariety]
    | some i => simp [optionEquivLeft_X_some, trivialAbelianVariety]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem aeval_option_equiv_left_generic (ϑ : GenericFunctionFieldClosure k s) (p : MvPolynomial (Option (Fin s)) k) :
    Polynomial.aeval ϑ (optionEquivLeft k (Fin s) p) = aeval (trivialAbelianVariety genericVariables ϑ) p := by
  have hAlgMapEq : algebraMap (MvPolynomial (Fin s) k) (GenericFunctionFieldClosure k s) = (aeval genericVariables).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => by simp [genericVariables])
    simp [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin s) k) (GenericFunctionFieldClosure k s)]
  rw [Polynomial.aeval_def, hAlgMapEq, eval2_option_equiv_left_eq_aeval5]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem option_equiv_left_subst_eq_map (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    optionEquivLeft k (Fin s) (subst coeffs11 h) =
      h.map (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (coeffs11 g)) X)) := by
  have hc : (optionEquivLeft k (Fin s)).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (coeffs11 g)) (fun i => X (some i)))) =
      Polynomial.C.comp (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (coeffs11 g)) X)) := by
    refine MvPolynomial.ringHom_ext (fun n => by simp) (fun i => ?_)
    cases i <;> simp [optionEquivLeft_C, optionEquivLeft_X_some]
  have := Polynomial.hom_eval₂ h
    (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (coeffs11 g)) (fun i => X (some i))))
    (optionEquivLeft k (Fin s)).toRingHom (X none)
  simp only [subst]
  rw [show (optionEquivLeft k (Fin s)) _ = (optionEquivLeft k (Fin s)).toRingHom _ from rfl, this, hc]
  simp [optionEquivLeft_X_none, Polynomial.map]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem monic_option_subst_W : (optionEquivLeft k (Fin s) (subst coeffs11 𝒮.W)).Monic := by
  rw [option_equiv_left_subst_eq_map]
  exact 𝒮.monic.map _

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem natDegree_option_subst_W_le : (optionEquivLeft k (Fin s) (subst coeffs11 𝒮.W)).natDegree ≤ 𝒮.W.natDegree := by
  rw [option_equiv_left_subst_eq_map]
  exact Polynomial.natDegree_map_le

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem algebraicIndependent_genericParams : AlgebraicIndependent k (genericVariables : Fin s → GenericFunctionFieldClosure k s) := by
  have hinj : Function.Injective (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (GenericFunctionFieldClosure k s)) := by
    rw [IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) k)
      (FractionRing (MvPolynomial (Fin s) k)) (GenericFunctionFieldClosure k s), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) k)) (GenericFunctionFieldClosure k s)).injective.comp
      (IsFractionRing.injective _ _)
  have h := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
  have he : (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (GenericFunctionFieldClosure k s)) ∘ X = genericVariables := by
    funext i
    simp [genericVariables]
  rwa [he] at h

theorem self_and_square_le_admissible_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : b ≤ G b ∧ b * b ≤ G b := by
  have h1 : 1 ≤ a + b + 2 := by omega
  have h2 : 2 ≤ (a + 10) ^ 2 := by nlinarith
  have hsq : b * b ≤ (a + b + 2) ^ 2 := by nlinarith
  have hp : (a + b + 2) ^ 2 ≤ baseGrowth a b := Nat.pow_le_pow_right h1 h2
  refine ⟨?_, hsq.trans (hp.trans (hG.2 b))⟩
  have : b ≤ (a + b + 2) ^ 2 := by nlinarith
  exact this.trans (hp.trans (hG.2 b))

theorem mul_growth_base_growth_le_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G') (g : ℕ) : g * G (baseGrowth a g) ≤ G' g := by
  have hF := hS.1
  have hmono : Monotone fun n => G^[n] g := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Function.iterate_succ_apply']
    exact (self_and_square_le_admissible_growth hF _).1
  have h1 : baseGrowth a g ≤ G g := hF.2 g
  have h2 : G (baseGrowth a g) ≤ G (G g) := hF.1 h1
  have h3 : g ≤ G (G g) := (self_and_square_le_admissible_growth hF g).1.trans (self_and_square_le_admissible_growth hF (G g)).1
  have h4 : G (G g) * G (G g) ≤ G (G (G g)) := (self_and_square_le_admissible_growth hF _).2
  have h5 : G (G (G g)) ≤ G' g := by
    have : G^[3] g ≤ G^[9] g := hmono (by norm_num)
    exact this.trans (hS.2 g)
  calc g * G (baseGrowth a g) ≤ G (G g) * G (G g) := Nat.mul_le_mul h3 h2
    _ ≤ G' g := h4.trans h5

theorem total_degree_map_le11 {ι R T : Type} [CommSemiring R] [CommSemiring T] (f : R →+* T) (p : MvPolynomial ι R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (support_map_subset f p)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem top_fg_of_fg {Ω : Type} [Field Ω] [CharZero Ω] {κ : IntermediateField ℚ Ω} (h : κ.FG) :
    (⊤ : IntermediateField ℚ κ).FG :=
  IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr h)

end MinorPolynomials

section Relation
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (coeffs11 : γ → k)

theorem eval2_integrality_relation_eq_zero {a : ℕ} {G : ℕ → ℕ} (hDegreeBound24 : RationalExpressionDegreeBound a G) (hLog : LogJacobianBounds.SeparatingLogValuation)
    (hDualDeriv : LogJacobianBounds.DualDerivationsExist2) (hDerivExt : LogJacobianBounds.DerivationBasisExtensionality) (hDerivEval6 : DerivationEvalFormula)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ}
    {g : ℕ} (hg : 𝒮.Size2 ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a) (ϑ : GenericFunctionFieldClosure k s)
    (hW : aeval (trivialAbelianVariety genericVariables ϑ) (subst coeffs11 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (trivialAbelianVariety genericVariables ϑ) (integralityDenominator 𝒮 coeffs11 I) ≠ 0) (l : σ ⊕ Fin r) :
    ∃ q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), q.Monic ∧ q.natDegree ≤ G (baseGrowth a g) ∧
      (∀ n, (q.coeff n).totalDegree ≤ G (baseGrowth a g)) ∧
      q.eval₂ (aeval fun i => aeval (trivialAbelianVariety genericVariables ϑ) (integralityNumerators 𝒮 coeffs11 (fun x => D (coeffs11 x)) I l (some i)) /
          aeval (trivialAbelianVariety genericVariables ϑ) (integralityDenominator 𝒮 coeffs11 I)).toRingHom
        (aeval (trivialAbelianVariety genericVariables ϑ) (integralityNumerators 𝒮 coeffs11 (fun x => D (coeffs11 x)) I l none) /
          aeval (trivialAbelianVariety genericVariables ϑ) (integralityDenominator 𝒮 coeffs11 I)) = 0 := by
  set pt := trivialAbelianVariety genericVariables ϑ
  set f : Option (Fin s → σ ⊕ Fin r) → GenericFunctionFieldClosure k s :=
    fun o => aeval pt (integralityNumerators 𝒮 coeffs11 (fun x => D (coeffs11 x)) I l o) / aeval pt (integralityDenominator 𝒮 coeffs11 I) with hf
  have hsa : s ≤ a := by omega
  have hSubstNe : subst coeffs11 𝒮.W ≠ 0 := by
    intro h0
    have := (monic_option_subst_W 𝒮 coeffs11).ne_zero
    rw [h0, map_zero] at this
    exact this rfl
  have hAuxAll := fun I' => log_deriv_total_degrees_le_base_growth 𝒮 coeffs11 hg hs ha (fun x => D (coeffs11 x)) I' l
  have hP : aeval pt (commonDenominator4 𝒮 coeffs11) ≠ 0 := by
    intro h0; apply hd; simp [integralityDenominator, h0]
  have hnum : ∀ o, (integralityNumerators 𝒮 coeffs11 (fun x => D (coeffs11 x)) I l o).totalDegree ≤ baseGrowth a g ∧
      aeval pt (integralityDenominator 𝒮 coeffs11 I) * f o = aeval pt (integralityNumerators 𝒮 coeffs11 (fun x => D (coeffs11 x)) I l o) := by
    intro o
    refine ⟨?_, mul_div_cancel₀ _ hd⟩
    cases o with
    | none => exact (hAuxAll I).2.2
    | some I' => exact (hAuxAll I').2.1
  have hQuotEq3 : (f ∘ some) = fun I' => aeval pt (jacobianMinorNumerator 𝒮 coeffs11 I') / aeval pt (jacobianMinorNumerator 𝒮 coeffs11 I) := by
    funext I'
    simp only [Function.comp, hf, integralityNumerators, integralityDenominator, Option.elim, map_mul]
    exact mul_div_mul_left _ _ hP
  have hint := generic_log_deriv_quotient_integral 𝒮 coeffs11 hLog hDualDeriv hDerivExt hDerivEval6 hfg D ϑ hW I hd l
  obtain ⟨q, hq, hqSpec, hqc, hqLast⟩ := hDegreeBound24 (baseGrowth a g) s k (GenericFunctionFieldClosure k s) (Fin s → σ ⊕ Fin r) pt (subst coeffs11 𝒮.W)
    (integralityDenominator 𝒮 coeffs11 I) (integralityNumerators 𝒮 coeffs11 (fun x => D (coeffs11 x)) I l) f hsa hSubstNe (hAuxAll I).1 hW (hAuxAll I).2.1 hd hnum
    (algebraicIndependent_genericParams (k := k)) (by rw [hQuotEq3]; exact hint)
  exact ⟨q, hq, hqSpec, hqc, hqLast⟩

theorem exists_uniform_integral_relation {a : ℕ} {G G' : ℕ → ℕ} (hForward4 : ForwardStep a G G') (hDegreeBound24 : RationalExpressionDegreeBound a G)
    (hLog : LogJacobianBounds.SeparatingLogValuation) (hDualDeriv : LogJacobianBounds.DualDerivationsExist2) (hDerivExt : LogJacobianBounds.DerivationBasisExtensionality)
    (hDerivEval6 : DerivationEvalFormula) (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k)
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (hg : 𝒮.Size2 ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a)
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    ∃ Q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), Q.Monic ∧ Q.natDegree = G' g ∧
      (∀ n, (Q.coeff n).totalDegree ≤ G' g) ∧ ∀ ϑ : GenericFunctionFieldClosure k s,
        aeval (trivialAbelianVariety genericVariables ϑ) (subst coeffs11 𝒮.W) = 0 → aeval (trivialAbelianVariety genericVariables ϑ) (integralityDenominator 𝒮 coeffs11 I) ≠ 0 →
        Q.eval₂ (aeval fun i => aeval (trivialAbelianVariety genericVariables ϑ) (integralityNumerators 𝒮 coeffs11 (fun x => D (coeffs11 x)) I l (some i)) /
            aeval (trivialAbelianVariety genericVariables ϑ) (integralityDenominator 𝒮 coeffs11 I)).toRingHom
          (aeval (trivialAbelianVariety genericVariables ϑ) (integralityNumerators 𝒮 coeffs11 (fun x => D (coeffs11 x)) I l none) /
            aeval (trivialAbelianVariety genericVariables ϑ) (integralityDenominator 𝒮 coeffs11 I)) = 0 := by
  classical
  set optionPoly := optionEquivLeft k (Fin s) (subst coeffs11 𝒮.W)
  set roots := (optionPoly.map (algebraMap (MvPolynomial (Fin s) k) (GenericFunctionFieldClosure k s))).roots.toFinset
  have hMapNe : optionPoly.map (algebraMap (MvPolynomial (Fin s) k) (GenericFunctionFieldClosure k s)) ≠ 0 :=
    ((monic_option_subst_W 𝒮 coeffs11).map _).ne_zero
  have hmem : ∀ ϑ, ϑ ∈ roots ↔ aeval (trivialAbelianVariety genericVariables ϑ) (subst coeffs11 𝒮.W) = 0 := by
    intro ϑ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hMapNe, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def, aeval_option_equiv_left_generic]
  have hcard : roots.card ≤ g :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans
      ((natDegree_option_subst_W_le 𝒮 coeffs11).trans hg.2.1.1)))
  let good : GenericFunctionFieldClosure k s → Prop := fun ϑ =>
    aeval (trivialAbelianVariety genericVariables ϑ) (subst coeffs11 𝒮.W) = 0 ∧ aeval (trivialAbelianVariety genericVariables ϑ) (integralityDenominator 𝒮 coeffs11 I) ≠ 0
  let chosenLiftMap : GenericFunctionFieldClosure k s → Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k) := fun ϑ =>
    if h : good ϑ then Classical.choose
      (eval2_integrality_relation_eq_zero 𝒮 coeffs11 hDegreeBound24 hLog hDualDeriv hDerivExt hDerivEval6 hfg D hg hs ha ϑ h.1 I h.2 l) else 1
  have hq : ∀ ϑ, (chosenLiftMap ϑ).Monic ∧ (chosenLiftMap ϑ).natDegree ≤ G (baseGrowth a g) ∧
      ∀ n, ((chosenLiftMap ϑ).coeff n).totalDegree ≤ G (baseGrowth a g) := by
    intro ϑ
    by_cases h : good ϑ
    · have := Classical.choose_spec
        (eval2_integrality_relation_eq_zero 𝒮 coeffs11 hDegreeBound24 hLog hDualDeriv hDerivExt hDerivEval6 hfg D hg hs ha ϑ h.1 I h.2 l)
      simp only [chosenLiftMap, dite_eq_left h]
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    · simp only [chosenLiftMap, dite_eq_right h]
      refine ⟨Polynomial.monic_one, by simp, fun n => ?_⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
  set Q₀ := ∏ ϑ ∈ roots, chosenLiftMap ϑ
  have hMonic : Q₀.Monic := Polynomial.monic_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1
  have hbound : roots.card * G (baseGrowth a g) ≤ G' g :=
    (Nat.mul_le_mul_right _ hcard).trans (mul_growth_base_growth_le_forward_growth hForward4 g)
  have hQNatDegree : Q₀.natDegree ≤ G' g := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1]
    refine (Finset.sum_le_sum fun ϑ _ => (hq ϑ).2.1).trans ?_
    simpa using hbound
  have hCoeffDeg : ∀ n, (Q₀.coeff n).totalDegree ≤ G' g := by
    intro n
    refine (coeff_total_degree_prod_le2 roots chosenLiftMap (fun _ => G (baseGrowth a g)) (fun ϑ _ => (hq ϑ).2.2) n).trans ?_
    simpa using hbound
  obtain ⟨hMonic27, hNatDeg10⟩ := monic_mul_X_pow_nat_degree hMonic hQNatDegree
  refine ⟨Q₀ * Polynomial.X ^ (G' g - Q₀.natDegree), hMonic27, hNatDeg10,
    coeff_total_degree_mul_X_pow_le hCoeffDeg _, fun ϑ hW hd => ?_⟩
  have hGood : good ϑ := ⟨hW, hd⟩
  have hRootMem : ϑ ∈ roots := (hmem ϑ).2 hW
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_finsetProd]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero hRootMem ?_) _
  have := Classical.choose_spec
    (eval2_integrality_relation_eq_zero 𝒮 coeffs11 hDegreeBound24 hLog hDualDeriv hDerivExt hDerivEval6 hfg D hg hs ha ϑ hGood.1 I hGood.2 l)
  simp only [chosenLiftMap, dite_eq_left hGood]
  exact this.2.2.2

end Relation

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.LogDerivIntegralRelations

namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses LogDerivIntegralRelations
open ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.LogDerivIntegralRelations.isTangentSolution ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.LogDerivIntegralRelations.boundCondition ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.LogDerivIntegralRelations.ForGenericSequence

theorem integrality_over_finitely_generated : IntegralRelationsAssembly := by
  intro hLog hDualDeriv hDerivExt hDerivEval6 hAuxHyp a G G' hForward4 hDegreeBound24 γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ c κ hc D hκ hs ha hg
  classical
  set coeffs11 : γ → κ := fun x => ⟨c x, hc x⟩ with hHeightBound
  set derivCoeffs4 : γ → κ := fun x => D (coeffs11 x) with hdk
  have hfg : (⊤ : IntermediateField ℚ κ).FG := top_fg_of_fg hκ
  choose Q hMonic27 hNatDeg10 hCoeffBound36 hQe using
    fun I l => exists_uniform_integral_relation 𝒮 coeffs11 hForward4 hDegreeBound24 hLog hDualDeriv hDerivExt hDerivEval6 hfg D hg hs ha I l
  refine ⟨fun I l k => MvPolynomial.map (algebraMap κ Ω) ((Q I l).coeff k),
    fun I l k => (total_degree_map_le11 _ _).trans (hCoeffBound36 I l k), ?_⟩
  intro S' _ _ t ϑ
  intro c' hreg I y hySpec v hvAux l
  have he : ∀ h, evalCoeffPoly c' t ϑ h = aeval (trivialAbelianVariety t ϑ) (subst coeffs11 h) := fun h => eval_coeff_poly_eq_aeval_subst coeffs11 t ϑ h
  have hB : evalCoeffPoly c' t ϑ 𝒮.B ≠ 0 := fun h0 => hreg.2.2 l (by simp [ScaledEmbedding.coord2, h0])
  have hA : ∀ l', evalCoeffPoly c' t ϑ (𝒮.A l') ≠ 0 := fun l' h0 => hreg.2.2 l' (by simp [ScaledEmbedding.coord2, h0])
  have hP : aeval (trivialAbelianVariety t ϑ) (commonDenominator4 𝒮 coeffs11) ≠ 0 := by
    simp only [commonDenominator4, map_mul, map_prod, ← he]
    exact mul_ne_zero (mul_ne_zero hreg.2.1 hB) (Finset.prod_ne_zero_iff.mpr fun l' _ => hA l')
  have hScaleEq : ∀ I', 𝒮.logDerivMinor c' t ϑ I' * aeval (trivialAbelianVariety t ϑ) (commonDenominator4 𝒮 coeffs11) ^ s = aeval (trivialAbelianVariety t ϑ) (jacobianMinorNumerator 𝒮 coeffs11 I') :=
    fun I' => minor_mul_denom_pow_eq_aeval 𝒮 coeffs11 t ϑ hP I'
  have hμ : aeval (trivialAbelianVariety t ϑ) (jacobianMinorNumerator 𝒮 coeffs11 I) ≠ 0 := by
    rw [← hScaleEq I]
    exact mul_ne_zero hySpec (pow_ne_zero _ hP)
  have hd : aeval (trivialAbelianVariety t ϑ) (integralityDenominator 𝒮 coeffs11 I) ≠ 0 := by
    simp only [integralityDenominator, map_mul]
    exact mul_ne_zero hP hμ
  have hvEq : v l = aeval (trivialAbelianVariety t ϑ) (integralityNumerators 𝒮 coeffs11 derivCoeffs4 I l none) / aeval (trivialAbelianVariety t ϑ) (integralityDenominator 𝒮 coeffs11 I) :=
    eq_div_of_mul_eq hd (eliminated_log_deriv_eq_aeval 𝒮 coeffs11 t ϑ derivCoeffs4 hP I y hvAux l)
  have hQuotEq3 : (fun I' => 𝒮.logDerivMinor c' t ϑ I' / 𝒮.logDerivMinor c' t ϑ I) =
      fun I' => aeval (trivialAbelianVariety t ϑ) (integralityNumerators 𝒮 coeffs11 derivCoeffs4 I l (some I')) / aeval (trivialAbelianVariety t ϑ) (integralityDenominator 𝒮 coeffs11 I) := by
    funext I'
    simp only [integralityNumerators, integralityDenominator, Option.elim, map_mul]
    rw [mul_div_mul_left _ _ hP, ← hScaleEq I', ← hScaleEq I, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
  set F := integralityDenominator 𝒮 coeffs11 I * homogenizedCoeffPolyEval (Q I l) (G' g) (G' g) (integralityNumerators 𝒮 coeffs11 derivCoeffs4 I l) (integralityDenominator 𝒮 coeffs11 I) with hF
  have hgen : ∀ θ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)),
      Polynomial.aeval θ (optionEquivLeft κ (Fin s) (subst coeffs11 𝒮.W)) = 0 →
        Polynomial.aeval θ (optionEquivLeft κ (Fin s) F) = 0 := by
    intro θ hθ
    rw [aeval_option_equiv_left_generic] at hθ ⊢
    by_cases h0 : aeval (trivialAbelianVariety genericVariables θ) (integralityDenominator 𝒮 coeffs11 I) = 0
    · simp [F, h0]
    · rw [hF, map_mul, map_homogenized_comp _ (Q I l) _ _ (hNatDeg10 I l).le (hCoeffBound36 I l) _ _ h0, hQe I l θ hθ h0]
      simp
  have hspec := hAuxHyp κ s _ _ (monic_option_subst_W 𝒮 coeffs11) hgen S' t ϑ
    (by rw [eval2_option_equiv_left_eq_aeval5, ← he]; exact hreg.1)
  rw [eval2_option_equiv_left_eq_aeval5, hF, map_mul, map_homogenized_comp _ (Q I l) _ _ (hNatDeg10 I l).le (hCoeffBound36 I l) _ _ hd] at hspec
  have hFactorZero := (mul_eq_zero.mp ((mul_eq_zero.mp hspec).resolve_left hd)).resolve_left (pow_ne_zero _ hd)
  rw [eval2_monic_eq_pow_add_sum _ (hMonic27 I l) (hNatDeg10 I l), ← hQuotEq3, ← hvEq] at hFactorZero
  simpa [MvPolynomial.aeval_map_algebraMap] using hFactorZero

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
