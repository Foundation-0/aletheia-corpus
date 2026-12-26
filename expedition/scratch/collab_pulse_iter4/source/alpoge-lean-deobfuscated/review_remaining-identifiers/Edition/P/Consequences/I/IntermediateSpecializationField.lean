/- Reading edition
Constructs an intermediate specialization fixing prescribed coordinates, with the
remaining coordinates generating a field and a selected subfamily forming a transcendence
basis.
-/

module
public import P.Consequences.E.ExplicitLogCotangentHeightStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.BoundedAlgebraicityStatement
open MvPolynomial

private lemma is_integral_of_unit_leading_coeff {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {p : Polynomial R} {y : S} (hp : p.eval₂ (algebraMap R S) y = 0) (hu : IsUnit p.leadingCoeff) :
    IsIntegral R y := by
  have h1 : IsIntegral R (algebraMap R S p.leadingCoeff * y) :=
    (algebraMap R S).isIntegralElem_leadingCoeff_mul p y hp
  obtain ⟨u, hu⟩ := hu
  have h2 : y = algebraMap R S ↑u⁻¹ * (algebraMap R S p.leadingCoeff * y) := by
    rw [← mul_assoc, ← map_mul, ← hu, Units.inv_mul, map_one, one_mul]
  rw [h2]
  exact isIntegral_algebraMap.mul h1

private lemma exists_preimage_of_aeval_eq_zero {E K : Type} [Field E] [IsAlgClosed E] [Field K]
    [Algebra E K] {q : Polynomial E} (hq : q ≠ 0) {y : K} (hy : Polynomial.aeval y q = 0) :
    ∃ r, algebraMap E K r = y := by
  have hi : IsIntegral E y := (show IsAlgebraic E y from ⟨q, hq, hy⟩).isIntegral
  exact RingHom.mem_range.mp (minpoly.mem_range_of_degree_eq_one E y
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hi)))

private lemma away_map_algebra_map {R P : Type} [CommRing R] [CommRing P] (f : R →+* P) (r x : R) :
    Localization.awayMap f r (algebraMap R (Localization.Away r) x) =
      algebraMap P (Localization.Away (f r)) (f x) :=
  IsLocalization.map_eq _ _

section
variable (E : Type) {Ω γ ι : Type} [Field E] [Field Ω] [Algebra E Ω] (W : γ ⊕ ι → Ω) (U : Finset γ)
  (T : Finset ι)

private abbrev EvaluationQuotient := MvPolynomial (γ ⊕ ι) E ⧸ RingHom.ker (aeval (R := E) W)

private abbrev selectedVariablesToQuotient : MvPolynomial (U ⊕ T) E →+* EvaluationQuotient E W :=
  (Ideal.Quotient.mk _).comp
    (rename (Sum.map Subtype.val Subtype.val) : MvPolynomial (U ⊕ T) E →ₐ[E] MvPolynomial (γ ⊕ ι) E).toRingHom

private abbrev Loc (a : MvPolynomial (U ⊕ T) E) := Localization.Away (selectedVariablesToQuotient E W U T a)

end

private lemma exists_specialisation_domain {E Ω γ ι : Type} [Field E] [Field Ω] [Algebra E Ω]
    [Fintype γ] [Fintype ι] (W : γ ⊕ ι → Ω) (c : γ → E) (x : ι → E) (U : Finset γ) (T : Finset ι)
    (hWitness : AlgebraicIndependent E (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t)))
    (hSpecializes6 : SpecializesPolynomialRelations E W (Sum.elim c x))
    (hinl : ∀ j, ∃ P : Polynomial (MvPolynomial U E),
      P.eval₂ (aeval fun u : U => W (.inl u)).toRingHom (W (.inl j)) = 0 ∧
        aeval (fun u : U => c u) P.leadingCoeff ≠ 0)
    (hinr : ∀ i, ∃ P : Polynomial (MvPolynomial (U ⊕ T) E),
      P.eval₂ (aeval (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t))).toRingHom (W (.inr i)) = 0 ∧
        aeval (Sum.elim (fun u : U => c u) fun t : T => x t) P.leadingCoeff ≠ 0) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra E D) (Θ : MvPolynomial (γ ⊕ ι) E →ₐ[E] D)
      (s : MvPolynomial (γ ⊕ ι) E), Θ s ≠ 0 ∧ (∀ y, ∃ t n, y * Θ s ^ n = Θ t) ∧
      (∀ t, aeval W t = 0 → Θ t = 0) ∧ (∀ t, Θ t = 0 → aeval (Sum.elim c x) t = 0) ∧
      (∀ r : MvPolynomial (U ⊕ T) E, Θ (rename (Sum.map Subtype.val Subtype.val) r) = 0 ↔
        aeval (Sum.elim (fun u : U => C (c u)) (X : T → MvPolynomial T E)) r = 0) := by
  classical
  choose relPolys hPL hMapLeadingCoeffNe using hinl
  choose relPoly2 hPR hEvalLeadingCoeffNe using hinr
  have hCompEq23 : W ∘ Sum.map Subtype.val Subtype.val =
      Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t) := by
    funext k; cases k <;> rfl
  have hce : Sum.elim c x ∘ Sum.map (Subtype.val : U → γ) (Subtype.val : T → ι) =
      Sum.elim (fun u : U => c u) fun t : T => x t := by
    funext k; cases k <;> rfl
  obtain ⟨a, hacx, haSpec, hdR⟩ : ∃ a : MvPolynomial (U ⊕ T) E,
      aeval (Sum.elim (fun u : U => c u) fun t : T => x t) a ≠ 0 ∧
      (∀ j, rename (Sum.inl : U → U ⊕ T) (relPolys j).leadingCoeff ∣ a) ∧ ∀ i, (relPoly2 i).leadingCoeff ∣ a := by
    refine ⟨(∏ j, rename (Sum.inl : U → U ⊕ T) (relPolys j).leadingCoeff) * ∏ i, (relPoly2 i).leadingCoeff, ?_,
      fun j => dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _,
      fun i => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _⟩
    rw [map_mul, map_prod, map_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun i _ => hEvalLeadingCoeffNe i)
    rw [aeval_rename]
    exact hMapLeadingCoeffNe j
  have ha : a ≠ 0 := by rintro rfl; exact hacx (map_zero _)
  obtain ⟨κ, hκ, hKappaSpec7⟩ : ∃ κ : EvaluationQuotient E W →ₐ[E] Ω, Function.Injective κ ∧
      ∀ t, κ (Ideal.Quotient.mk _ t) = aeval W t :=
    ⟨Ideal.kerLiftAlg (aeval (R := E) W), Ideal.kerLiftAlg_injective _, fun t => Ideal.kerLiftAlg_mk _ _⟩
  have hKappaQuot : ∀ q, κ (selectedVariablesToQuotient E W U T q) =
      aeval (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t)) q := by
    intro q
    rw [selectedVariablesToQuotient, RingHom.comp_apply]
    rw [hKappaSpec7]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [aeval_rename, hCompEq23]
  have hg0 : Function.Injective (selectedVariablesToQuotient E W U T) := by
    intro q₁ q₂ h
    have h' := congrArg κ h
    rw [hKappaQuot, hKappaQuot] at h'
    exact hWitness h'
  haveI : (RingHom.ker (aeval (R := E) W)).IsPrime := RingHom.ker_isPrime _
  haveI : IsDomain (EvaluationQuotient E W) := Ideal.Quotient.isDomain _
  have hga : selectedVariablesToQuotient E W U T a ≠ 0 := (map_ne_zero_iff _ hg0).mpr ha
  haveI : IsDomain (Localization.Away a) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  haveI : IsDomain (Loc E W U T a) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hga)
  haveI : IsIntegrallyClosed (Localization.Away a) :=
    isIntegrallyClosed_of_isLocalization (R := MvPolynomial (U ⊕ T) E) (S := Localization.Away a)
      (M := Submonoid.powers a) (hM := powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  letI : Algebra (Localization.Away a) (Loc E W U T a) :=
    (Localization.awayMap (selectedVariablesToQuotient E W U T) a).toAlgebra
  have hcomm : ∀ r, algebraMap (Localization.Away a) (Loc E W U T a) (algebraMap _ _ r) =
      algebraMap (EvaluationQuotient E W) (Loc E W U T a) (selectedVariablesToQuotient E W U T r) := fun r => by
    rw [RingHom.algebraMap_toAlgebra]
    exact away_map_algebra_map _ _ _
  have hgB : Function.Injective (algebraMap (Localization.Away a) (Loc E W U T a)) :=
    Localization.awayMap_injective_iff.mpr fun z hz =>
      ⟨0, by rw [pow_zero, one_mul]; exact hg0 (hz.trans (map_zero _).symm)⟩
  haveI : FaithfulSMul (Localization.Away a) (Loc E W U T a) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hgB
  have hEvalZero82 : ∀ (p : Polynomial (MvPolynomial (U ⊕ T) E)) (k : γ ⊕ ι),
      p.eval₂ (aeval (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t))).toRingHom (W k) = 0 →
      p.eval₂ (selectedVariablesToQuotient E W U T) (Ideal.Quotient.mk _ (X k)) = 0 := by
    intro p k hp
    apply hκ
    have h := Polynomial.hom_eval₂ p (selectedVariablesToQuotient E W U T) (κ : EvaluationQuotient E W →+* Ω) (Ideal.Quotient.mk _ (X k))
    have h1 : (κ : EvaluationQuotient E W →+* Ω).comp (selectedVariablesToQuotient E W U T) =
        (aeval (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t))).toRingHom :=
      RingHom.ext fun q => hKappaQuot q
    have h2 : (κ : EvaluationQuotient E W →+* Ω) (Ideal.Quotient.mk _ (X k)) = W k := by
      rw [RingHom.coe_coe, hKappaSpec7, aeval_X]
    rw [h1, h2, hp] at h
    rw [map_zero]
    exact h
  have hRelEval : ∀ i, (relPoly2 i).eval₂ (selectedVariablesToQuotient E W U T) (Ideal.Quotient.mk _ (X (.inr i))) = 0 :=
    fun i => hEvalZero82 _ _ (hPR i)
  have hFamilyEval : ∀ j, ((relPolys j).map (rename (Sum.inl : U → U ⊕ T)).toRingHom).eval₂ (selectedVariablesToQuotient E W U T)
      (Ideal.Quotient.mk _ (X (.inl j))) = 0 := by
    intro j
    refine hEvalZero82 _ _ ?_
    rw [Polynomial.eval₂_map]
    have h : (aeval (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t))).toRingHom.comp
        (rename (Sum.inl : U → U ⊕ T)).toRingHom = (aeval fun u : U => W (.inl u)).toRingHom :=
      RingHom.ext fun q => by
        rw [RingHom.comp_apply]
        exact aeval_rename (R := E) _ _ _
    rw [h]
    exact hPL j
  have hLeadNe : ∀ j, (relPolys j).leadingCoeff ≠ 0 := fun j h => hMapLeadingCoeffNe j (by rw [h, map_zero])
  have hunit : ∀ r : MvPolynomial (U ⊕ T) E, r ∣ a → IsUnit (algebraMap _ (Localization.Away a) r) :=
    fun r hr => isUnit_of_dvd_unit (map_dvd _ hr) (IsLocalization.Away.algebraMap_isUnit a)
  have hGenIntegral : ∀ (p : Polynomial (MvPolynomial (U ⊕ T) E)) (k : γ ⊕ ι),
      p.eval₂ (selectedVariablesToQuotient E W U T) (Ideal.Quotient.mk _ (X k)) = 0 → p.leadingCoeff ∣ a →
      IsIntegral (Localization.Away a)
        (algebraMap (EvaluationQuotient E W) (Loc E W U T a) (Ideal.Quotient.mk _ (X k))) := by
    intro p k hp hd
    have hu := hunit _ hd
    refine is_integral_of_unit_leading_coeff (p := p.map (algebraMap _ (Localization.Away a))) ?_ ?_
    · rw [Polynomial.eval₂_map]
      have h : (algebraMap (Localization.Away a) (Loc E W U T a)).comp (algebraMap _ _) =
          (algebraMap (EvaluationQuotient E W) (Loc E W U T a)).comp (selectedVariablesToQuotient E W U T) := RingHom.ext hcomm
      rw [h, ← Polynomial.hom_eval₂, hp, map_zero]
    · rwa [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hu.ne_zero]
  have hMapIntegral : ∀ b : EvaluationQuotient E W,
      IsIntegral (Localization.Away a) (algebraMap (EvaluationQuotient E W) (Loc E W U T a) b) := by
    intro b
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction t using MvPolynomial.induction_on with
    | C r =>
      have h : (Ideal.Quotient.mk _ (C r) : EvaluationQuotient E W) = selectedVariablesToQuotient E W U T (C r) := by
        simp [selectedVariablesToQuotient]
      rw [h, ← hcomm]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
    | mul_X p k hp =>
      rw [map_mul, map_mul]
      refine hp.mul ?_
      cases k with
      | inl j =>
        refine hGenIntegral _ _ (hFamilyEval j) ?_
        rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero]
        · exact haSpec j
        · exact (map_ne_zero_iff _ (rename_injective _ Sum.inl_injective)).mpr (hLeadNe j)
      | inr i => exact hGenIntegral _ _ (hRelEval i) (hdR i)
  haveI : Algebra.IsIntegral (Localization.Away a) (Loc E W U T a) := ⟨fun w => by
    obtain ⟨⟨b, s, n, rfl⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (selectedVariablesToQuotient E W U T a)) w
    dsimp only
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    refine (hMapIntegral b).mul ?_
    have h : IsLocalization.mk' (Loc E W U T a) (1 : EvaluationQuotient E W)
        (⟨selectedVariablesToQuotient E W U T a ^ n, n, rfl⟩ : Submonoid.powers (selectedVariablesToQuotient E W U T a)) =
        algebraMap (Localization.Away a) (Loc E W U T a)
          (IsLocalization.mk' _ (1 : MvPolynomial (U ⊕ T) E)
            (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)) := by
      rw [IsLocalization.mk'_eq_iff_eq_mul]
      change algebraMap (EvaluationQuotient E W) (Loc E W U T a) 1 =
        _ * algebraMap (EvaluationQuotient E W) (Loc E W U T a) (selectedVariablesToQuotient E W U T a ^ n)
      rw [map_one, ← map_pow, ← hcomm, ← map_mul]
      erw [IsLocalization.mk'_spec]
      rw [map_one, map_one]
    rw [h]
    exact isIntegral_algebraMap⟩
  let quotEval : EvaluationQuotient E W →ₐ[E] E :=
    Ideal.Quotient.liftₐ _ (aeval (R := E) (Sum.elim c x)) fun q hq => hSpecializes6 q (RingHom.mem_ker.mp hq)
  have hQuotEvalMk : ∀ t, quotEval (Ideal.Quotient.mk _ t) = aeval (Sum.elim c x) t := fun t => rfl
  have hQuotEvalSel : ∀ r, quotEval (selectedVariablesToQuotient E W U T r) = aeval (Sum.elim (fun u : U => c u) fun t : T => x t) r := by
    intro r
    rw [selectedVariablesToQuotient, RingHom.comp_apply, hQuotEvalMk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [aeval_rename, hce]
  have hUnit : IsUnit ((quotEval : EvaluationQuotient E W →+* E) (selectedVariablesToQuotient E W U T a)) := by
    rw [isUnit_iff_ne_zero, RingHom.coe_coe, hQuotEvalSel]
    exact hacx
  let ψ : Loc E W U T a →+* E := IsLocalization.Away.lift (selectedVariablesToQuotient E W U T a) hUnit
  have hψ : ∀ b, ψ (algebraMap (EvaluationQuotient E W) (Loc E W U T a) b) = quotEval b := fun b =>
    IsLocalization.Away.lift_eq _ hUnit b
  have hPsiAlgebraMap : ∀ r : MvPolynomial (U ⊕ T) E, ψ (algebraMap (Localization.Away a) (Loc E W U T a) (algebraMap _ _ r)) =
      aeval (Sum.elim (fun u : U => c u) fun t : T => x t) r := by
    intro r
    rw [hcomm, hψ, hQuotEvalSel]
  haveI : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  let ev : MvPolynomial (U ⊕ T) E →ₐ[E] MvPolynomial T E :=
    aeval (Sum.elim (fun u : U => C (c u)) X)
  have hEvalComp : ∀ r, aeval (fun t : T => x t) (ev r) =
      aeval (Sum.elim (fun u : U => c u) fun t : T => x t) r := by
    intro r
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext k
    cases k <;> simp
  let evalHom : MvPolynomial (U ⊕ T) E →+* FractionRing (MvPolynomial T E) :=
    (algebraMap _ _).comp ev.toRingHom
  have hEvalZeroIff : ∀ r, evalHom r = 0 ↔ ev r = 0 := fun r =>
    map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial T E) (FractionRing (MvPolynomial T E)))
  have hEvalUnit : IsUnit (evalHom a) := by
    rw [isUnit_iff_ne_zero, Ne, hEvalZeroIff]
    intro h
    apply hacx
    rw [← hEvalComp, h, map_zero]
  let χ : Localization.Away a →+* FractionRing (MvPolynomial T E) := IsLocalization.Away.lift a hEvalUnit
  have hχ : ∀ r : MvPolynomial (U ⊕ T) E, χ (algebraMap _ _ r) = evalHom r := fun r => IsLocalization.Away.lift_eq _ hEvalUnit r
  haveI : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  have hle : RingHom.ker χ ≤ (RingHom.ker ψ).under (Localization.Away a) := by
    intro z hz
    rw [RingHom.mem_ker] at hz
    show ψ (algebraMap (Localization.Away a) (Loc E W U T a) z) = 0
    obtain ⟨⟨y, s, n, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) z
    dsimp only at hz ⊢
    have h1 := IsLocalization.mk'_spec (Localization.Away a) y (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)
    have h2 : evalHom y = 0 := by
      have h := congrArg χ h1
      rw [map_mul, hz, zero_mul, hχ] at h
      exact h.symm
    have h3 : aeval (Sum.elim (fun u : U => c u) fun t : T => x t) y = 0 := by
      rw [← hEvalComp, (hEvalZeroIff y).mp h2, map_zero]
    have h4 := congrArg (fun w => ψ (algebraMap (Localization.Away a) (Loc E W U T a) w)) h1
    simp only [map_mul, hPsiAlgebraMap, h3, map_pow] at h4
    exact (mul_eq_zero.mp h4).resolve_right (pow_ne_zero _ hacx)
  obtain ⟨P, hPQ, hP, hLiesOver⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := RingHom.ker χ)
    (q := (RingHom.ker ψ).under (Localization.Away a)) (RingHom.ker ψ) hle
  haveI := hP
  let Θ : MvPolynomial (γ ⊕ ι) E →ₐ[E] Loc E W U T a ⧸ P :=
    (Ideal.Quotient.mkₐ E P).comp
      ((IsScalarTower.toAlgHom E (EvaluationQuotient E W) (Loc E W U T a)).comp (Ideal.Quotient.mkₐ E _))
  have hΘ : ∀ t, Θ t = 0 ↔
      algebraMap (EvaluationQuotient E W) (Loc E W U T a) (Ideal.Quotient.mk _ t) ∈ P := fun t =>
    Ideal.Quotient.eq_zero_iff_mem
  have hUnitAux2 : ∀ r, Θ (rename (Sum.map Subtype.val Subtype.val) r) = 0 ↔
      aeval (Sum.elim (fun u : U => C (c u)) (X : T → MvPolynomial T E)) r = 0 := by
    intro r
    rw [hΘ]
    change algebraMap (EvaluationQuotient E W) (Loc E W U T a) (selectedVariablesToQuotient E W U T r) ∈ P ↔ _
    rw [← hcomm, ← hEvalZeroIff, ← hχ r, ← RingHom.mem_ker, hLiesOver.over]
    rfl
  have hKerLe : ∀ t, aeval W t = 0 → Θ t = 0 := by
    intro t ht
    rw [hΘ, Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr ht), map_zero]
    exact P.zero_mem
  have hspec : ∀ t, Θ t = 0 → aeval (Sum.elim c x) t = 0 := by
    intro t ht
    have h := RingHom.mem_ker.mp (hPQ ((hΘ t).mp ht))
    rw [hψ, hQuotEvalMk] at h
    exact h
  have hs : Θ (rename (Sum.map Subtype.val Subtype.val) a) ≠ 0 := by
    rw [Ne, hUnitAux2, ← hEvalZeroIff]
    exact hEvalUnit.ne_zero
  have hgen : ∀ y, ∃ t n, y * Θ (rename (Sum.map Subtype.val Subtype.val) a) ^ n = Θ t := by
    intro y
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨b, s, n, rfl⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (selectedVariablesToQuotient E W U T a)) w
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨t, n, ?_⟩
    have h1 := IsLocalization.mk'_spec (Loc E W U T a) (Ideal.Quotient.mk _ t)
      (⟨selectedVariablesToQuotient E W U T a ^ n, n, rfl⟩ : Submonoid.powers (selectedVariablesToQuotient E W U T a))
    have h2 := congrArg (Ideal.Quotient.mk P) h1
    rw [map_mul] at h2
    have h3 : Θ (rename (Sum.map Subtype.val Subtype.val) a) ^ n =
        Ideal.Quotient.mk P (algebraMap (EvaluationQuotient E W) (Loc E W U T a) (selectedVariablesToQuotient E W U T a ^ n)) := by
      rw [map_pow, map_pow]
      rfl
    dsimp only
    rw [h3]
    exact h2
  exact ⟨_, inferInstance, inferInstance, inferInstance, Θ, _, hs, hgen, hKerLe, hspec, hUnitAux2⟩

private lemma exists_fraction_field_specialisation {E Ω γ ι D : Type} [Field E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    [CommRing D] [IsDomain D] [Algebra E D] (W : γ ⊕ ι → Ω) (c : γ → E) (x : ι → E) (U : Finset γ)
    (T : Finset ι)
    (hinl : ∀ j, ∃ P : Polynomial (MvPolynomial U E),
      P.eval₂ (aeval fun u : U => W (.inl u)).toRingHom (W (.inl j)) = 0 ∧
        aeval (fun u : U => c u) P.leadingCoeff ≠ 0)
    (hinr : ∀ i, ∃ P : Polynomial (MvPolynomial (U ⊕ T) E),
      P.eval₂ (aeval (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t))).toRingHom (W (.inr i)) = 0 ∧
        aeval (Sum.elim (fun u : U => c u) fun t : T => x t) P.leadingCoeff ≠ 0)
    (specialization2 : MvPolynomial (γ ⊕ ι) E →ₐ[E] D) (s : MvPolynomial (γ ⊕ ι) E) (hs : specialization2 s ≠ 0)
    (hgen : ∀ y, ∃ t n, y * specialization2 s ^ n = specialization2 t) (hKernelEq : ∀ t, aeval W t = 0 → specialization2 t = 0)
    (hspec : ∀ t, specialization2 t = 0 → aeval (Sum.elim c x) t = 0)
    (hUnitAux2 : ∀ r : MvPolynomial (U ⊕ T) E, specialization2 (rename (Sum.map Subtype.val Subtype.val) r) = 0 ↔
      aeval (Sum.elim (fun u : U => C (c u)) (X : T → MvPolynomial T E)) r = 0) :
    ∃ points10 : ι → FractionRing D,
      SpecializesPolynomialRelations E W (Sum.elim (fun j => algebraMap E (FractionRing D) (c j)) points10) ∧
        IntermediateField.adjoin E (Set.range points10) = ⊤ ∧ IsTranscendenceBasis E (fun t : T => points10 t) ∧
        SpecializesPolynomialRelations E points10 x := by
  classical
  choose relPolys hPL hMapLeadingCoeffNe using hinl
  choose relPoly2 hPR hAbsEstimate using hinr
  have hCompEq23 : W ∘ Sum.map Subtype.val Subtype.val =
      Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t) := by
    funext k; cases k <;> rfl
  let Θ : MvPolynomial (γ ⊕ ι) E →ₐ[E] FractionRing D :=
    (IsScalarTower.toAlgHom E D (FractionRing D)).comp specialization2
  have h0 : ∀ t, Θ t = 0 ↔ specialization2 t = 0 := fun t =>
    map_eq_zero_iff (algebraMap D (FractionRing D)) (IsFractionRing.injective D _)
  have hC : ∀ r, Θ (C r) = algebraMap E (FractionRing D) r := fun r => Θ.commutes r
  have homogeneousEvaluation : ∀ r : MvPolynomial (U ⊕ T) E,
      aeval (fun t : T => x t) (aeval (Sum.elim (fun u : U => C (c u)) (X : T → MvPolynomial T E)) r) =
        aeval (Sum.elim (fun u : U => c u) fun t : T => x t) r := by
    intro r
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext k
    cases k <;> simp
  have hEvalZero82 : ∀ {σ : Type} (p : Polynomial (MvPolynomial σ E))
      (f : MvPolynomial σ E →ₐ[E] MvPolynomial (γ ⊕ ι) E) (k : γ ⊕ ι),
      p.eval₂ ((aeval (R := E) W).toRingHom.comp f.toRingHom) (W k) = 0 →
        p.eval₂ (Θ.toRingHom.comp f.toRingHom) (Θ (X k)) = 0 := by
    intro σ p f k hp
    have h := Polynomial.hom_eval₂ p f.toRingHom (aeval (R := E) W).toRingHom (X k)
    have hX : (aeval (R := E) W).toRingHom (X k) = W k := aeval_X _ _
    rw [hX, hp] at h
    have h' := Polynomial.hom_eval₂ p f.toRingHom Θ.toRingHom (X k)
    exact h'.symm.trans ((h0 _).mpr (hKernelEq _ h))
  have hU : ∀ u : U, Θ (X (.inl u)) = algebraMap E _ (c u) := by
    intro u
    have h := (hUnitAux2 (X (.inl u) - C (c u))).mpr (by simp)
    rw [map_sub, rename_X, rename_C] at h
    have h' := (h0 _).mpr h
    rw [map_sub, hC, sub_eq_zero] at h'
    exact h'
  have hL : ∀ j, Θ (X (.inl j)) = algebraMap E _ (c j) := by
    intro j
    have hThetaComp : Θ.comp (rename fun u : U => (Sum.inl (u : γ) : γ ⊕ ι)) =
        (Algebra.ofId E (FractionRing D)).comp (aeval fun u : U => c u) := by
      apply MvPolynomial.algHom_ext
      intro u
      show Θ (rename _ (X u)) = Algebra.ofId E _ (aeval (R := E) (fun u : U => c u) (X u))
      rw [rename_X, aeval_X, Algebra.ofId_apply]
      exact hU u
    have hcomp : (aeval (R := E) W).toRingHom.comp
        (rename fun u : U => (Sum.inl (u : γ) : γ ⊕ ι)).toRingHom =
          (aeval fun u : U => W (.inl u)).toRingHom :=
      RingHom.ext fun q => by
        rw [RingHom.comp_apply]
        exact aeval_rename (R := E) _ _ _
    have h1 := hEvalZero82 (relPolys j) (rename fun u : U => (Sum.inl (u : γ) : γ ⊕ ι)) (.inl j)
      (by rw [hcomp]; exact hPL j)
    have e1 : Θ.toRingHom.comp (rename fun u : U => (Sum.inl (u : γ) : γ ⊕ ι)).toRingHom =
        (algebraMap E (FractionRing D)).comp (aeval (R := E) fun u : U => c u).toRingHom :=
      congrArg AlgHom.toRingHom hThetaComp
    rw [e1] at h1
    have h2 : Polynomial.aeval (Θ (X (.inl j)))
        ((relPolys j).map (aeval (R := E) fun u : U => c u).toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact h1
    have hq : (relPolys j).map (aeval (R := E) fun u : U => c u).toRingHom ≠ 0 := by
      intro h
      apply hMapLeadingCoeffNe j
      have h' := congrArg (fun q => Polynomial.coeff q (relPolys j).natDegree) h
      simpa [Polynomial.coeff_map] using h'
    obtain ⟨r, hr⟩ := exists_preimage_of_aeval_eq_zero hq h2
    have h3 : specialization2 (X (.inl j) - C r) = 0 := by
      rw [← h0, map_sub, hC, hr, sub_self]
    have h4 := hspec _ h3
    rw [map_sub, aeval_X, aeval_C, Sum.elim_inl, Algebra.algebraMap_self, RingHom.id_apply,
      sub_eq_zero] at h4
    rw [← hr, h4]
  let points10 : ι → FractionRing D := fun i => Θ (X (.inr i))
  have hThetaEq : ∀ t, Θ t = aeval (Sum.elim (fun j => algebraMap E _ (c j)) points10) t := by
    intro t
    have h := DFunLike.congr_fun (MvPolynomial.aeval_unique Θ) t
    have hThetaX : (⇑Θ ∘ X) = Sum.elim (fun j => algebraMap E _ (c j)) points10 := by
      funext k
      cases k with
      | inl j => exact hL j
      | inr i => rfl
    rw [hThetaX] at h
    exact h
  have hadj : IntermediateField.adjoin E (Set.range points10) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hTheta14 : ∀ t, Θ t ∈ IntermediateField.adjoin E (Set.range points10) := by
      intro t
      rw [hThetaEq]
      induction t using MvPolynomial.induction_on with
      | C r => rw [aeval_C]; exact IntermediateField.algebraMap_mem _ r
      | add p q hp hq => rw [map_add]; exact IntermediateField.add_mem _ hp hq
      | mul_X p k hp =>
        rw [map_mul, aeval_X]
        refine IntermediateField.mul_mem _ hp ?_
        cases k with
        | inl j => exact IntermediateField.algebraMap_mem _ _
        | inr i => exact IntermediateField.subset_adjoin E _ ⟨i, rfl⟩
    have hs' : Θ s ≠ 0 := fun h => hs ((h0 s).mp h)
    have hD : ∀ y : D, algebraMap D (FractionRing D) y ∈ IntermediateField.adjoin E (Set.range points10) := by
      intro y
      obtain ⟨t, n, h⟩ := hgen y
      have h1 : algebraMap D (FractionRing D) y * Θ s ^ n = Θ t := by
        have h' := congrArg (algebraMap D (FractionRing D)) h
        rw [map_mul, map_pow] at h'
        exact h'
      have h2 : algebraMap D (FractionRing D) y = Θ t / Θ s ^ n := by
        rw [eq_div_iff (pow_ne_zero _ hs'), h1]
      rw [h2]
      exact IntermediateField.div_mem _ (hTheta14 t) (IntermediateField.pow_mem _ (hTheta14 s) n)
    obtain ⟨y, y', -, rfl⟩ := IsFractionRing.div_surjective (A := D) z
    exact IntermediateField.div_mem _ (hD y) (hD y')
  have hind : AlgebraicIndependent E (fun t : T => points10 t) := by
    rw [algebraicIndependent_iff]
    intro q hq
    have h : Θ (rename (Sum.map Subtype.val Subtype.val) (rename (Sum.inr : T → U ⊕ T) q)) = 0 := by
      rw [hThetaEq, aeval_rename, aeval_rename]
      exact hq
    have h2 := (hUnitAux2 _).mp ((h0 _).mp h)
    rw [aeval_rename] at h2
    simpa using h2
  have hS : ∀ i, IsAlgebraic (Algebra.adjoin E (Set.range fun t : T => points10 t)) (points10 i) := by
    intro i
    let m : MvPolynomial (U ⊕ T) E →ₐ[E] Algebra.adjoin E (Set.range fun t : T => points10 t) :=
      aeval (Sum.elim (fun u : U => algebraMap E (Algebra.adjoin E (Set.range fun t : T => points10 t)) (c u))
        fun t : T => (⟨points10 t, Algebra.subset_adjoin ⟨t, rfl⟩⟩ : Algebra.adjoin E (Set.range fun t : T => points10 t)))
    have hm : (IsScalarTower.toAlgHom E (Algebra.adjoin E (Set.range fun t : T => points10 t)) (FractionRing D)).comp m =
        Θ.comp (rename (Sum.map Subtype.val Subtype.val)) := by
      apply MvPolynomial.algHom_ext
      intro k
      rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, IsScalarTower.coe_toAlgHom', aeval_X]
      cases k with
      | inl u =>
        rw [Sum.elim_inl, ← IsScalarTower.algebraMap_apply]
        exact (hU u).symm
      | inr t => rfl
    refine ⟨(relPoly2 i).map m.toRingHom, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun q => Polynomial.coeff q (relPoly2 i).natDegree) h
      simp only [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h1
      have h2 : Θ (rename (Sum.map Subtype.val Subtype.val) (relPoly2 i).leadingCoeff) = 0 := by
        rw [← AlgHom.comp_apply, ← hm, AlgHom.comp_apply]
        change algebraMap _ _ (m.toRingHom (relPoly2 i).leadingCoeff) = 0
        rw [h1, map_zero]
      apply hAbsEstimate i
      rw [← homogeneousEvaluation, (hUnitAux2 _).mp ((h0 _).mp h2), map_zero]
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have e1 : (algebraMap (Algebra.adjoin E (Set.range fun t : T => points10 t)) (FractionRing D)).comp m.toRingHom =
          Θ.toRingHom.comp (rename (Sum.map Subtype.val Subtype.val)).toRingHom :=
        congrArg AlgHom.toRingHom hm
      rw [e1]
      refine hEvalZero82 (relPoly2 i) (rename (Sum.map Subtype.val Subtype.val)) (.inr i) ?_
      have hcomp : (aeval (R := E) W).toRingHom.comp (rename (Sum.map Subtype.val Subtype.val)).toRingHom =
          (aeval (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t))).toRingHom :=
        RingHom.ext fun q => by
          rw [RingHom.comp_apply]
          exact (aeval_rename (R := E) _ _ _).trans (congrArg (fun f => aeval f q) hCompEq23)
      rw [hcomp]
      exact hPR i
  have halg : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range fun t : T => points10 t)) (FractionRing D) := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    have htop : (⊤ : IntermediateField E (FractionRing D)) ≤
        (algebraicClosure (IntermediateField.adjoin E (Set.range fun t : T => points10 t))
          (FractionRing D)).restrictScalars E := by
      rw [← hadj, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact mem_algebraicClosure_iff.mpr (IntermediateField.isAlgebraic_adjoin_iff.mpr (hS i))
    exact ⟨fun z => mem_algebraicClosure_iff.mp (htop (IntermediateField.mem_top (x := z)))⟩
  refine ⟨points10, fun q hq => ?_, hadj, hind.isTranscendenceBasis_iff_isAlgebraic.mpr halg, fun q hq => ?_⟩
  · rw [← hThetaEq]
    exact (h0 q).mpr (hKernelEq q hq)
  · have h : Θ (rename Sum.inr q) = 0 := by
      rw [hThetaEq, aeval_rename, Sum.elim_comp_inr]
      exact hq
    have h2 := hspec _ ((h0 _).mp h)
    rwa [aeval_rename, Sum.elim_comp_inr] at h2

theorem exists_intermediate_specialisation {E Ω γ ι : Type} [Field E] [IsAlgClosed E] [CharZero E] [Field Ω] [Algebra E Ω]
    [Fintype γ] [Fintype ι] (W : γ ⊕ ι → Ω) (c : γ → E) (x : ι → E) (U : Finset γ) (T : Finset ι)
    (hWitness : AlgebraicIndependent E (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t)))
    (hSpecializes6 : SpecializesPolynomialRelations E W (Sum.elim c x))
    (hinl : ∀ j, ∃ P : Polynomial (MvPolynomial U E),
      P.eval₂ (aeval fun u : U => W (.inl u)).toRingHom (W (.inl j)) = 0 ∧
        aeval (fun u : U => c u) P.leadingCoeff ≠ 0)
    (hinr : ∀ i, ∃ P : Polynomial (MvPolynomial (U ⊕ T) E),
      P.eval₂ (aeval (Sum.elim (fun u : U => W (.inl u)) fun t : T => W (.inr t))).toRingHom (W (.inr i)) = 0 ∧
        aeval (Sum.elim (fun u : U => c u) fun t : T => x t) P.leadingCoeff ≠ 0) :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra E K₀) (points10 : ι → K₀),
      SpecializesPolynomialRelations E W (Sum.elim (fun j => algebraMap E K₀ (c j)) points10) ∧
        IntermediateField.adjoin E (Set.range points10) = ⊤ ∧ IsTranscendenceBasis E (fun t : T => points10 t) ∧
        SpecializesPolynomialRelations E points10 x := by
  obtain ⟨D, _, _, _, Θ, s, hs, hgen, hKernelEq, hspec, hUnitAux2⟩ :=
    exists_specialisation_domain W c x U T hWitness hSpecializes6 hinl hinr
  obtain ⟨points10, h⟩ := exists_fraction_field_specialisation W c x U T hinl hinr Θ s hs hgen hKernelEq hspec hUnitAux2
  exact ⟨FractionRing D, inferInstance, inferInstance, points10, h⟩

end ArithmeticResults.LogCotangent2.BoundedAlgebraicityStatement
