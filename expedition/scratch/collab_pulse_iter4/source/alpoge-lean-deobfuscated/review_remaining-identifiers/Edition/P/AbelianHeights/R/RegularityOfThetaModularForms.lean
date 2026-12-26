/- Reading edition
Proves regularity of forms coming from theta models by combining common-denominator
arguments over rings of integers, base change of top forms, archimedean norm finiteness,
and chart coverings by derivative wedges.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Dual

open NumberField Neron2
open scoped NNReal ENNReal

namespace ExistsFormAtDivisibleLevels

private lemma mem_valuationSubring_of_isIntegral3 {E : Type} [Field E] (O : ValuationSubring E) {y : E}
    (hy : IsIntegral ℤ y) : y ∈ O := by
  obtain ⟨p, hp, hpy⟩ := hy
  have hint : IsIntegral O y := by
    refine ⟨p.map (Int.castRingHom O), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hpy
    exact RingHom.ext_int _ _
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hz]
  exact z.2

private lemma exists_common_denominator21 {L K ι : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Fintype ι]
    (S : ι → Subring K) (hO : ∀ i (d : 𝓞 L), algebraMap L K (algebraMap (𝓞 L) L d) ∈ S i) (x : ι → K)
    (hx : ∀ i, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x i ∈ S i) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ∀ i, algebraMap L K (algebraMap (𝓞 L) L d) * x i ∈ S i := by
  classical
  choose e he hm using hx
  refine ⟨∏ i, e i, Finset.prod_ne_zero_iff.2 fun i _ => he i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ i)]
  have h : algebraMap L K (algebraMap (𝓞 L) L (e i * ∏ j ∈ Finset.univ.erase i, e j)) * x i =
      algebraMap L K (algebraMap (𝓞 L) L (∏ j ∈ Finset.univ.erase i, e j)) *
        (algebraMap L K (algebraMap (𝓞 L) L (e i)) * x i) := by
    simp only [map_mul]; ring
  rw [h]
  exact mul_mem (hO i _) (hm i)

section Approximation3
variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

private lemma triple_form_neg3 (φ : F) (x : Fin g → F) : tripleForm L (-φ) x = -tripleForm L φ x := neg_smul _ _

private lemma triple_form_mul (c φ : F) (x : Fin g → F) : tripleForm L (c * φ) x = c • tripleForm L φ x := mul_smul _ _ _

end Approximation3

private lemma tripleForm_sum_map (hLe24 : TopFormBaseChange) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g n : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) (φ : F) (x : Fin g → F) (c : Fin n → F)
    (f : Fin n → Fin g → F) (e : tripleForm L φ x = ∑ j, tripleForm L (c j) (f j)) :
    tripleForm L' (ψ φ) (ψ ∘ x) = ∑ j, tripleForm L' (ψ (c j)) (ψ ∘ f j) := by
  have := (hLe24 L F L' F' a ψ g (n + 1) (Fin.cons φ fun j => -c j : Fin (n + 1) → F)
    (Fin.cons x f : Fin (n + 1) → Fin g → F) h).1 (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, triple_form_neg3, Finset.sum_neg_distrib, e, add_neg_cancel])
  rw [Fin.sum_univ_succ] at this
  simp only [Fin.cons_zero, Fin.cons_succ, map_neg, triple_form_neg3, Finset.sum_neg_distrib] at this
  exact add_neg_eq_zero.1 this

private lemma tripleForm_eq_map (hLe24 : TopFormBaseChange) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) {φ φ' : F} {x x' : Fin g → F}
    (e : tripleForm L φ x = tripleForm L φ' x') : tripleForm L' (ψ φ) (ψ ∘ x) = tripleForm L' (ψ φ') (ψ ∘ x') := by
  have := tripleForm_sum_map hLe24 a ψ h φ x ![φ'] ![x'] (by simpa using e)
  simpa using this

private lemma tripleForm_map_of_algebraic (hLe24 : TopFormBaseChange) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a)
    (halg : letI := a.toAlgebra; Algebra.IsAlgebraic L L') (hT : ∃ T : Fin g → F, IsFiniteTranscendenceBasis2 L T) {φ φ' : F}
    {x x' : Fin g → F} (e : tripleForm L' (ψ φ) (ψ ∘ x) = tripleForm L' (ψ φ') (ψ ∘ x')) : tripleForm L φ x = tripleForm L φ' x' := by
  have := (hLe24 L F L' F' a ψ g 2 ![φ, -φ'] ![x, x'] h).2 halg hT (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, triple_form_neg3, e,
      add_neg_cancel])
  rw [Fin.sum_univ_two] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, triple_form_neg3] at this
  exact add_neg_eq_zero.1 this

private lemma isAlgebraic_closure_of_numberField {L : Type} [Field L] [NumberField L] (a : L →+* AlgebraicNumbers3) :
    letI := a.toAlgebra; Algebra.IsAlgebraic L AlgebraicNumbers3 := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L AlgebraicNumbers3 := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

private lemma triple_form_ne_zero4 (hQuadNondeg : TopFormCoordinates) {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {g : ℕ} {φ : F}
    {x : Fin g → F} (hx : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 x) (hφ : φ ≠ 0) : tripleForm AlgebraicNumbers3 φ x ≠ 0 := by
  have h1 : tripleForm AlgebraicNumbers3 1 x ≠ 0 := ((hQuadNondeg AlgebraicNumbers3 F g x).2.1).1 hx.1
  have e : tripleForm AlgebraicNumbers3 φ x = φ • tripleForm AlgebraicNumbers3 1 x := by
    rw [← triple_form_mul, mul_one]
  rw [e]
  exact smul_ne_zero hφ h1

private lemma compositum_algebraMap_comm {L K E : Type} [Field L] [Field K] [Algebra L K] [Field E] [Algebra AlgebraicNumbers3 E]
    {a : L →+* AlgebraicNumbers3} {ψ : K →+* E} (h : IsScalarExtensionCompositum a ψ) (k : L) :
    ψ (algebraMap L K k) = algebraMap AlgebraicNumbers3 E (a k) :=
  RingHom.congr_fun h.1 k

private lemma regular_of_archNorm_finite (hGaloisAction2 : AlgebraicValuationBasics) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    (a : L →+* AlgebraicNumbers3) (m : ImportedTopFormModel L K g)
    (h : ∀ σ : AlgebraicNumbers3 →+* ℂ, 0 < m.archSqNorm2 (σ.comp a) ∧ m.archSqNorm2 (σ.comp a) < ⊤) : m.Regular2 := by
  intro s
  obtain ⟨σ, rfl⟩ := (hGaloisAction2 L a).2.2.1 s
  exact h σ

private lemma exists_descended_top_form_model (hALeL3 : ModelNormCompat) (hAB : CompositumDescent) {L K E : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] [Field E] [Algebra AlgebraicNumbers3 E] {a : L →+* AlgebraicNumbers3} {ψ : K →+* E} (hψ : IsScalarExtensionCompositum a ψ) {g : ℕ}
    {φ : E} {x : Fin g → E} (hx : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 x) (hφ : φ ≠ 0) (hr : φ ∈ Set.range ψ)
    (hrx : ∀ j, x j ∈ Set.range ψ) :
    ∃ (φ' : K) (x' : Fin g → K) (m : ImportedTopFormModel L K g), ψ φ' = φ ∧ ψ ∘ x' = x ∧ IsFiniteTranscendenceBasis2 L x' ∧
      m.tripleForm = tripleForm L φ' x' ∧ ∀ σ : AlgebraicNumbers3 →+* ℂ, m.archSqNorm2 (σ.comp a) = archimedeanFormNorm σ φ x := by
  obtain ⟨φ', rfl⟩ := hr
  choose x' hx' using hrx
  obtain rfl : ψ ∘ x' = x := funext hx'
  have hB := hAB L K E a ψ hψ g φ' x'
  have hxL : IsFiniteTranscendenceBasis2 L x' := hB.1.2 hx
  have hφ' : φ' ≠ 0 := fun h => hφ (by rw [h, map_zero])
  obtain ⟨m, hc, hmSpec⟩ := ((hALeL3 L K g).2 φ' x' hxL hφ').1
  have hCoordEq : (fun j => (m.coord j : K)) = x' := funext hmSpec
  refine ⟨φ', x', m, rfl, rfl, hxL, ?_, fun σ => ?_⟩
  · simp only [ImportedTopFormModel.tripleForm, tripleForm, hc, hmSpec]
  · rw [hB.2 hxL hφ' σ, ← ((hALeL3 L K g).1 m).2 (σ.comp a), hc, hCoordEq]

private lemma regularDifferential_of_regular_model (hALeL3 : ModelNormCompat) (hAB : CompositumDescent) {L K E : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] [Field E] [Algebra AlgebraicNumbers3 E] {a : L →+* AlgebraicNumbers3} {ψ : K →+* E} (hψ : IsScalarExtensionCompositum a ψ) {g : ℕ}
    (m : ImportedTopFormModel L K g) (hm : m.Regular2) : HasPositiveFiniteArchNorms (ψ (m.coeff : K)) (ψ ∘ fun j => (m.coord j : K)) := by
  have hb : IsFiniteTranscendenceBasis2 L (fun j => (m.coord j : K)) := ((hALeL3 L K g).1 m).1
  have hCoeffNeZero : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have hB := hAB L K E a ψ hψ g (m.coeff : K) (fun j => (m.coord j : K))
  refine ⟨hB.1.1 hb, (map_ne_zero ψ).2 hCoeffNeZero, fun σ => ?_⟩
  rw [hB.2 hb hCoeffNeZero σ, ((hALeL3 L K g).1 m).2]
  exact hm _

private lemma exists_denominator_integral {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] {x : K} (hx : IsAlgebraic L x) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem
      (algebraMap L K (algebraMap (𝓞 L) L d) * x) := by
  let _ : Algebra (𝓞 L) K := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).toAlgebra
  have : IsScalarTower (𝓞 L) L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨d, hd⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors (𝓞 L)) x
      hx.isIntegral
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at hint
  exact hint

private lemma exists_denominator_adjoin {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (S : Subring K)
    (hO : ∀ d : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L d) ∈ S) {s : Set K}
    (hs : ∀ x ∈ s, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S)
    {x : K} (hx : x ∈ Algebra.adjoin L s) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r =>
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) r
    have hq' : algebraMap (𝓞 L) L q ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    refine ⟨q, nonZeroDivisors.ne_zero hq, ?_⟩
    rw [← map_mul, mul_div_cancel₀ _ hq']
    exact hO p
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x + y) =
        algebraMap L K (algebraMap (𝓞 L) L d₂) * (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) +
          algebraMap L K (algebraMap (𝓞 L) L d₁) *
            (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem (hO d₂) m₁) (mul_mem (hO d₁) m₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x * y) =
        (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) *
          (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact mul_mem m₁ m₂

private lemma mem_of_integral_over_ringOfIntegers {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : ValuationSubring K) (hO : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) {x : K}
    (hx : ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem x) : x ∈ O := by
  let φ : 𝓞 L →+* O := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).codRestrict O.toSubring hO
  obtain ⟨p, hp, hpx⟩ := hx
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2


private lemma isEverywhereRegular_of_chart_wedge_expansion (hLe24 : TopFormBaseChange) (hChartCover : valuationChartCover) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hS : sourceSiegel τ) {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F} (hcone : isThetaRealization L i τ M F ρ) {E : Type} [Field E]
    [Algebra AlgebraicNumbers3 E] {a : L →+* AlgebraicNumbers3} {ψ : thetaFunctionField hM ρ →+* E} (hCompat57 : IsScalarExtensionCompositum a ψ)
    (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g)
    (hChartExpansion : ∀ b, ∃ (n : ℕ) (A : Fin n → thetaFunctionField hM ρ) (I : Fin n → Fin g → ThetaCharacteristic g M),
      (∀ j, A j ∈ chartRing hM ρ b) ∧
        m.formIn2 L (thetaFunctionField hM ρ) = ∑ j, A j • chartDifferentialWedge hM ρ b (I j)) :
    isEverywhereRegular (ψ (m.coeff : thetaFunctionField hM ρ)) (ψ ∘ fun j => (m.coord j : thetaFunctionField hM ρ)) := by
  classical
  choose n A I hA hScaledEq2 using hChartExpansion
  have hO : ∀ b (d : 𝓞 L), algebraMap L (thetaFunctionField hM ρ) (algebraMap (𝓞 L) L d) ∈
      integralChartRing hM ρ b :=
    fun b d => Subring.subset_closure (Or.inl (RingHom.isIntegralElem_map _))
  have hmul : ∀ p : Σ b, Fin (n b), ∃ d : 𝓞 L, d ≠ 0 ∧
      algebraMap L _ (algebraMap (𝓞 L) L d) * A p.1 p.2 ∈ integralChartRing hM ρ p.1 := by
    rintro ⟨b, j⟩
    refine exists_denominator_adjoin _ (hO b) ?_ (hA b j)
    rintro k (hk | ⟨c, rfl⟩)
    · obtain ⟨d, hd, hint⟩ := exists_denominator_integral hk
      exact ⟨d, hd, Subring.subset_closure (Or.inl hint)⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [map_one, map_one, one_mul]
      exact Subring.subset_closure (Or.inr ⟨c, rfl⟩)
  obtain ⟨D, hD, hDSpec⟩ := exists_common_denominator21 (fun p : Σ b, Fin (n b) => integralChartRing hM ρ p.1)
    (fun p => hO p.1) (fun p => A p.1 p.2) hmul
  have hD' : algebraMap (𝓞 L) L D ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hD)
  refine ⟨a (algebraMap (𝓞 L) L D), Finset.univ.image fun b =>
    (Finset.univ.image fun c => ψ (thetaRatio2 hM ρ c / thetaRatio2 hM ρ b)) ∪
      Finset.univ.image fun j => ψ (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j),
    (map_ne_zero a).2 hD', fun O => ?_, fun S hS => ?_⟩
  · have hV : ∀ d : 𝓞 L, algebraMap L _ (algebraMap (𝓞 L) L d) ∈ O.comap ψ := fun d =>
      ValuationSubring.mem_comap.2 (mem_valuationSubring_of_isIntegral3 O
        ((NumberField.RingOfIntegers.isIntegral_coe d).map (ψ.comp (algebraMap L _)).toIntAlgHom))
    obtain ⟨b, hb⟩ := hChartCover g M hM τ hS L i F ρ hcone (O.comap ψ)
    have hle : integralChartRing hM ρ b ≤ (O.comap ψ).toSubring :=
      Subring.closure_le.2 (Set.union_subset (fun k hk => mem_of_integral_over_ringOfIntegers _ hV hk)
        (by rintro _ ⟨c, rfl⟩; exact hb c))
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ b), fun y hy => ?_⟩
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
      exact ValuationSubring.mem_comap.1 (hb c)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact ValuationSubring.mem_comap.1 (hle (hDSpec ⟨b, j⟩))
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hS
    refine ⟨n b, fun j => ψ (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j),
      fun j k => ψ (thetaRatio2 hM ρ (I b j k) / thetaRatio2 hM ρ b), fun j =>
        ⟨Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))),
          fun k => Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩, ?_⟩
    have e₀ : tripleForm L (algebraMap L (thetaFunctionField hM ρ) (algebraMap (𝓞 L) L D) *
        (m.coeff : thetaFunctionField hM ρ)) (fun j => (m.coord j : thetaFunctionField hM ρ)) =
        ∑ j, tripleForm L (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j)
          fun k => thetaRatio2 hM ρ (I b j k) / thetaRatio2 hM ρ b := by
      have e : tripleForm L (m.coeff : thetaFunctionField hM ρ) (fun j => (m.coord j : thetaFunctionField hM ρ)) =
          m.formIn2 L (thetaFunctionField hM ρ) := by
        rfl
      rw [triple_form_mul, e, hScaledEq2 b, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [triple_form_mul]; rfl
    have e₁ := tripleForm_sum_map hLe24 a ψ hCompat57.1 _ _ _ _ e₀
    rw [map_mul, compositum_algebraMap_comm hCompat57] at e₁
    exact e₁

end ExistsFormAtDivisibleLevels

open ExistsFormAtDivisibleLevels in
public theorem theta_modular_forms_spec : thetaModularFormsStep := by
  intro hQuadNondeg hLe24 hALeL3 hAB hGaloisAction2 hSAux hSRel hSGen hSA hCS hRingBound
  unfold regularModelExists at hSRel
  unfold regularThetaFormsProportional at hSGen
  unfold archSqNormEqOfSameForm at hSA
  unfold regularFormChartExpansion at hCS
  choose M₁ hM₁ hSRel using hSRel
  choose M₂ hM₂ hSGen using hSGen
  choose M₃ hMThreePos hSA using hSA
  choose M₄ hMFourPos2 hCS using hCS
  refine ⟨fun g => M₁ g * M₂ g * M₃ g * M₄ g,
    fun g => Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hM₁ g) (hM₂ g)) (hMThreePos g)) (hMFourPos2 g), ?_⟩
  intro _ g M hM τ hE hτ E _ _ t ht hg hdvd
  have hS : sourceSiegel τ := hτ.1
  have d₁ : M₁ g ∣ M := dvd_trans ⟨M₂ g * M₃ g * M₄ g, by ring⟩ hdvd
  have d₂ : M₂ g ∣ M := dvd_trans ⟨M₁ g * M₃ g * M₄ g, by ring⟩ hdvd
  have d₃ : M₃ g ∣ M := dvd_trans ⟨M₁ g * M₂ g * M₄ g, by ring⟩ hdvd
  have hM4Dvd : M₄ g ∣ M := dvd_trans ⟨M₁ g * M₂ g * M₃ g, by ring⟩ hdvd
  obtain ⟨L₀, _, _, a₀, y₀, F₀, _, _, ρ₀, psi0, hy₀, hZeta0, hEq13, hRho9, hAux0, -, -⟩ :=
    hSAux g M hM τ hE hτ E t ht hg ∅
  obtain ⟨m₀, hm₀⟩ := hSRel g M hM d₁ τ hS L₀ _ y₀ hy₀ hZeta0 hEq13 F₀ ρ₀ hRho9
  obtain ⟨φ₀, x₀, hPhi0Spec, hReg0⟩ : ∃ (φ₀ : E) (x₀ : Fin g → E), HasPositiveFiniteArchNorms φ₀ x₀ ∧ isEverywhereRegular φ₀ x₀ :=
    ⟨_, _, regularDifferential_of_regular_model hALeL3 hAB hAux0 m₀ hm₀,
      isEverywhereRegular_of_chart_wedge_expansion hLe24 hRingBound hM hS hRho9 hAux0 m₀ (hCS g M hM hM4Dvd τ hS L₀ _ y₀ hy₀ F₀ ρ₀ hRho9 m₀ hm₀)⟩
  refine ⟨φ₀, x₀, hPhi0Spec, hReg0, fun φ x => ⟨fun hreg => ?_, fun c hx hφ he σ => ?_⟩⟩
  · classical
    obtain ⟨L₁, _, _, a₁, y₁, F₁, _, _, ρ₁, ψ₁, hy₁, hζ₁, hLAuxiliary, hRho1, hCOneClosed, hS₁, -⟩ :=
      hSAux g M hM τ hE hτ E t ht hg (insert φ (insert φ₀ (Finset.univ.image x ∪ Finset.univ.image x₀)))
    obtain ⟨φ', x', m, hφ', hx', -, hm, hDistSq6⟩ :=
      exists_descended_top_form_model hALeL3 hAB hCOneClosed hreg.1 hreg.2.1 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    obtain ⟨liftData, x₀', m', hValid9, hx0Preimage, -, hm', hDistSqBound⟩ :=
      exists_descended_top_form_model hALeL3 hAB hCOneClosed hPhi0Spec.1 hPhi0Spec.2.1 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    have r : m.Regular2 := regular_of_archNorm_finite hGaloisAction2 a₁ m fun σ => by rw [hDistSq6]; exact hreg.2.2 σ
    have r' : m'.Regular2 := regular_of_archNorm_finite hGaloisAction2 a₁ m' fun σ => by rw [hDistSqBound]; exact hPhi0Spec.2.2 σ
    obtain ⟨k, -, hk⟩ := hSGen g M hM d₂ τ hS L₁ _ y₁ hy₁ hζ₁ hLAuxiliary F₁ ρ₁ hRho1 m m' r r'
    refine ⟨a₁ k, ?_⟩
    rw [hm, hm', ← triple_form_mul] at hk
    have := tripleForm_eq_map hLe24 a₁ ψ₁ hCOneClosed.1 hk
    rwa [hφ', hx', map_mul, hx0Preimage, compositum_algebraMap_comm hCOneClosed, hValid9] at this
  · classical
    have hc : c ≠ 0 := by
      rintro rfl
      apply triple_form_ne_zero4 hQuadNondeg hx hφ
      rw [he, map_zero, zero_mul]
      exact zero_smul _ _
    have hSigmaEq : ∀ σ : AlgebraicNumbers3 →+* ℂ, archimedeanFormNorm σ (algebraMap AlgebraicNumbers3 E c * φ₀) x₀ =
        (‖σ c‖₊ : ℝ≥0∞) ^ 2 * archimedeanFormNorm σ φ₀ x₀ :=
      fun σ => ((hALeL3 AlgebraicNumbers3 E g).2 _ _ hPhi0Spec.1 hPhi0Spec.2.1).2 σ c hc
    have hc0 : algebraMap AlgebraicNumbers3 E c * φ₀ ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hc) hPhi0Spec.2.1
    obtain ⟨L₁, _, _, a₁, y₁, F₁, _, _, ρ₁, ψ₁, hy₁, hζ₁, hLAuxiliary, hRho1, hCOneClosed, hS₁, -⟩ :=
      hSAux g M hM τ hE hτ E t ht hg
        (insert φ (insert (algebraMap AlgebraicNumbers3 E c * φ₀) (Finset.univ.image x ∪ Finset.univ.image x₀)))
    obtain ⟨φ', x', m, hφ', hx', hmEval, hm, hDistSq6⟩ :=
      exists_descended_top_form_model hALeL3 hAB hCOneClosed hx hφ (hS₁ (by simp)) (fun j => hS₁ (by simp))
    obtain ⟨u, x₀', m', hu, hx0Preimage, -, hm', hDistSqBound⟩ :=
      exists_descended_top_form_model hALeL3 hAB hCOneClosed hPhi0Spec.1 hc0 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    have r' : m'.Regular2 := regular_of_archNorm_finite hGaloisAction2 a₁ m' fun σ' => by
      rw [hDistSqBound, hSigmaEq]
      have h1 : (‖σ' c‖₊ : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.2 (nnnorm_ne_zero_iff.2 ((map_ne_zero σ').2 hc))
      exact ⟨ENNReal.mul_pos (pow_ne_zero _ h1) (hPhi0Spec.2.2 σ').1.ne',
        ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (hPhi0Spec.2.2 σ').2⟩
    have hmRel : m.representsSameForm m' := by
      show m.tripleForm = m'.tripleForm
      rw [hm, hm']
      refine tripleForm_map_of_algebraic hLe24 a₁ ψ₁ hCOneClosed.1 (isAlgebraic_closure_of_numberField a₁) ⟨x', hmEval⟩ ?_
      rw [hφ', hx', hu, hx0Preimage]
      exact he
    have hSAApplied := hSA g M hM d₃ τ hS L₁ _ y₁ hy₁ hζ₁ hLAuxiliary F₁ ρ₁ hRho1 m m' r' hmRel (σ.comp a₁)
    rw [← hSigmaEq σ, ← hDistSq6, ← hDistSqBound, hSAApplied]

end ArithmeticCore.AbelianHeights2.Dual
