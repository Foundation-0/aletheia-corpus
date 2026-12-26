/- Reading edition
Bounds discriminants of extensions unramified outside given places, compares Galois images
with Spec maps, and proves the elementary numeric inequalities used in the final constant.
-/

import P.Periods.G.GeneralPipelineStatements
import P.Periods.N.NormalizedExponentialExistence
import P.Periods.G.GoodReductionOutsideFinitelyManyPlaces
import P.AdditionalResults.C.CountableCoverOfGaloisStabilizers

namespace PeriodLatticeRealization.UniformExplicitBoundsForm

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField Height Module ArithmeticThetaSystem ConcreteEstimates ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open scoped Polynomial AlgebraicGeometry

namespace FinalBoundAssembly2

open AlgebraicGeometry CategoryTheory

section
variable [Algebra AlgNumbers ℂ] {K L : Ground2}

theorem mem_fixingGroup_of_fixed (le : K ≤ L) {σ : ℂ ≃+* ℂ} (h : IsGaloisFixed σ L) : σ ∈ AbelianVarietyGalois.Invariant2 ((algebraMap AlgNumbers ℂ) '' (K : Set AlgNumbers)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact h ⟨x, le hx⟩

theorem comp_embedding_of_fixed (le : K ≤ L) {σ : ℂ ≃+* ℂ} (h : IsGaloisFixed σ L) : (σ : ℂ →+* ℂ).comp (base_proof K) = base_proof K :=
  RingHom.ext fun x => h ⟨x, le x.2⟩

theorem is_image_iff_spec_comp {A : ArithmeticCore.AbelianHeights2.AbelianVariety2 K} {σ : ℂ ≃+* ℂ} (hσ : (σ : ℂ →+* ℂ).comp (base_proof K) = base_proof K)
    {P P' : A.points2 (base_proof K)} : GaloisConjugatePoints σ P P' ↔
      (Additive.toMul P').left = Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ (Additive.toMul P).left := by
  constructor
  · rintro ⟨h, rfl⟩
    rfl
  · intro e
    exact ⟨hσ, Over.OverMorphism.ext e.symm⟩

end

theorem log_abs_discr_le_of_unramified_outside (K L : ComplexSubfield) [NumberField K] [NumberField L] (D : ℕ) (S : Finset (FinitePlace6 K)) (le : K ≤ L)
    (hD : finrank ℚ L ≤ D) (h : ∀ w ∉ S, ¬ placeDividesInt w D.factorial → ∀ g, isInertiaAt w g → ∀ z ∈ L, g.1 z = z) :
    Real.log |(discr L : ℝ)| ≤ D * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) +
      (D.factorial + FieldOfDefinitionBounds.ramificationConst D : ℕ)) := by
  have r := FieldOfDefinitionBounds.root_discr_le_explicit K L D S le hD h
  set Y := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  have Y₀ : 0 ≤ Y := add_nonneg (Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _) (by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _)
  have hK : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have F₀ : (0 : ℝ) ≤ ((D.factorial + FieldOfDefinitionBounds.ramificationConst D : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ hL] at r
  calc _ ≤ (Y / finrank ℚ K + _) * finrank ℚ L := r
    _ ≤ (Y + _) * finrank ℚ L := by gcongr; exact div_le_self Y₀ hK
    _ ≤ (Y + _) * D := by gcongr
    _ = _ := mul_comm _ _

theorem card_mul_relationDegree_le_bound (G D : ℕ) : Fintype.card (LayeredIndex (Fin G) 4) * relationDegree2 G 4 ≤ denominatorExponentBound G D := by
  simp only [denominatorExponentBound, LayeredIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have h₁ : 4 ^ G * 4 ^ G ≤ G + relationDegree2 G 4 + 16 ^ G + D := by
    rw [← mul_pow]
    norm_num
    omega
  have h₂ : relationDegree2 G 4 ≤ G + relationDegree2 G 4 + 16 ^ G + D :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  generalize G + relationDegree2 G 4 + 16 ^ G + D = t at h₁ h₂ ⊢
  calc 4 ^ G * 4 ^ G * relationDegree2 G 4 ≤ t * t := Nat.mul_le_mul h₁ h₂
    _ ≤ (t + 2) ^ 2 := by nlinarith
    _ ≤ (t + 2) ^ (2 * t + 14) := Nat.pow_le_pow_right (by omega) (by omega)

theorem level_bound_le_index_bound (G M d : ℕ) (G₀ : G ≠ 0) (d₀ : d ≠ 0) : 2 * M ^ 4 ≤ d * fixedClassDegreeFactorial G 1 M := by
  unfold fixedClassDegreeFactorial
  calc 2 * M ^ 4 = 2 * (M ^ 2 * 1 ^ 2) ^ 2 * 1 := by ring
    _ ≤ (2 * (M ^ 2 * 1 ^ 2) ^ 2 * 1) ^ (2 * G) := Nat.le_self_pow (by omega) _
    _ ≤ _ := Nat.self_le_factorial _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero d₀)

theorem bound {mult2 C' D F₁ F₂ : ℕ} {s logTerm6 heightTerm2 hgt ln : ℝ} (hMOne2 : 1 ≤ mult2) (s₀ : 0 ≤ s) (hParamNonneg5 : 0 ≤ logTerm6) (hLogDiscrNonneg : 0 ≤ heightTerm2)
    (hHeightLe46 : heightTerm2 ≤ D * (s + logTerm6 + (F₁ + F₂ : ℕ))) (hh : hgt ≤ C' * (1 + heightTerm2)) (hn : ln ≤ mult2 * (1 + hgt)) :
    max ln heightTerm2 ≤ (mult2 * ((C' + 1) * (1 + D * (1 + F₁ + F₂))) : ℕ) * (1 + s + logTerm6) := by
  push_cast at hHeightLe46 ⊢
  have hMOneReal : (1 : ℝ) ≤ mult2 := Nat.one_le_cast.2 hMOne2
  have C₀ : (0 : ℝ) ≤ C' := Nat.cast_nonneg _
  have D₀ : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have F₀ : (0 : ℝ) ≤ F₁ + F₂ := by positivity
  set R := (1 + (D : ℝ) * (1 + F₁ + F₂)) * (1 + s + logTerm6)
  have hQ : 1 + heightTerm2 ≤ R := by
    have : (D : ℝ) * (F₁ + F₂) * (s + logTerm6) ≥ 0 := by positivity
    nlinarith
  have R₁ : 1 ≤ R := le_add_of_nonneg_right hLogDiscrNonneg |>.trans hQ
  have e : (mult2 : ℝ) * ((C' + 1) * (1 + D * (1 + F₁ + F₂))) * (1 + s + logTerm6) = mult2 * (C' + 1) * R := by ring
  rw [e]
  refine max_le ?_ ?_
  · calc ln ≤ mult2 * (1 + hgt) := hn
      _ ≤ mult2 * (1 + C' * (1 + heightTerm2)) := by gcongr
      _ ≤ mult2 * ((C' + 1) * (1 + heightTerm2)) := by gcongr; nlinarith
      _ ≤ mult2 * (C' + 1) * R := by rw [mul_assoc]; gcongr
  · calc heightTerm2 ≤ R := by linarith
      _ = 1 * 1 * R :=      by ring
      _ ≤ mult2 * (C' + 1) * R := by gcongr; linarith

end FinalBoundAssembly2

open AlgebraicGeometry CategoryTheory FinalBoundAssembly2 in
theorem main_of_components6 : eightfoldRetractionExists → retractionTransfersProperties → packedMasksMatchStatement → TorsionFieldDescentStatement → coverTorsionProperties → independentCharsStatement → AuxiliaryChartBound →
    GenericPointStatement → MainTheorem := by
  intro principal retraction_transfers_properties packed_masks_match kernel inertia exists_positive_depth denom hDenomBound hNext M₀ C mono hMonoAux theta K _ A S good
    hFactorNeZero5
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (AlgNumbers →+* ℂ) := ⟨(IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ).toRingHom⟩
  let _ : Algebra AlgNumbers ℂ := e.toAlgebra
  let B : AbelianVariety3 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  obtain ⟨U, t, u, hu⟩ := exists_normalized_exponential B (e.comp (algebraMap K AlgNumbers))
  obtain ⟨m, ⟨hChooseSpec⟩⟩ := (theta_uniformization_exists.2 K B e).choose_spec 16 (by decide) dvd_rfl
  obtain ⟨k, ⟨Z⟩⟩ := exists_theta_uniformization2 K B e m hChooseSpec.toChartAtlas U t u hu
  obtain ⟨X, hX⟩ := law_exists K B e m hChooseSpec.toChartAtlas U t u hu k Z
  have inf := inertia K B e m hChooseSpec.toChartAtlas U t u hu k Z X hX
  have thetaSpanData := packed_mask_image_of_span theta_span_embedding
  have sU := packed_mask_compatible theta_span_embedding
  have lift := (quartic_law_of_components theta_span_embedding thetaSpanData sU) K B e m hChooseSpec.toChartAtlas U t u hu k Z X hX
  set G := 8 * dim B with hG
  set M := scaledLevel M₀ G with hM
  obtain ⟨W, ψ, χ, i₀, hsum⟩ := principal _ _ _ X
  have sl := retraction_transfers_properties _ _ _ X _ W ψ χ i₀ hsum
  have G₀ : G ≠ 0 := mul_ne_zero (by norm_num) hFactorNeZero5
  have M₀' : M ≠ 0 := mul_ne_zero (hMonoAux G) (by positivity)
  have hFourFactDvd : 4 * (relationDegree2 G 4).factorial ∣ M := dvd_mul_left _ _
  obtain ⟨L, _, z, hKL, hMonicRelation, hInDomain, hzi, hGalois⟩ := kernel K e G M W G₀ M₀' (dvd_mul_of_dvd_right (dvd_mul_right 4 _) _)
    (sl.1 e inf.1)
  obtain ⟨⟨f, hf⟩, hfSpec⟩ := exists_positive_depth G M L z hzi M₀' hFourFactDvd
  set D := finrank ℚ K * fixedClassDegreeFactorial G 1 M with hD
  obtain ⟨n, n₀, hn, hNZeroSpec, u₀, l, Φ, heq⟩ := denom G M L z hzi M₀' hFourFactDvd f D hf hMonicRelation
  have hθ := theta G M M₀' (dvd_mul_right _ _) L z
  rw [hInDomain] at hf hfSpec hNZeroSpec heq
  have hFixesL : ∀ w ∉ S, ¬ placeDividesInt w D.factorial → ∀ g : absoluteGaloisGroup K, isInertiaAt w g → ∀ x ∈ L, g.1 x = x := by
    intro w hw hNotDivFact g ⟨E, hE⟩ x hx
    obtain ⟨σ, hσ⟩ := ThetaArithmetic.T.exists_places_dvd_norm_prod_le e g.1
    have hSigmaMem : σ ∈ AbelianVarietyGalois.Invariant2 (e '' (K : Set AlgNumbers)) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hσ, g.2 y hy]
    have hGoodReduction2 : GoodReduction3 B w := fun g' ⟨E', hEPrimeSpec⟩ j P hj hP => by
      let γ : AlgNumbers ≃ₐ[ℚ] AlgNumbers := AlgEquiv.ofRingEquiv (f := g'.1) fun q => by
        rw [eq_ratCast (algebraMap ℚ AlgNumbers), map_ratCast]
      exact good w hw γ (fun y => g'.2 y y.2) ⟨E'.p, E'.prime, E'.e, E'.above, fun y hy => by
        have := hEPrimeSpec y hy
        rwa [pow_one] at this⟩ j P (by simpa [placeDividesInt] using hj) hP
    have hSelected := (sl.2 ⟨σ, hSigmaMem⟩).2 E.p E.prime.1 (inf.2 w E g ⟨σ, hSigmaMem⟩ hGoodReduction2 hE hσ)
    have hDLtP : D < E.p := by
      by_contra h
      exact hNotDivFact ((place_divides_iff_prime_dvd E _).2 (Nat.dvd_factorial E.prime.1.pos (not_lt.1 h)))
    have hp : ¬ E.p ∣ 2 * M ^ 4 := fun h => by
      have := Nat.le_of_dvd (by positivity) h
      have := level_bound_le_index_bound G M (finrank ℚ K) G₀ finrank_pos.ne'
      omega
    have mem := (hGalois ⟨σ, hSigmaMem⟩).2 fun y hy => hSelected _ y hp hy
    apply e.injective
    rw [← hσ]
    exact mem _ ⟨x, hx, rfl⟩
  have surj : Function.Surjective Z.cover := by
    intro P
    obtain ⟨v, rfl⟩ := hu.surj P
    obtain ⟨R, hR⟩ := Z.siegelProof.exists_differential_equiv_rat
    refine ⟨R.symm (Z.linear⁻¹ *ᵥ v), ?_⟩
    rw [Z.coverEq, ← hR, R.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ Z.det_ne_zero.isUnit, one_mulVec]
  choose x hx using surj
  have hLeftInv : ∀ a, χ.real ((ψ i₀).real a) = a := by
    obtain ⟨d, d₁, hd⟩ := hsum.scalar
    intro a
    rw [hd, d₁, one_smul]
  have iff : ∀ σ (h : IsGaloisFixed σ L) b b', W.ValuesConjugate ⟨σ, mem_fixingGroup_of_fixed hKL h⟩ b b' ↔ ValuesConjugate (levelFourTheta W.Ω) σ b b' :=
    fun σ h b b' => packed_masks_match G _ W ⟨σ, mem_fixingGroup_of_fixed hKL h⟩ b b' ((hGalois ⟨σ, mem_fixingGroup_of_fixed hKL h⟩).1 (mem_fixingGroup_of_fixed le_rfl h))
  refine ⟨e.toAlgebra, L, ‹_›, V (Fin G), LayeredIndex (Fin G) 4, inferInstance, inferInstance, G, relationDegree2 G 4, n,
    ⟨{ p := levelFourTheta W.Ω
       down := Z.cover.comp χ.real.toAddMonoidHom
       up := fun a => (ψ i₀).real (x a)
       f := f
       le := hKL
       ne := n₀
       prime_cast_ne_zero2 := fun b h => by
         obtain ⟨i, hi⟩ := (exists_normal_torsion_kernel _ _ _ W 4 (by norm_num) ⟨2, rfl⟩).2.1 b
         exact hi (congrFun h i)
       down_up := fun a => by
         change Z.cover (χ.real ((ψ i₀).real (x a))) = a
         rw [hLeftInv]
         exact hx a
       galoisStable := fun σ h b => (thetaSpanData _ _ _ W ⟨σ, mem_fixingGroup_of_fixed hKL h⟩ b).imp fun b' hb => (iff σ h b b').1 hb
       mapAdd := fun σ h b b' c c' hb hc => (iff σ h _ _).1 (packed_mask_subtractive theta_span_embedding thetaSpanData sU _ _ _ W _ _ _ _ _
         ((iff σ h _ _).2 hb) ((iff σ h _ _).2 hc))
       imageCompat := fun σ h b b' hb => (is_image_iff_spec_comp (comp_embedding_of_fixed hKL h)).2
         ((lift.2.2 ⟨σ, mem_fixingGroup_of_fixed hKL h⟩ _ _).1 ((sl.2 ⟨σ, mem_fixingGroup_of_fixed hKL h⟩).1 b b' ((iff σ h b b').2 hb)))
       mapBase := fun σ h a a' ha => (iff σ h _ _).1 (EffectiveEnlargedHeightTransfer.matchesPackedMasks_map (hsum.embedding i₀)
         ((lift.2.2 ⟨σ, mem_fixingGroup_of_fixed hKL h⟩ _ _).2 (by
           have h₁ := congrArg CoordinateFamily.schemeHom (hx a)
           have h₂ := congrArg CoordinateFamily.schemeHom (hx a')
           exact h₂.trans (((is_image_iff_spec_comp (comp_embedding_of_fixed hKL h)).1 ha).trans (congrArg (_ ≫ ·) h₁.symm)))))
       addition_certificate_holds := hNZeroSpec
       dependent := hfSpec
       equations := ⟨u₀, l, Φ, heq⟩
       generic2 := by
         obtain ⟨b, hb₁, hb₂, hbThird⟩ := hDenomBound K B e m hChooseSpec.toChartAtlas U t u hu k Z X G W χ f hX
           (fun a => ⟨_, hLeftInv a⟩) hf
         obtain ⟨χ', hχ'⟩ := (hNext K ℂ A (base_proof K)).2.2.1 (Z.cover (χ.real b)) hbThird
         exact ⟨b, χ', hb₁, hb₂, hχ'⟩ }⟩, ?_, ?_⟩
  · exact (card_mul_relationDegree_le_bound G D).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · have hLogDiscrNonneg : 0 ≤ Real.log |(discr L : ℝ)| := by
      rw [Real.log_abs]
      exact Real.log_intCast_nonneg _
    have hh : logHeight z.y ≤ C (G + M + D) * (1 + Real.log |(discr L : ℝ)|) :=
      hθ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mono (by omega))) (by linarith))
    exact bound (Nat.one_le_pow _ _ (by positivity)) (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
      (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) hLogDiscrNonneg (log_abs_discr_le_of_unramified_outside K L D S hKL hMonicRelation hFixesL) hh hn

end PeriodLatticeRealization.UniformExplicitBoundsForm
