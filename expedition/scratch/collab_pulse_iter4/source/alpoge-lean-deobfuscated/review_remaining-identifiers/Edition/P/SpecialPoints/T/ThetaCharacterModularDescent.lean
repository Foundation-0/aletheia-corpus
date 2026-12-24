/- Reading edition
Bounds cusp monomials against powers of det Im τ, normalizes the theta character norm, and
tracks its transformation under compatible pairs to show that forms descend to
Siegel-space functions.
-/

import P.SpecialPoints.C.CoreStatementInterfaces
import P.PureShimura.P.PolynomialGrowthAutomorphicForms
import P.SpecialSubvarieties.T.ThetaModularProductBounds
import P.SpecialSubvarieties.S.SymplecticActionOnSiegelSpace
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.R.RationalSymplecticActionOnSiegelSpace
import P.Siegel.T.ThetaLevelGroupStructure
import P.Siegel.R.ReducedMetricComplexStructureBounds
import P.Siegel.S.SiegelTranslationsAndCompactReduction

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B
open Matrix Complex PureShimura2 MvPolynomial
open Siegel2 (CoordinateFamily LayeredIndex siegelProof thetaConstantAtLevel diagonal_equalizer_stable GradingRep ratIndicator den complex_structure_properties gram_bounds theta_level_group_properties)
open Siegel4.ThetaModularProducts (action_mem_and_transforms siegel_domain_bounds exp_decay_mul_poly_bounded isHomogeneous_prod_vars)
open SubdataAndModularForms (thetaChar choices)
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix blockMinGram)
variable {g M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))}

theorem intermediate_bounds_of_final_bound (l : GradingRep g M 𝒯) : ∃ C₁ C₂ C₃ δ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 < δ ∧ ∀ τ ∈ siegelProof g,
    1 ≤ C₁ * (‖thetaConstantAtLevel M τ‖ ^ 4 * (τ.map im).det) ∧ ∃ t : ℝ, 0 ≤ t ∧ ‖thetaConstantAtLevel M τ‖ ^ 4 * (τ.map im).det ≤ C₃ * (1 + t) ^ g ∧
      ∀ T ∈ 𝒯, ‖ratIndicator M T τ‖ ≤ C₂ * Real.exp (-(δ * t)) * ‖thetaConstantAtLevel M τ‖ ^ 4 ^ g := by
  obtain ⟨M0, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id l
  obtain ⟨B, hBPos, hB⟩ := siegel_domain_bounds (g := g) Siegel2.reduced_metric_and_complex_structure_bounds hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  refine ⟨B / δ ^ 4, |D| / δ ^ 4 ^ g, |D| ^ 4 * B, δ, by positivity, by positivity, by positivity, δ0, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t
  replace r := (Siegel2.siegel_translation_and_compactness g).2.1 _ _ _ hc cc r
  obtain ⟨t0, -, b1, b2⟩ := hB _ r
  obtain ⟨⟨i, d1⟩, d2, d3⟩ := hD _ r
  have e : ‖thetaConstantAtLevel M τ‖ ^ 4 * (τ.map im).det = ‖thetaConstantAtLevel M (Siegel2.act2 γ.1 τ)‖ ^ 4 * ((Siegel2.act2 γ.1 τ).map im).det := by
    rw [← (action_mem_and_transforms (Siegel4.GroupAction2.bounded_theta_action_matrices complex_structure_properties) γ t).2.2, pow_mul ‖thetaConstantAtLevel M (Siegel2.act2 γ.1 τ)‖ 2 2, (theta_level_group_properties g M 𝒯 l).2.2.2.2.2.2.1 γ τ t]
    ring
  refine ⟨?_, _, t0, ?_, fun T hT => ?_⟩
  · rw [e, div_mul_eq_mul_div, one_le_div (by positivity), mul_left_comm]
    exact (pow_le_pow_left₀ δ0.le (d1.trans (norm_le_pi_norm _ i)) 4).trans (le_mul_of_one_le_right (by positivity) b1)
  · rw [e, mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (abs_nonneg D)).2 fun i =>
      (d2 i).trans (le_abs_self D)) 4) b2 r.1.2.det_pos.le (by positivity)
  · obtain ⟨π, ζ, z, tt, hMono⟩ := bs.mono γ
    obtain ⟨s, -, hs⟩ := hMono τ t
    have hNormScale : ∀ i, ‖thetaConstantAtLevel M (Siegel2.act2 γ.1 τ) (π i)‖ = ‖s‖ * ‖thetaConstantAtLevel M τ i‖ := fun i => by
      rw [hs, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z i) (by positivity), mul_one]
    have hProdBound := d3 _ (tt T hT)
    simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, hNormScale, Finset.prod_mul_distrib, Finset.prod_const,
      bs.card T hT] at hProdBound
    have hDeltaLe : δ ≤ ‖s‖ * ‖thetaConstantAtLevel M τ‖ := by
      obtain ⟨i, rfl⟩ := π.surjective i
      exact (d1.trans_eq (hNormScale i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg s))
    rw [ratIndicator, norm_prod, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ δ0.le hDeltaLe _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc, mul_comm _ (‖s‖ ^ _)]
    exact mul_le_mul_of_nonneg_right (hProdBound.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le)) (by positivity)
theorem cusp_product_bounded (l : GradingRep g M 𝒯) {T} (hT : T ∈ 𝒯) {k : ℕ} {P : MvPolynomial (LayeredIndex g M) ℂ} (h : P.IsHomogeneous k) :
    ∃ K : ℝ, ∀ τ ∈ siegelProof g, ‖eval (thetaConstantAtLevel M τ) ((∏ i ∈ T, X i) * P)‖ ^ 4 * (τ.map im).det ^ (4 ^ g + k) ≤ K := by
  obtain ⟨_, C₂, C₃, δ, -, p2, hBound, δ0, s⟩ := intermediate_bounds_of_final_bound l
  obtain ⟨C, hC⟩ := ((theta_level_group_properties g M 𝒯 l).2.2.2.2.2.2.2 k P h).bdd
  obtain ⟨K, hK⟩ := exp_decay_mul_poly_bounded δ0 (g * (4 ^ g + k))
  refine ⟨(C₂ * C) ^ 4 * C₃ ^ (4 ^ g + k) * K, fun τ u => ?_⟩
  obtain ⟨-, t, t0, a1, a2⟩ := s τ u
  have d := u.2.det_pos
  have e0 := Real.exp_pos (-(δ * t))
  have e1 : Real.exp (-(δ * t)) ^ 4 ≤ Real.exp (-(δ * t)) :=
    pow_le_of_le_one e0.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) four_ne_zero
  rw [map_mul, show eval (thetaConstantAtLevel M τ) (∏ i ∈ T, X i) = ratIndicator M T τ by simp [ratIndicator], norm_mul]
  calc _ ≤ (C₂ * Real.exp (-(δ * t)) * ‖thetaConstantAtLevel M τ‖ ^ 4 ^ g * (C * ‖thetaConstantAtLevel M τ‖ ^ k)) ^ 4 * (τ.map im).det ^ (4 ^ g + k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (mul_le_mul (a2 T hT) (hC τ u) (norm_nonneg _) (by positivity)) 4) (by positivity)
    _ = (C₂ * C) ^ 4 * (Real.exp (-(δ * t)) ^ 4 * (‖thetaConstantAtLevel M τ‖ ^ 4 * (τ.map im).det) ^ (4 ^ g + k)) := by
        generalize 4 ^ g = q
        ring
    _ ≤ (C₂ * C) ^ 4 * (Real.exp (-(δ * t)) * (C₃ * (1 + t) ^ g) ^ (4 ^ g + k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul e1 (pow_le_pow_left₀ (by positivity) a1 _) (by positivity) e0.le) (by positivity)
    _ ≤ _ := by
        rw [mul_pow C₃, ← pow_mul, mul_left_comm (Real.exp _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hK t t0) (by positivity)

variable {D : Datum2} {τ : Vec2 D.n ℝ → CoordinateFamily g} {p b : ℕ} {𝒥 : Vec2 D.n ℝ → ℂ} (exceptionRateNNReal : thetaChar D 1 τ p 1 𝒥) (m : ∀ y ∈ D.X, τ y ∈ siegelProof g)
theorem mem_trivialOn_one {y : Vec2 D.n ℝ} (u : y ∈ D.X) : y ∈ W.IsTrivialOn D (W.realSquareMatrix 1) :=
  ⟨u, (congrArg (· *ᵥ y) (Matrix.map_one _ Rat.cast_zero Rat.cast_one)).trans (one_mulVec y)⟩
include exceptionRateNNReal m
theorem theta_char_norm_identity : ∃ C > 0, ∀ y ∈ D.X, 𝒥 y ≠ 0 ∧ ‖𝒥 y‖ ^ 2 * blockMinGram D y ^ p = C * ((τ y).map im).det :=
  exceptionRateNNReal.norm2.imp fun C h => ⟨h.1, fun y u =>
    have e := (h.2 y (mem_trivialOn_one u)).trans (congrArg _ (pow_one _))
    ⟨fun z => (mul_pos h.1 (m y u).2.det_pos).ne (by rw [← e, z]; simp), e⟩⟩
theorem holomorphic_comp_period {u : CoordinateFamily g → ℂ} (h : Siegel2.IsHolomorphicOnSiegel u) : D.IsHolomorphicAtIdentity fun y => u (τ y) := by
  choose f a e using exceptionRateNNReal.holomorphic.2
  choose φ c d using a
  have k : ∀ y ∈ D.X, (of fun i j => φ i j (D.co D.y₀ y)) = τ y := fun y v => Matrix.ext fun i j =>
    ((e i j y (mem_trivialOn_one v)).trans (d i j y v)).symm
  exact ⟨_, h.comp (differentiableOn_pi.2 fun i => differentiableOn_pi.2 (c i)) (Set.forall_mem_image.2 fun y v =>
    (congrArg (· ∈ siegelProof g) (k y v)).mpr (m y v)), fun y v => congrArg u (k y v).symm⟩
theorem theta_char_transform (l : GradingRep g M 𝒯) (h3 : 3 ∣ M) (hEvenB : Even b) (hChoices2 : choices g M b) {γ δ} (v : δ ∈ diagonal_equalizer_stable g M) (t : IsEquivariantLift τ γ δ) {y} (u : y ∈ D.X) {s : ℂ}
    (e : thetaConstantAtLevel M (Siegel2.act2 δ.1 (τ y)) = s • thetaConstantAtLevel M (τ y)) : s ^ (2 * b) * 𝒥 (act2 γ y) ^ b = D.idx5 (domainActionMatrix D γ) y ^ (p * b) * 𝒥 y ^ b := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  have d : ((3 : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (h3.mul_left 2)
  have c : SubdataAndModularForms.queryKey γ * 1 = 1 * SubdataAndModularForms.queryKey γ := (mul_one _).trans (one_mul _).symm
  rw [hChoices2 δ s _ (m y u) v e, pow_mul, ← mul_pow (_ ^ p)]
  rcases bs.hLiftCongr δ v with h | h
  · rw [← exceptionRateNNReal.eqv γ t.1 δ (fun i j => d.trans (h i j)) c (fun y u => t.2 y u.1) y (mem_trivialOn_one u), pow_one, mul_pow, mul_comm]
  · have n : ∀ σ, den (-δ.1) σ = -den δ.1 σ := fun σ => by
      rw [den, den, Matrix.map_neg _ Int.cast_neg, neg_add, ← neg_mul]; rfl
    rw [← exceptionRateNNReal.eqv γ t.1 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => d.trans ((h i j).neg_right.trans (dvd_of_eq (by
      simp only [Matrix.sub_apply, Matrix.neg_apply]; ring)))) c (fun y u => (t.2 y u.1).trans (by
        rw [Siegel2.act2, Siegel2.act2, n, inv_eq_right_inv ((neg_mul_neg _ _).trans (mul_nonsing_inv _
          ((((gram_bounds g).2.1 δ).2 _ (m y u.1)).1.isUnit))), mul_neg, ← neg_mul, Matrix.map_neg _ Int.cast_neg, neg_add, ← neg_mul]
        exact congrArg₂ (fun A B => (A * _ + B) * _) (neg_neg _).symm (neg_neg _).symm)) y (mem_trivialOn_one u), pow_one, n, det_neg, mul_pow, mul_pow,
      pow_right_comm, hEvenB.neg_one_pow, one_pow, one_mul, mul_comm]
omit exceptionRateNNReal m

theorem eventually_lam_le (lv : F.CanonicalHeights2) {Λ} (h : logBalancedWordCount τ M Λ) : Λ ≤ D.level2 1 := fun γ u =>
  ((h.1 γ).1 u).elim fun _ v => HasLocalProductExpansion.mem_level_one_of_isAut lv (HasLocalProductExpansion.isAut_unipotent_real lv v.2.1)

theorem period_data_of_canonical_heights (lv : F.CanonicalHeights2) : CutOutFromCharacterization := by
  rintro heights_statement_holds D g _ c τ M 𝒯 Λ p b 𝒥 ignoreExtra l h3 la - exists_injective_family_of_distinct_fibers hEvenB hChoices2 exceptionRateNNReal ω _ ⟨𝒢, hG, rfl⟩
  have m := fun y u => (ignoreExtra y u).1.1
  obtain ⟨C, C0, hC⟩ := theta_char_norm_identity exceptionRateNNReal m
  obtain ⟨st, -, -, -, -, -, -, hStSpec⟩ := theta_level_group_properties g M 𝒯 l
  have key : ∀ P ∈ 𝒢, ∀ T ∈ 𝒯, ∃ f, (∃ k ≤ p * b * (ω + 4 ^ g), IsForm2 D.L D.y₀ Λ k f) ∧
      {x ∈ D.X | eval (thetaConstantAtLevel M (τ x)) ((∏ i ∈ T, X i) * P) = 0} = frameZeroSet D f := fun P hP T hT => by
    obtain ⟨k, hKMem, hKSpec⟩ := (hG P hP).1
    obtain ⟨K, hK⟩ := cusp_product_bounded l hT hKSpec
    have a := hStSpec _ _ ((isHomogeneous_prod_vars l hT).mul hKSpec)
    refine ((heights_statement_holds D Λ (eventually_lam_le lv la) (p * b * (4 ^ g + k)) _).2 ?_).imp fun f h => ⟨⟨_, Nat.mul_le_mul_left _ (by omega), h.1⟩, h.2⟩
    generalize (∏ i ∈ T, X i) * P = Q, 4 ^ g + k = n at a hK ⊢
    refine ⟨fun x => eval (thetaConstantAtLevel M (τ x)) Q ^ (2 * b) * 𝒥 x ^ (b * n), (HasLocalProductExpansion.holomorphic D).mul_mem ((HasLocalProductExpansion.holomorphic D).pow_mem (holomorphic_comp_period exceptionRateNNReal m a.holomorphic) _)
      ((HasLocalProductExpansion.holomorphic D).pow_mem exceptionRateNNReal.holomorphic.1 _), fun γ v y u => ?_, ⟨(C ^ n * K) ^ b, fun y u => ?_⟩, Set.ext fun y => and_congr_right fun u => by
        simp only [mul_eq_zero, pow_ne_zero _ (hC y u).1, or_false, pow_eq_zero_iff (mul_ne_zero two_ne_zero exists_injective_family_of_distinct_fibers.ne')]⟩
    · obtain ⟨δ, w, t⟩ := (la.1 γ).1 v
      obtain ⟨s, -, e⟩ := (st δ).1 w _ (m y u)
      have e1 := a.inv _ (m y u) _ (m _ (HasLocalProductExpansion.arithmeticAction_mem_of_terms lv t.1 u)) s ((congrArg (thetaConstantAtLevel M) (t.2 y u)).trans e)
      have e2 := congrArg (· ^ n) (theta_char_transform exceptionRateNNReal m l h3 hEvenB hChoices2 w t u e)
      beta_reduce at e1 e2 ⊢
      rw [e1]
      linear_combination eval (thetaConstantAtLevel M (τ y)) Q ^ (2 * b) * e2
    · have d := (m y u).2.det_pos
      refine le_of_eq_of_le (b := (C ^ n * (‖eval (thetaConstantAtLevel M (τ y)) Q‖ ^ 4 * ((τ y).map im).det ^ n)) ^ b) ?_
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hK _ (m y u)) (by positivity)) _)
      rw [mul_left_comm, ← mul_pow C, ← (hC y u).2, norm_mul, norm_pow, norm_pow]
      ring
  choose! f f1 f2 using key
  refine ⟨Set.image2 f 𝒢 𝒯, Set.forall_mem_image2.2 f1, Set.ext fun y => and_congr_right fun u => Iff.trans ?_ Set.forall_mem_image2.symm⟩
  refine (and_iff_right (m y u)).trans (forall₂_congr fun P hP => ⟨fun e T hT => ((f2 P hP T hT).le ⟨u, by
    rw [map_mul, e, mul_zero]⟩).2, fun e => ?_⟩)
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  obtain ⟨T, hT, n⟩ := bs.ratIndicator _ (m y u)
  exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((f2 P hP T hT).ge ⟨u, e T hT⟩).2)).resolve_left (by simpa only [map_prod, eval_X] using n)

theorem forms_descend_holds (lv : F.CanonicalHeights2) (fr : HasLocalProductExpansion.LocalStructureStatement) (periodPoints2 : HermitianTransfer.DomainPointsHaveHermitianLifts) (analyticFrameCoordinates : HermitianTransfer.AnalyticFrameCoordinates) : DescentFromCharacterization := by
  intro heights_statement_holds D g _ c τ M 𝒯 Λ p b 𝒥 ignoreExtra l h3 la p0 exists_injective_family_of_distinct_fibers hEvenB hChoices2 exceptionRateNNReal k f₀ hf
  have m := fun y u => (ignoreExtra y u).1.1
  obtain ⟨C, C0, hC⟩ := theta_char_norm_identity exceptionRateNNReal m
  obtain ⟨f, f1, f2, ⟨C₀, hC0Bound⟩, hFSpec⟩ := (heights_statement_holds D Λ (eventually_lam_le lv la) k _).1 ⟨f₀, hf, rfl⟩
  obtain ⟨φ, a1, a2⟩ : D.IsHolomorphicAtIdentity fun x => f x ^ (p * b) / 𝒥 x ^ (b * k) := (HasLocalProductExpansion.holomorphic D).mul_mem ((HasLocalProductExpansion.holomorphic D).pow_mem f1 _)
    (HasLocalProductExpansion.isHolomorphicAtIdentity_inv ((HasLocalProductExpansion.holomorphic D).pow_mem exceptionRateNNReal.holomorphic.1 _) fun y u => pow_ne_zero _ (hC y u).1)
  obtain ⟨B₀, T, d, _, -, hBSpec, -, h⟩ := fr D
  obtain ⟨B, _, _, b1, -, -, b2⟩ := analyticFrameCoordinates _ _ _ _ _ c D.mem
  have e := fun y u => (h y u).2.2.2.2.2 _ (b2 _ _ (ignoreExtra y u)).1
  have e1 : ∀ y ∈ D.X, φ (T (B (τ y))) = f y ^ (p * b) / 𝒥 y ^ (b * k) := fun y u => (congrArg φ (e y u).1).trans (a2 y u).symm
  have on : ∀ σ ∈ Siegel2.domain2 c.logHeight2, ∃ y ∈ D.X, τ y = σ := fun σ u => (periodPoints2 _ _ _ _ _ c D.mem σ u).imp fun y v =>
    ⟨v.1, (complex_structure_properties g).2.1 (m y v.1) u.1 ((ignoreExtra y v.1).2.trans v.2.2.symm)⟩
  refine ⟨fun σ => φ (T (B σ)), ⟨a1.comp (f := fun σ => T (B (of σ))) (fun σ u => ?_) fun σ u => ?_, fun σ u σ' u' s hs => ?_, ?_⟩,
    fun y u => ?_⟩
  · obtain ⟨y, v, w⟩ := on _ u
    exact ((hBSpec _).2 (w ▸ (e y v).2.elim fun _ z => z.2.2.trans_ne z.1)).differentiableAt.comp_differentiableWithinAt σ
      (differentiableOn_pi.2 (fun i => differentiableOn_pi.2 (b1 i)) σ u)
  · obtain ⟨y, v, w⟩ := on _ u
    exact ⟨y, v, (e y v).1.symm.trans (congrArg (fun σ => T (B σ)) w)⟩
  · obtain ⟨y, v, rfl⟩ := on _ u
    obtain ⟨y', v', rfl⟩ := on _ u'
    obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := id l
    obtain ⟨δ, w, x⟩ := bs.sep _ u.1 _ u'.1 ⟨s, fun z => (theta_level_group_properties g M 𝒯 l).2.2.2.1 _ u'.1 (by rw [hs, z, zero_smul]), hs⟩
    obtain ⟨γ, t⟩ := la.2 δ w y v y' v' x
    have v1 := HasLocalProductExpansion.arithmeticAction_mem_of_terms lv t.1 v
    have e2 := congrArg (· ^ k) (theta_char_transform exceptionRateNNReal m l h3 hEvenB hChoices2 w t v (x ▸ hs))
    beta_reduce at e2 ⊢
    rw [x, ← t.2 y v, e1 _ v1, e1 y v, f2 γ ((la.1 γ).2 ⟨δ, w, t⟩) y v, ← mul_div_assoc,
      div_eq_div_iff (pow_ne_zero _ (hC _ v1).1) (pow_ne_zero _ (hC y v).1)]
    linear_combination (-f y ^ (p * b)) * e2
  · obtain ⟨C₁, _, _, _, p1, -, -, -, s⟩ := intermediate_bounds_of_final_bound l
    refine ⟨√(|C₀| ^ (p * b) * (C₁ / C) ^ (b * k)), fun σ u => ?_⟩
    obtain ⟨y, v, rfl⟩ := on _ u
    have hGramNonneg : 0 ≤ blockMinGram D y := norm_nonneg _
    have n0 := norm_pos_iff.2 (hC y v).1
    beta_reduce
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, Real.sq_sqrt (by positivity), e1 y v, mul_assoc (_ ^ _)]
    refine (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (s _ u.1).1 (n := b * k))).trans (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ((hC0Bound y v).trans (le_abs_self _)) _) (by positivity)))
    rw [show ((τ y).map im).det = ‖𝒥 y‖ ^ 2 * blockMinGram D y ^ p / C from eq_div_of_mul_eq C0.ne' ((mul_comm _ _).trans (hC y v).2.symm),
      norm_div, norm_pow, norm_pow, div_pow, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  · beta_reduce
    rw [e1 y u, hFSpec, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (hC y u).1), pow_eq_zero_iff (mul_pos p0 exists_injective_family_of_distinct_fibers).ne']
    exact (and_iff_right u).symm
end PureShimuraBounds2.B
