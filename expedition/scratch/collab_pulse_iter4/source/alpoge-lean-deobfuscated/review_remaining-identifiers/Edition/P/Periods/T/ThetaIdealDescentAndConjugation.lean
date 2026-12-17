/- Reading edition
Decomposes theta relations into homogeneous components, transports them between compatible
embeddings, and proves that extending coefficients recovers the complex theta ideal.
-/

import P.Periods.G.GaloisConjugateThetaVanishing
import P.Periods.H.HomogeneousComponentsOfThetaRelations
import P.Periods.P.PolynomialDescentByCoefficientFunctionals

namespace PeriodLatticeRealization

open Transcendence.K Matrix ArithmeticCore.AbelianHeights2 MvPolynomial

variable {g M n : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K]

private theorem four_dvd_of_scaledGrowthParameter_dvd (hM : levelBound5 g ∣ M) : 4 ∣ M :=
  ((Dvd.intro (2 ^ (g + 2) * (g + 2).factorial) (by unfold reductionConstant; ring) : 4 ∣ reductionConstant g).mul_right _).trans hM

private theorem mem_eval_ker_iff_pointwise_zero (i : K →+* ℂ) (θ : (Fin g → ℂ) → ThetaCharacteristic g M → ℂ)
    (G : MvPolynomial (ThetaCharacteristic g M) K) :
    G ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) fun c z => θ z c) ↔
      ∀ z, eval₂ i (θ z) G = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => Eq.congr_left ?_
  exact eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) _ _ G

private theorem mem_thetaRelationIdeal_iff4 (i : K →+* ℂ) (G : MvPolynomial (ThetaCharacteristic g M) K) :
    G ∈ thetaRelationIdeal K i Ω M ↔ ∀ z, eval₂ i (thetaSeries M Ω z) G = 0 :=
  mem_eval_ker_iff_pointwise_zero i _ G

private theorem matches_theta_null_of_coordinates (M₀ : M ≠ 0) (h₄ : 4 ∣ M) (h : CellAssignment Ω) {i : K →+* ℂ}
    {y : ThetaCharacteristic g M → K} (hy : isScaledEmbedding i (thetaConstant M Ω) y) :
    LatticeDescription i y (thetaConstant M Ω) := by
  obtain ⟨κ, hκ⟩ := hy
  refine ⟨κ, ?_, hκ⟩
  rintro rfl
  refine CellAssignment.thetaTorsion_ne_zero h (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)) M₀ 0 (funext fun b => ?_)
  have value : thetaCharacteristicPhase b * thetaChar Ω (point2 b) = 0 :=
    (theta_constant_eq_phase_mul_char h.1 b).symm.trans ((congrFun hκ b).trans (zero_mul _))
  have e : thetaChar Ω (point2 b) = 0 := (mul_eq_zero.1 value).resolve_left (Complex.exp_ne_zero _)
  rw [Transcendence.K.scaledTranslatedThetaChar, translateWitt, smul_zero, zero_add, e, mul_zero, Pi.zero_apply]

private theorem exists_thetaConstant_values (z : AlgebraicThetaPoint g M K) (M₀ : M ≠ 0) :
    ∃ y : ThetaCharacteristic g M → K, LatticeDescription z.i y (thetaConstant M z.Ω) := by
  obtain ⟨ζ, e⟩ := z.root
  obtain ⟨κ, hKappaNorm, hκ⟩ := z.hMatchesClass
  refine ⟨fun b => ζ ^ (∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) * z.y b, κ, hKappaNorm, funext fun b => ?_⟩
  have phase : z.i (ζ ^ (∑ j, (b.1 j : ℕ) * (b.2 j : ℕ))) = thetaCharacteristicPhase b := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, e, ← zpow_natCast, ← ex_int_mul, thetaCharacteristicPhase]
    congr 1
    simp only [dotProduct, hcLe2, point2]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have value : thetaChar z.Ω (point2 b) = κ * z.i (z.y b) := congrFun hκ b
  rw [theta_constant_eq_phase_mul_char z.siegelProof.1, value, Pi.smul_apply, Function.comp_apply, map_mul, phase,
    smul_eq_mul, mul_left_comm]

private theorem map_homogeneous_component2 {ι : Type} (i : K →+* ℂ) (k : ℕ) (G : MvPolynomial ι K) :
    map i (homogeneousComponent k G) = homogeneousComponent k (map i G) := by
  ext d
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

private theorem theta_zero_iff_components_zero (hg : g ≠ 0) (M₀ : M ≠ 0) (h : CellAssignment Ω) (i : K →+* ℂ)
    (σ : ThetaCharacteristic g M → ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ)
    (G : MvPolynomial (ThetaCharacteristic g M) K) :
    (∀ z, eval₂ i (fun c => ε c * thetaSeries M Ω z (σ c)) G = 0) ↔
      ∀ k z, eval₂ i (fun c => ε c * thetaSeries M Ω z (σ c)) (homogeneousComponent k G) = 0 := by
  refine ⟨fun hG k z => ?_, fun hG z => ?_⟩
  · rw [← eval_map, map_homogeneous_component2]
    exact theta_relation_homogeneousComponent_eq_zero hg M₀ h σ ε (fun z => (eval_map _ _ _).trans (hG z)) k z
  · rw [← sum_homogeneousComponent G, eval₂_sum]
    exact Finset.sum_eq_zero fun k _ => hG k z

private theorem theta_vanishing_iff_conjugate [NumberField K] {i s : K →+* ℂ} (M₀ : M ≠ 0) (hM : levelBound5 g ∣ M)
    (hn : n.Coprime M) {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (hs : s ζ = ex (2 / M ^ 2) ^ n) (h : CellAssignment Ω) (h' : CellAssignment Ω')
    {y : ThetaCharacteristic g M → K} (hy : LatticeDescription i y (thetaConstant M Ω))
    (hy' : LatticeDescription s y (scaledPhaseCorrectedTheta M n Ω' 0)) (G : MvPolynomial (ThetaCharacteristic g M) K) :
    (∀ z, eval₂ i (thetaSeries M Ω z) G = 0) ↔ ∀ z, eval₂ s (scaledPhaseCorrectedTheta M n Ω' z) G = 0 := by
  rcases eq_or_ne g 0 with rfl | hg
  · have one (W : Matrix (Fin 0) (Fin 0) ℂ) (z) (j : K →+* ℂ) :
        eval₂ j (thetaSeries M W z) G = 0 ↔ eval 1 G = 0 := by
      rw [← map_eq_zero_iff j j.injective, ← coe_eval₂Hom, eval, map_eval₂Hom, RingHom.comp_id]
      simp only [Pi.one_apply, map_one, funext (thetaSeries_dim_zero W z)]
    have twist (z) : scaledPhaseCorrectedTheta M n Ω' z = thetaSeries M Ω' z :=
      (funext fun c => congrArg (phaseCorrectedThetaValue M Ω' z) (Subsingleton.elim _ _)).trans (twisted_theta_one_eq_thetaSeries h' z)
    simp only [twist, one]
  · obtain ⟨σ, ε, -, -, -, twist⟩ := exists_galois_permutation_thetaConstants (g := g) M₀ (four_dvd_of_scaledGrowthParameter_dvd hM) hn
    have e (z) : scaledPhaseCorrectedTheta M n Ω' z = fun c => ε c * thetaSeries M Ω' z (σ c) := funext fun c => twist Ω' z c h'
    have left := theta_zero_iff_components_zero hg M₀ h i id 1 G
    have right := theta_zero_iff_components_zero hg M₀ h' s σ ε G
    simp only [Pi.one_apply, one_mul, id] at left
    simp only [← e] at right
    rw [left, right]
    exact forall_congr' fun k =>
      theta_vanishing_iff_galois_conjugate M₀ hM hi hs h h' hy hy' (homogeneousComponent_isHomogeneous k G)

private theorem mem_thetaRelationIdeal_map_of_vanishes [NumberField K] {i : K →+* ℂ} (M₀ : M ≠ 0) (hM : levelBound5 g ∣ M)
    {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (h : CellAssignment Ω) {y : ThetaCharacteristic g M → K}
    (hy : LatticeDescription i y (thetaConstant M Ω)) {k : ℕ} (hk : k ≠ 0) {G : MvPolynomial (ThetaCharacteristic g M) ℂ}
    (hG : G.IsHomogeneous k) (zero : ∀ z, eval (thetaSeries M Ω z) G = 0) :
    G ∈ Ideal.map (map i) (thetaRelationIdeal K i Ω M) := by
  obtain ⟨m, hm⟩ := exists_bounded_extension_theta_lift
    (Nat.le_of_dvd (Nat.pos_of_ne_zero M₀) ((Dvd.intro _ rfl).trans hM)) (four_dvd_of_scaledGrowthParameter_dvd hM) hk
  obtain ⟨F, _, _, _, z, rfl, rfl, -⟩ := hm Ω h K i y (hy.imp fun _ e => e.2)
  obtain ⟨w, hw⟩ := exists_thetaConstant_values z (mul_ne_zero M₀ hk)
  obtain ⟨ξ, hξ⟩ := z.root
  obtain ⟨x, hx⟩ := exists_theta_relation_test_vectors M₀ (four_dvd_of_scaledGrowthParameter_dvd hM) hk (ξ ^ 2) w
  have square : z.i (ξ ^ 2) = ex (2 / (M * k : ℕ) ^ 2) ^ 1 := by
    rw [map_pow, hξ, ← zpow_natCast, ← ex_int_mul, pow_one]
    congr 1
    push_cast
    ring
  have points := (hx z.i 1 z.Ω (Nat.coprime_one_left _) square h (by rw [twisted_theta_one_eq_thetaSeries h]; exact hw)).2
  simp only [twisted_theta_one_eq_thetaSeries h] at points
  have comap : thetaRelationIdeal K (z.i.comp (algebraMap K F)) z.Ω M =
      (thetaRelationIdeal ℂ (RingHom.id ℂ) z.Ω M).comap (map (z.i.comp (algebraMap K F))) := by
    ext P
    simp only [Ideal.mem_comap, mem_thetaRelationIdeal_iff4, eval₂_id, eval_map]
  have := Module.Finite.of_restrictScalars_finite ℚ K F
  refine Submodule.span_induction ?_ (Ideal.zero_mem _) (fun _ _ _ _ => Ideal.add_mem _)
    (fun c P _ hP => smul_eq_C_mul P c ▸ Ideal.mul_mem_left _ _ hP)
    (mem_span_of_homogeneous_vanishing z.i x hG ((points G hG).1 zero))
  rintro _ ⟨H, ⟨hH, hHSpec⟩, rfl⟩
  rw [comap]
  refine mem_map_comap_of_conjugates_mem z.i fun s hs => ?_
  have base := (points _ (hH.map z.i)).2 fun a => by
    rw [eval_map, ← eval₂_comp, hHSpec, map_zero]
  have conjugate := (theta_vanishing_iff_galois_conjugate (n := 1) (i := z.i) (s := s) (ζ := algebraMap K F ζ)
    (y := algebraMap K F ∘ y) M₀ hM hi (by rw [pow_one, ← hi, ← hs]; rfl) h h hy
    (by rw [twisted_theta_one_eq_thetaSeries h]; rw [← hs] at hy; exact hy) hH).1 fun v => (eval_map _ _ _).symm.trans (base v)
  simpa only [mem_thetaRelationIdeal_iff4, eval₂_id, eval_map, twisted_theta_one_eq_thetaSeries h] using conjugate

private theorem map_theta_ideal_eq_complex [NumberField K] {i : K →+* ℂ} (M₀ : M ≠ 0) (hM : levelBound5 g ∣ M)
    {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (h : CellAssignment Ω) {y : ThetaCharacteristic g M → K}
    (hy : LatticeDescription i y (thetaConstant M Ω)) :
    Ideal.map (map i) (thetaRelationIdeal K i Ω M) = thetaRelationIdeal ℂ (RingHom.id ℂ) Ω M := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun P hP => ?_) fun G hG => ?_
  · simpa only [Ideal.mem_comap, mem_thetaRelationIdeal_iff4, eval₂_id, eval_map] using hP
  rw [mem_thetaRelationIdeal_iff4] at hG
  rcases eq_or_ne g 0 with rfl | hg
  · have reduce (P : MvPolynomial (ThetaCharacteristic 0 M) ℂ) :
        P - C (eval 1 P) ∈ Ideal.map (map i) (thetaRelationIdeal K i Ω M) := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa only [map_add, add_sub_add_comm] using add_mem hp hq
      | mul_X p c hp =>
        have generator : map i (X c - 1) ∈ Ideal.map (map i) (thetaRelationIdeal K i Ω M) :=
          Ideal.mem_map_of_mem _ ((mem_thetaRelationIdeal_iff4 _ _).2 fun z => by simp [thetaSeries_dim_zero])
        convert add_mem (Ideal.mul_mem_left _ p generator) hp using 1
        simp only [map_mul, map_sub, map_X, map_one, eval_X, Pi.one_apply]
        ring
    have value : eval 1 G = 0 := by
      rw [← hG 0, funext (thetaSeries_dim_zero Ω 0)]
      rfl
    simpa [value] using reduce G
  · have parts := theta_zero_iff_components_zero hg M₀ h (RingHom.id ℂ) id 1 G
    simp only [Pi.one_apply, one_mul, id] at parts
    rw [← sum_homogeneousComponent G]
    refine sum_mem fun k _ => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · have constant := parts.1 hG 0 0
      rw [homogeneousComponent_zero, eval₂_C, RingHom.id_apply] at constant
      rw [homogeneousComponent_zero, constant, C_0]
      exact zero_mem _
    · exact mem_thetaRelationIdeal_map_of_vanishes M₀ hM hi h hy hk (homogeneousComponent_isHomogeneous k G) (parts.1 hG k)

theorem theta_ideal_descent_and_conjugation (M₀ : M ≠ 0) (hM : levelBound5 g ∣ M) : ThetaRelationIdealDescends g M := by
  intro τ h L _ _ i y hy root
  have hy' := matches_theta_null_of_coordinates M₀ (four_dvd_of_scaledGrowthParameter_dvd hM) h hy
  refine ⟨?_, fun s => ?_⟩
  · obtain ⟨ζ, -, -, hi, -⟩ := exists_primitive_root_images M₀ i i root
    exact map_theta_ideal_eq_complex M₀ hM hi h hy'
  obtain ⟨ζ, n, hn, hi, hs⟩ := exists_primitive_root_images M₀ i s root
  obtain ⟨W, hW, conjugate⟩ := exists_conjugate_theta_point
    (Nat.le_of_dvd (Nat.pos_of_ne_zero M₀) ((Dvd.intro _ rfl).trans hM)) (four_dvd_of_scaledGrowthParameter_dvd hM) hi hs h hy'
  obtain ⟨σ, ε, unit, -, -, twist⟩ := exists_galois_permutation_thetaConstants (g := g) M₀ (four_dvd_of_scaledGrowthParameter_dvd hM) hn
  have e (z) : scaledPhaseCorrectedTheta M n W z = fun c => ε c * thetaSeries M W z (σ c) := funext fun c => twist W z c hW
  obtain ⟨κ, hKappaNorm, hκ⟩ := conjugate
  refine ⟨W, σ, ε, κ, hW, fun c => Complex.norm_eq_one_of_pow_eq_one (unit c) M₀, Ideal.ext fun G => ?_,
    (e 0).symm.trans hκ⟩
  rw [mem_thetaRelationIdeal_iff4, theta_vanishing_iff_conjugate M₀ hM hn hi hs h hW hy' ⟨κ, hKappaNorm, hκ⟩]
  simp only [e]
  exact (mem_eval_ker_iff_pointwise_zero s (fun z c => ε c * thetaSeries M W z (σ c)) G).symm

end PeriodLatticeRealization
