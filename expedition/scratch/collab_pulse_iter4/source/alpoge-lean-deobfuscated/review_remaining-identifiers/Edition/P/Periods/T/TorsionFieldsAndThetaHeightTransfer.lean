/- Reading edition
Bounds the degree and discriminant of fields fixing torsion and establishes algebraicity
and height estimates for normalized theta translates at torsion points.
-/

import P.Periods.B.BoundedHeightAlgebraicComplexNumbers
import P.Periods.O.OrbitSeparatorsAndInvariantSums
import P.Periods.P.PeriodDataImpliesEffectiveFiniteness
import P.Arithmetic.A.AbsoluteHeightsAndLegendreJBounds
import P.Periods.E.EffectiveThetaHeightBoundTransfer
import P.Periods.E.ExplicitThetaHeightAndPeriodTransfers
import P.AdditionalResults.H.HeightsEmbeddingsAndMinimalPolynomials

namespace PeriodLatticeRealization

open FieldOfDefinitionBounds AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module diagonalEqualizer diagonalEqualizer.stepFiber NumberField Height

theorem exists_bounded_field_separator {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {B : ℕ} (hd : finrank ℚ L ≤ B)
    (hD : (discr L).natAbs ≤ B) : ∃ ω, LowHeight (B * 2 ^ B + 2 : ℕ) ω ∧
      (Set.range fun σ : RingAut ℂ => σ ω).encard ≤ B ∧ ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, σ (i x) = i x := by
  obtain ⟨a, int, gen, c⟩ := Computable2.IntegralityLemmas.exists_bounded_integral_generator hd hD
  refine ⟨i a, ⟨L, _, _, i, a, rfl, (div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).1 ((ArithmeticCore.GoodReduction2.ht_le_log_of_integral_of_embeddings int
    (by exact_mod_cast Nat.succ_pos _) c).trans (Real.log_le_self (Nat.cast_nonneg _)))⟩, ?_, fun σ e => ?_⟩
  · refine (Set.encard_le_encard (t := (· a) '' (Set.univ : Set (L →+* ℂ))) ?_).trans
      ((Set.encard_image_le _ _).trans ?_)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨(σ : ℂ →+* ℂ).comp i, trivial, rfl⟩
    · rwa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Embeddings.card, Nat.cast_le]
  have : ((σ : ℂ →+* ℂ).comp i).toRatAlgHom = i.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a), gen]
      rfl
    · rintro _ rfl
      exact e
  exact DFunLike.congr_fun this

theorem exists_algebraic_aut_lift (e : AlgNumbers →+* ℂ) (σ : RingAut ℂ) : ∃ γ : RingAut AlgNumbers, ∀ z, e (γ z) = σ (e z) := by
  let _ := e.toAlgebra
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ AlgNumbers := IsAlgClosure.normal ℚ AlgNumbers
  let τ : ℂ ≃ₐ[ℚ] ℂ := .ofRingEquiv (f := σ) (map_ratCast σ)
  exact ⟨(τ.restrictNormal AlgNumbers).toRingEquiv, τ.restrictNormal_commutes AlgNumbers⟩

variable {K : ComplexSubfield} {A : AbelianVarietyGalois.AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g k N M : ℕ}

theorem UniformizationData.exists_torsion_point_lift (F : UniformizationData A e g) (N₀ : N ≠ 0) {y} (hy : N • y = 0) :
    ∃ P : AbelianVarietyGalois.GeometricPoint2 A, N • P = 0 ∧ AbelianVarietyGalois.CoordinateFamily.map A e rfl P = y := by
  obtain ⟨v, rfl⟩ := F.uniformization2.surj y
  obtain ⟨m, hm⟩ := (F.kernel _).1 ((F.exp.map_nsmul _ _).trans hy)
  refine ⟨F.torsion fun i => m i / N, ?_, (F.map_torsion _).trans (congrArg _ (smul_right_injective _ N₀ ?_))⟩
  · have := (F.torsionSmulIff 1 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [show (fun _ : symplecticIndex g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero] at this
    rw [← map_nsmul, this]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]
  · beta_reduce
    rw [hm, ← mulVec_smul]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]

theorem UniformizationData.exists_bounded_field_of_torsion_fixed [NumberField K] (F : UniformizationData A e g) {X : ThetaCoverData g k _ _}
    (c : F.IsUniformizedBy X) {n b D : ℕ} (N₀ : N ≠ 0) (hb : finrank ℚ K ≤ b) (hg : g ≤ b)
    (hD : (N ^ (2 * b)).factorial * b + N ≤ D) (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (good : ∀ (w : AbelianVarietyGalois.FinitePlace6 K) (E : AbelianVarietyGalois.CoordinateRankEmbedding w), n < E.p → AbelianVarietyGalois.GoodReduction3 A w) :
    ∃ (L : ComplexSubfield) (_ : NumberField L), finrank ℚ L ≤ D ∧
      (discr L).natAbs ≤ 3 ^ (selfPowerBound D * (n * n.factorial + n + 1)) ∧ ∀ σ : AbelianVarietyGalois.Invariant2 (e '' K),
        (∀ x : L, σ.1 (e x) = e x) → ∀ y, N • y = 0 → X.action σ y = y := by
  have fin := GeometricPointStabilizers.finite_geometric_torsion Torsion5.geometric_divisibility_and_torsion (model5 A) N₀
  obtain ⟨L, _, -, deg, fix⟩ := exists_torsion_field_degree_bound (DistribMulAction.toAddMonoidEnd (absoluteGaloisGroup K) (Hypotheses.GeometricPoint2 (model5 A))) fin
    ((Torsion5.geometric_divisibility_and_torsion _ (model5 A) _ N₀).2.le.trans (Nat.pow_le_pow_right N₀.bot_lt
      (Nat.mul_le_mul_left 2 (F.dim_eq.trans_le hg)))) (GeometricPointStabilizers.exists_common_finite_support fin)
  replace deg := (deg.trans (Nat.mul_le_mul_left _ hb)).trans (le_self_add.trans hD)
  obtain ⟨S, out, size⟩ := exists_effective_form K n
  refine ⟨L, ‹_›, deg, natAbs_le_three_pow_of_log_bound hK size (log_discr_le_towerConst deg S fun w hw hf γ i => (fix γ).2 fun P =>
    i.elim (fun E _ => good w E (out w hw E)) γ i N P fun d => hf ?_), fun σ h y hy => ?_⟩
  · exact w.asIdeal.mem_of_dvd (Int.cast_dvd_cast _ _ (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial N₀.bot_lt (le_add_self.trans hD)))) d
  obtain ⟨P, hP, rfl⟩ := F.exists_torsion_point_lift N₀ hy
  obtain ⟨γ, hγ⟩ := exists_algebraic_aut_lift e σ.1
  have q : (⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩ : AbelianVarietyGalois.absoluteGaloisGroup K) • P = P :=
    (fix _).1 (fun z m => e.injective ((hγ z).trans (h ⟨z, m⟩))) P hP
  refine AbelianVarietyGalois.CoordinateFamily.ext ((c.2 σ _).trans ?_)
  conv_rhs => rw [← q]
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (AbelianVarietyGalois.specMap2 e) P.schemeHom) =
    CategoryTheory.CategoryStruct.comp (AbelianVarietyGalois.specMap2 e)
      (CategoryTheory.CategoryStruct.comp (AbelianVarietyGalois.specMap2 (γ : AlgNumbers →+* AlgNumbers)) P.schemeHom)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ : AlgNumbers →+* AlgNumbers) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext hγ]

theorem ThetaCoverData.translate_eq_zero_or_thetaNull_mul {C : Type} [AddCommGroup C] {Γ} (X : ThetaCoverData g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M) (b)
    {x} (hx : X.map (M • x) = 0) :
    X.val_translate b x = 0 ∨ ∃ (n : ℤ) (r : LayeredIndex (Fin g) M), X.val_translate b x = ex (1 / M ^ 2) ^ n * thetaNullValue M X.Ω r := by
  obtain ⟨l, hl⟩ := X.integral _ hx
  obtain rfl : x = scaledShiftPoint M l := by
    rw [scaledShiftPoint, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)]
  unfold ThetaCoverData.val_translate
  split_ifs
  · exact .inr (theta_const_eq_translate X.siegelProof _ b ▸ theta_division_eq_phase_mul_value X.siegelProof M₀ d l b)
  · exact .inl rfl

theorem ThetaCoverData.exists_normalized_translate_height_le {C : Type} [AddCommGroup C] {Γ} (X : ThetaCoverData g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M)
    {L : Type} [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L) (eq : z.Ω = X.Ω) (b₀ a) {x}
    (hx : X.map (M • x) = 0) : ∃ y, (thetaNullValue M X.Ω b₀)⁻¹ * X.val_translate a x = z.i y ∧ logHeight₁ y ≤ logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, hKappa, hκ⟩ := z.hMatchesClass
  rw [eq] at hκ
  rcases X.translate_eq_zero_or_thetaNull_mul M₀ d a hx with v | ⟨m, r, v⟩
  · exact ⟨0, by rw [v, mul_zero, map_zero], by simpa using logHeight_nonneg _⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← ex_int_mul,
      PiIExponential.ex_eq_of_sub_even (t := 0) 1 (by push_cast; field_simp; ring), PiIExponential.ex_zero])
  have zero : logHeight₁ ζ = 0 := (mul_eq_zero.1 ((logHeight₁_pow ζ (2 * M ^ 2)).symm.trans
    (by rw [one, logHeight₁_one]))).resolve_left (by positivity)
  refine ⟨ζ ^ m * (z.y r / z.y b₀), ?_, (logHeight₁_mul_le _ _).trans ?_⟩
  · rw [v, hκ, map_mul, map_zpow₀, hζ, map_div₀, ← mul_div_mul_left (z.i _) _ hKappa, mul_left_comm, inv_mul_eq_div]
    rfl
  · rw [logHeight₁_zpow, zero, mul_zero, zero_add]
    exact Real.log_le_log (mulHeight₁_pos _) (mul_height_ratio_le _ _ _)

theorem ThetaCoverData.isAlgebraic_translate_div_thetaNull {C : Type} [AddCommGroup C] {Γ} (X : ThetaCoverData g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M)
    {c ε θ} (hFinMod : ArithmeticThetaValues e X.Ω c ε θ) {b₀} (n₀ : thetaNullValue M X.Ω b₀ ≠ 0) (a) {m : ℕ} (m₀ : m ≠ 0) {x}
    (hx : X.map (m • x) = 0) : IsAlgebraic ℚ (((thetaNullValue M X.Ω b₀)⁻¹ • X.val_translate a) x) := by
  have alg (y : AlgNumbers) : IsAlgebraic ℚ (e y) := ((AlgebraicClosure.isAlgebraic ℚ).1 y).algHom e.toRatAlgHom
  have exceptionRateNNReal (j : ℕ) (r : LayeredIndex (Fin g) j) : thetaNullValue j X.Ω r = c * e (θ (hpq2 r)) :=
    .trans (congrArg (thetaChar X.Ω) (by ext <;> simp [point2, withTensor, hpq2])) (hFinMod.exceptionRateNNReal (hpq2 r))
  have root (j : ℕ) : ex (1 / (j : ℂ) ^ 2) = e (ε (1 / j ^ 2)) := ((hFinMod.ex _).trans (by simp)).symm
  rw [Pi.smul_apply, smul_eq_mul]
  rcases X.translate_eq_zero_or_thetaNull_mul (mul_ne_zero M₀ m₀) (d.mul_right m) a (x := x)
    (by rw [mul_smul, map_nsmul, hx, nsmul_zero]) with v | ⟨j, r, v⟩
  · rw [v, mul_zero]
    exact isAlgebraic_zero
  rw [exceptionRateNNReal] at n₀
  rw [v, exceptionRateNNReal M, exceptionRateNNReal (M * m), root, mul_left_comm, inv_mul_eq_div, mul_div_mul_left _ _ (left_ne_zero_of_mul n₀),
    ← map_div₀, ← map_zpow₀, ← map_mul]
  exact alg _

theorem transfer_effective_cover_theta_bound {β : ℕ → ℕ} (hβ : Computable β) (h : EffectiveCoverThetaHeight β) : ComputableThetaValueHeights β := by
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨Q, hQ, q⟩ := exists_computable_log_height_bound
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ n t, ∃ D, (((16 * t) ^ 2) ^ (2 * β n)).factorial * β n +
      (16 * t) ^ 2 = D ∧ D + 3 ^ (selfPowerBound D * (n * n.factorial + n + 1)) + (torsionFieldDegreeBound (β n + t) + 3 ^
        (selfPowerBound (torsionFieldDegreeBound (β n + t)) * (n * n.factorial + n + 1))) + (H n t + (β n + β n + 1 + t)) = B (n, t) := by
    have c₁ : Computable fun x : ℕ × ℕ => (((16 * x.2) ^ 2) ^ (2 * β x.1)).factorial * β x.1 + (16 * x.2) ^ 2 := by
      fun_prop
    have c₂ : Computable torsionFieldDegreeBound := by
      unfold torsionFieldDegreeBound
      fun_prop
    have c₃ : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (selfPowerBound x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by
      have := computable_selfPowerBound
      generalize selfPowerBound = τ at this ⊢
      fun_prop
    exact ⟨_, tailComplementSum.add (tailComplementSum.add (c₃.comp (.pair .fst c₁)) (c₃.comp (.pair .fst (c₂.comp (tailComplementSum.add (hβ.comp .fst) .snd)))))
      (tailComplementSum.add hH (by fun_prop : Computable fun x : ℕ × ℕ => β x.1 + β x.1 + 1 + x.2)), fun _ _ => ⟨_, rfl, rfl⟩⟩
  have hT : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B := by fun_prop
  refine ⟨fun n t => (fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B) (B (n, t)), hT.comp hB,
    fun n t K _ A e g F hb hg hK good k M X M₀ hMBase d c => ?_⟩
  obtain ⟨D, hD, b⟩ := b n t
  beta_reduce
  generalize B (n, t) = B at b ⊢
  obtain ⟨L', _, hFirstCurve, hSecondCurve, fix⟩ := F.exists_bounded_field_of_torsion_fixed c (N := (16 * M) ^ 2) (D := D) (by positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans hMBase
  have hEightDvd : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have hPeriodEq (m : symplecticIndex (AbelianVarietyGalois.dim A) → ℤ) :
      remaining_condition X.Ω (localShiftPoint (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, Transcendence.K.remaining_condition]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : symplecticIndex (AbelianVarietyGalois.dim A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (hPeriodEq (Sum.elim l.1 l.2))⟩
  have exp (m : symplecticIndex (AbelianVarietyGalois.dim A) → ℤ) : k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← hPeriodEq, ← map, ← map_nsmul, X.exponent]
  have low := h n t K A _ _ _ _ hb hg hK good F.uniformization2 X.Ω ⟨X.siegelProof, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨S, out, size⟩ := exists_effective_form K n
  obtain ⟨e', ε, _, _, Y, ρ, hRho, eq', -, r⟩ := period_data_of_normalized_exp (A := model5 A) (g := AbelianVarietyGalois.dim A) (u := F.exp) rfl
    ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩ X.siegelProof hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, hzBound⟩ := exists_bounded_field_of_residues (n := β n + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left hMBase) hEightDvd (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (hRho.toLevelStructure X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => hRho.hasCompatibleGaloisLift X.ne_zero r
  replace hzBound := natAbs_le_three_pow_of_log_bound hK size hzBound
  replace eq := eq.trans eq'
  have hFinMod := eq' ▸ Y.hFinMod
  generalize 3 ^ (selfPowerBound D * _) = x₁, 3 ^ (selfPowerBound _ * _) = x₂, torsionFieldDegreeBound _ = x₃ at b deg hzBound hSecondCurve
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.siegelProof (eq ▸ low.mono (by omega)) (period_comparison_refl _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := exists_bounded_field_separator z.i hL (hzBound.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ := exists_bounded_field_separator (B := B) (e.comp (algebraMap L' AlgNumbers)) (hFirstCurve.trans (by omega))
    (hSecondCurve.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := exists_bounded_orbit_separator o₁ o₂
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (theta_values_ne_zero_of_even X.siegelProof (even_iff_two_dvd.2 (.trans (by decide) hEightDvd)) M₀)
  have val := fun a x => X.exists_normalized_translate_height_le M₀ d z eq b₀ a (x := x)
  refine ⟨(thetaNullValue M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀, ⟨(l₁.add ((height_bound_nat_cast s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩, fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.isAlgebraic_translate_div_thetaNull M₀ d hFinMod n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end PeriodLatticeRealization
