/- Reading edition
Uses inertia automorphisms fixing ζ to produce small moduli and paired coordinate data,
then builds approximation data for primes where conjugate theta coordinates remain close,
assembling the inertia step.
-/

import P.SpecialPoints.B.BoundedIntegralityOfAlgebraicCombinations
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.PureShimura.I.InertiaPrimeFamily

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.H.U
open Matrix Complex Siegel2.FrobeniusProjectiveFiltration Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open MvPolynomial (aeval eval monomial)
open Siegel2.F (embed2)
open Siegel2.uniformHeightOrSubspace (IsValuationCompatible IsInertiaOnAlgebraic bracket2)
open scoped IntermediateField
open NumberField
attribute [local irreducible] PureShimuraBounds2.A GrowthBounds.E
variable {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} {m m₀ c : ℕ}
theorem relMatrix_of_inputs (theta_values_galois_transform : GaloisConjugationStatement) (fr : PureShimuraBounds2.EffectiveResidueSeparation.residueSeparationBound C ζ m₀ c) (z : zFamily C ζ) (isActiveSlot : PowerValuesCommuteWithCells C) : ∀ (I : BoundedIndexData C m) x S X U N v σ₁ u₁, FieldInequalityAt I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → IsSubalgebraAdmissible D U (x false) → D.IsCellProjection U N v → C.GaloisCompatibleData σ₁ (x false) (x true) u₁ →
    ∀ l Y (Λ : BoxOutputIndex C ζ m₀ l Y), 0 < l → 2 ≤ Y → ∃ (M : ℕ) (v' : _), 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → IsInertiaOnAlgebraic O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      relMatrix I Λ (gatherAt l v) v' X x S O true := by
  intro I x S X U N v σ₁ u₁ hat his t alg hUniform12 hpr m1 l Y Λ hLambda threshold15
  obtain ⟨M, M0, hSqLeCube, fr⟩ := fr l Y Λ threshold15 _ (hat.2 true).1 _ (hat.2 true).2.1
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, gatherAt l (u₁ l) * gatherAt l v * gatherAt l (u' l), M0, hSqLeCube, fun O σ index hO uniform_period_consequence2 e f g rel => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hat.2 false
  obtain ⟨thetaWitness, hThetaWitness, hThetaValuesEq⟩ := hat.2 true
  obtain ⟨u, mk⟩ := theta_values_galois_transform D C ζ z σ I.c₀ _ a1 _ thetaWitness a2 e fun c => by rw [← a3, ← hThetaValuesEq, f]
  obtain ⟨g', r, h⟩ := Λ.is_galois_of_algebraic_alg_closed σ _ _ u e mk
  obtain ⟨T, q, A, -, hProp, hT⟩ := his.1
  obtain rfl : g' = g := Subtype.ext (Equiv.ext fun ω => fr O index (fun c => hThetaValuesEq c ▸ hO _) ⟨T, q, by
      simp only [← hThetaValuesEq]
      exact Siegel2.IsKeyConsistent.val_eq_one_of_mul_eq_one _ ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => hO _)) ((O.valuation_le_one_iff _).2 (hO (I.χ true)))
        (by rw [mul_comm, hT, hProp t, pow_zero, map_one])⟩ _ _ fun a => by
    have b := theta_coordinate_mem_hull (Λ := Λ) hat false (a, ω)
    have := O.valuation.map_add_lt (uniform_period_consequence2 _ (is_algebraic_of_mem_hull alg b) (mem_integral_hull_iff.1 b O hO)) (rel (a, ω))
    rwa [sub_add_sub_cancel, show σ (Λ.U I.c₀ (x false) (a, ω)) = Λ.U I.c₀ (x true) (a, g'.1 ω) from h _ _ _] at this)
  have hLocalConsequence := reduce_mod_eq_of_congr (i l hLambda)
  have hProductConsequence := reduce_mod_eq_of_congr (isActiveSlot _ _ _ U N v (C.mul _ _ _ _ _ _ _ mk m') hUniform12 hpr l hLambda)
  simp only [map_mul4] at hLocalConsequence hProductConsequence
  rw [r, mul_assoc, mul_assoc, ← hProductConsequence, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (hLocalConsequence.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]
theorem approx_closure_of_bounds (theta_values_galois_transform : GaloisConjugationStatement) (fr : PureShimuraBounds2.EffectiveResidueSeparation.residueSeparationBound C ζ m₀ c) (hIndexJ : Siegel2.uniformHeightOrSubspace.CartanConjugacy) (hH : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement) (z : zFamily C ζ) (isActiveSlot : PowerValuesCommuteWithCells C) (e : RefinementWitness (C.r 3) Empty ↪ Fin m)
    {a : ℕ} (ho : IsBoundedIntegral2 a ζ) : ∀ y (k k₁ : ComplexSubfield) [NumberField k₁] η U N v c₀ T (φ : k₁ →+* ℂ) c₁ (s : Finset ℕ) (B : ℕ), C.Support2 k y →
    C.HasIntegralHeightBound k y η → k ≤ k₁ → ζ ∈ k₁ → IsSubalgebraAdmissible D U y → D.IsCellProjection U N v → C.θ 3 y c₀ ≠ 0 → T ∈ C.𝒯 3 →
    (m * ((C.r 3 + 6) * (a + 1)) + 1) * Module.finrank ℚ k₁ ^ 2 ≤ B → s.Nonempty →
    (∀ p ∈ s, hPowLe14 ζ (embed2 (C.θ 3) c₀ y) T φ c₁ p) → approxClosure C ζ m₀ m c B η y v s := by
  have hAux := relMatrix_of_inputs (m := m) theta_values_galois_transform fr z isActiveSlot
  rintro y k k₁ _ η U N v c₀ T φ c₁ s B hBounds2 hs le hMul17 hUniform12 hpr n0 hT hB ⟨p₁, hp₁⟩ hQ
  obtain ⟨-, O₁, τ, -, -, f1, f2, hTauSpec, hConstraint, -⟩ := hQ p₁ hp₁
  obtain ⟨x', u₁, m1, -⟩ := (C.ex 3 τ three_pos dvd_rfl (galois_fix_level_three_root z f1)).1 y hBounds2.1
  obtain ⟨n1, r1⟩ := ConjugateThetaCoordinates.projective_theta_conj z f1 m1 c₀
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := exists_compositum_two_embeddings k₁ φ
  have hKOneSubset : ∀ b ∈ k₁, b ∈ k' := fun b h => (congrArg (· ∈ k') (hι ⟨b, h⟩)).mp (ι ⟨b, h⟩).2
  have hTauMem : ∀ b ∈ k₁, τ b ∈ k' := fun b h => (congrArg (· ∈ k') ((hι' ⟨b, h⟩).trans (f2 ⟨b, h⟩).symm)).mp (ι' ⟨b, h⟩).2
  have hThetaRatioMem : ∀ c, embed2 (C.θ 3) c₀ y c ∈ k₁ := fun c => le (hBounds2.2.2.2 c c₀)
  obtain ⟨u, u1, hLeMul3⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = embed2 (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = τ (embed2 (C.θ 3) c₀ y c) :=
    ⟨fun j c => cond j ⟨_, hTauMem _ (hThetaRatioMem c)⟩ ⟨_, hKOneSubset _ (hThetaRatioMem c)⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, hySpec, hyData, hyEq, hyBound, -, -, hyRestriction⟩ := exists_slot_assignment e c₀ true (u false c₁ - u true c₁) ⟨ζ, hKOneSubset _ hMul17⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => hTauSpec (by rw [← hLeMul3, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, embed2 (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ((∏ c ∈ T, u true c : k') : ℂ) = τ (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) := by simp [hLeMul3]
  have p0 : ∏ c ∈ T, embed2 (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at hConstraint
  have hat : FieldInequalityAt (slotIndices e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [hySpec], Bool.forall_bool.2
    ⟨⟨hBounds2.1, n0, fun c => by simp only [hyEq, u1]; rfl⟩, (C.wf _ _ _ _ m1).2.1, n1.1 n0, fun c => by simp only [hyEq, hLeMul3, r1]; rfl⟩⟩
  have his : ∀ X, Is (slotIndices e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [hyData, hyEq, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 (p2.symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, hyEq, hyEq]⟩, fun c => by rw [yz, hyEq, hyEq, hyBound, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have hSetCondition := hs.1
  obtain ⟨t, htSpec, t0, t1, t2⟩ := exists_integral_monic_minpoly_lift hs n0
  obtain ⟨H, hFinrankMulLeH, hScaledHLe⟩ : ∃ H : ℝ, Module.finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ B * (η + 1) :=
    ⟨Module.finrank ℚ k₁ ^ 2 * ((a + 1) * (η + 1)), mul_le_mul (by exact_mod_cast hk') (by nlinarith [mul_nonneg a.cast_nonneg hSetCondition])
      (by positivity) (by positivity), by
      have : ((m * ((C.r 3 + 6) * (a + 1)) * Module.finrank ℚ k₁ ^ 2 : ℕ) : ℝ) ≤ B :=
        Nat.cast_le.2 ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hB)
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
      push_cast; ring⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')
  have d1 := mul_nonneg d0 hSetCondition
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, Height.logHeight₁ (u j c) ≤ H := Bool.forall_bool.2
    ⟨fun c => (height_bound4 _ (hKOneSubset _ (le htSpec)) t0 t1 (u1 c ▸ t2 c)).trans (by linarith), fun c => (height_bound4 _ (hTauMem _ (le htSpec))
      ((map_ne_zero τ).2 t0) (t1.map τ) (by rw [hLeMul3, ← map_mul]; exact (t2 c).map τ)).trans (by linarith)⟩
  have hd : ∀ c, Height.logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := Height.logHeight₁_sub_le (u false c) (u true c)
    rw [totalWeight_eq_finrank] at a
    have := mul_le_of_le_one_right d0 (show Real.log 2 ≤ 1 by have := Real.log_two_lt_d9; linarith)
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose! pp O σ vp uniform_period_consequence2 g1 g2 _ un mem hMax2 using hQ
  have hSigmaEqTau : ∀ p ∈ s, ∀ b ∈ k₁, σ p b = τ b := fun p h b c => (g2 p h ⟨b, c⟩).trans (f2 ⟨b, c⟩).symm
  have lt : ∀ p ∈ s, ∀ b ∈ k₁, b ∈ O p → (O p).valuation (b - τ b) < 1 := fun p h b c d => by
    rw [Valuation.map_sub_swap, ← hSigmaEqTau p h b c]; exact uniform_period_consequence2 p h b (Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base _ c) d
  have hyMemO : ∀ p ∈ s, ∀ i, (y' i : ℂ) ∈ O p := fun p h => by
    have hCoordMemO := fun c => ((O p).valuation_le_one_iff _).1 (lt p h _ (hThetaRatioMem c) (mem p h c)).le
    refine hyRestriction (fun x => (x : ℂ) ∈ O p) (zero_mem _) (by simpa [u1, hLeMul3] using hCoordMemO c₁) (Siegel2.ValuationGaloisDescent.integers_mem_valuationSubring _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem p h c, fun c => by simpa [hLeMul3] using sub_mem (mem p h c) (hCoordMemO c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt p h _ (prod_mem fun c _ => hThetaRatioMem c) (prod_mem (t := T) fun c _ => mem p h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un p h, inv_one]
      · rw [p2, ← sub_sub_cancel (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) (τ _), Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un p h).symm),
          un p h, inv_one]
    · simpa [u1, hLeMul3, hSigmaEqTau p h _ (hThetaRatioMem _)] using div_le_one_of_le₀ (hMax2 p h c) zero_le
  have wp := fun p h => (valuation_comap_lt_one_iff (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p h)
  refine ⟨slotIndices e c₀ true, (cond · x' y), k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz],
    hk'.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hB), (log_height_tuple_le hH (hyRestriction (Height.logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [Height.logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((height_bound4 _ (one_mem _) one_ne_zero (isBoundedIntegral_one.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [Height.logHeight₁_inv]; linarith [logHeight_prod_le2 (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, logHeight_div_le_add (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [Height.logHeight₁_zero]; linarith) (·.elim))).trans hScaledHLe, fun P _ => ⟨his P, fun p h => ⟨pp p h, wp p h, hyMemO p h,
      (valuation_comap_lt_one_iff _ _ _).2 (by simpa [yz, u1, hLeMul3] using lt p h _ (hThetaRatioMem c₁) (mem p h c₁))⟩, fun l Y Λ lp _ threshold15 => ?_⟩⟩
  obtain ⟨M, v', M0, hSqLeCube, hM⟩ := hAux _ _ _ P U N v τ u₁ hat (bounded_type_map_mono (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base _ (y' i).2) hUniform12 hpr m1 l Y Λ lp.pos threshold15
  refine ⟨M, v', M0, hSqLeCube.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)), fun p h n O' e' => ?_⟩
  replace e' : O'.comap (algebraMap k' ℂ) = (O p).comap (algebraMap k' ℂ) := e'
  obtain ⟨σ', hSigmaLift, hσ'⟩ := hIndexJ k' (O p) O' (σ p) e'.symm (uniform_period_consequence2 p h)
  have hSigmaLiftEqTau : ∀ b ∈ k₁, σ' b = τ b := fun b c => (hσ' b (hKOneSubset b c) (hSigmaEqTau p h b c ▸ hTauMem b c)).trans (hSigmaEqTau p h b c)
  exact hM O' σ' (valuation_natCast_eq_one6 O' (by rw [← map_natCast (algebraMap k' ℂ), ← valuation_comap_lt_one_iff, e']; exact wp p h) (pp p h) n)
    (fun i => (e'.ge (hyMemO p h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) hSigmaLift ((hSigmaLiftEqTau _ hMul17).trans f1) fun c => by
      simp only [hyEq, u1, hLeMul3, hSigmaLiftEqTau _ (hThetaRatioMem c)]
end PureShimura2.H.U
namespace PureShimura2.H.U
open Matrix Complex Siegel2.FrobeniusProjectiveFiltration Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open MvPolynomial (aeval eval monomial)
open Siegel2.F (embed2)
open Siegel2.uniformHeightOrSubspace (IsValuationCompatible IsInertiaOnAlgebraic bracket2)
open scoped IntermediateField
open NumberField
attribute [local irreducible] PureShimuraBounds2.A GrowthBounds.E
theorem secondary_branch_inert_case : PureShimuraBounds2.EffectiveResidueSeparation.inertiaPrimeFamilyFromInputs := by
  intro hCond zeta fr theta_values_galois_transform hIndexJ hH D C ζ z m₀ R matrixCentralizer hRSpec isActiveSlot
  classical
  have hRProp : GrowthBounds.ScaleAtLeast65536 R := matrixCentralizer.1
  have hRAux := matrixCentralizer.2.1
  obtain ⟨a, param, a0, ho, fx, hZetaSpec⟩ := zeta ζ R hRProp z.1 matrixCentralizer.2.2.1
  have cl := approx_closure_of_bounds theta_values_galois_transform (fr D C ζ z m₀ R matrixCentralizer hRSpec) hIndexJ hH z isActiveSlot (Fintype.equivFin _).toEmbedding ho
  have hCardLe : Fintype.card (RefinementWitness (C.r 3) Empty) ≤ PureShimuraBounds2.A 3 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_bool, Fintype.card_empty]
    exact (PureShimuraBounds2.EffectiveResidueSeparation.tower_bound_of_le hRProp).trans (hCond 1 R hRProp (PureShimuraBounds2.EffectiveResidueSeparation.tower_bound_of_le hRProp))
  replace param := param.trans (hCond 5 R hRProp (PureShimuraBounds2.EffectiveResidueSeparation.tower_bound_of_le hRProp))
  have u : ∀ {x}, x ≤ GrowthBounds.E 2 (PureShimuraBounds2.A 3 R) → x ≤ PureShimuraBounds2.A 9 R := fun h => h.trans
    ((hCond 2 _ (PureShimuraBounds2.Setup6.hundred_le_lam hRProp) (PureShimuraBounds2.EffectiveResidueSeparation.tower_bound_of_le (PureShimuraBounds2.Setup6.hundred_le_lam hRProp))).trans (PureShimuraBounds2.Setup6.A_comp_eq_add.le.trans (PureShimuraBounds2.Setup6.ack_iterate_mono_index (by decide))))
  replace hRAux := (le_self_add.trans hRAux).trans (PureShimuraBounds2.EffectiveResidueSeparation.le_ack_iterate2 3 R)
  replace hRProp : GrowthBounds.ScaleAtLeast65536 (PureShimuraBounds2.A 3 R) := PureShimuraBounds2.Setup6.hundred_le_lam hRProp
  generalize PureShimuraBounds2.A 3 R = c at cl hCardLe param u hRAux hRProp
  generalize Fintype.card (RefinementWitness (C.r 3) Empty) = m at cl hCardLe
  have pa := GrowthBounds.PolyBoundedBy.id2.mul (.const a)
  obtain ⟨d, hdBound, hd⟩ := GrowthBounds.PolyBoundedBy.ex <| (((GrowthBounds.PolyBoundedBy.const (m * ((C.r 3 + 6) * (a + 1)) + 1)).mul (pa.pow 2)).add
    ((GrowthBounds.PolyBoundedBy.const (C.r 3)).mul ((GrowthBounds.PolyBoundedBy.const (2 ^ C.r 3)).mul (pa.mul (.const (C.r 3)))))).add (.const a)
  replace hdBound : d + c ≤ m * ((C.r 3 + 6) * (a + 1)) + 3 * a + 2 * C.r 3 + 2 ^ C.r 3 + 9 + c := by
    generalize m * ((C.r 3 + 6) * (a + 1)) = u1 at hdBound ⊢
    generalize 2 ^ C.r 3 = hLeMul3 at hdBound ⊢
    omega
  refine ⟨m, d + c, u (GrowthBounds.le_E_of_le 2 hCardLe), u (GrowthBounds.up (hdBound.trans (PureShimuraBounds2.EffectiveResidueSeparation.tower_bound_of_le hRProp))), fun y k η U N P v 𝒬 hBounds2 hs hUniform12 hpr hP hk hQ => ?_⟩
  clear hdBound hCardLe param hRAux hRSpec u
  have := hBounds2.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  obtain ⟨k₁, _, le, hMul17, r⟩ := hZetaSpec k
  replace r := r.trans (Nat.mul_le_mul_right a hk)
  replace hd := (hd P hP).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  refine (SegmentOutputs.of_split_by_predicate (W := approxClosure C ζ m₀ m c B η y v) (· ∣ a) a.cast_nonneg (mul_nonneg (Nat.cast_nonneg _) le_rfl)
    (fun s h => sum_log_prime_divisors_le a0 s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s _ h => SegmentOutputs.union_uniform
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × (k₁ →+* ℂ) × Fin (C.r 3)) (fun i p => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        hPowLe14 ζ (embed2 (C.θ 3) i.1 y) i.2.1 i.2.2.1 i.2.2.2 p) le_rfl (fun p b => ?_) fun i t ⟨p, b⟩ g => .one2
      (cl y k k₁ η U N v _ _ _ _ t B hBounds2 hs le hMul17 hUniform12 hpr (g p b).1 (g p b).2.1 ((Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left r 2)).trans (by omega)) ⟨p, b⟩ fun p b => (g p b).2.2)).mono
    (W' := approxClosure C ζ m₀ m (d + c) B η y v) (fun s h => h.mono hs.1 le_rfl (Nat.le_add_left _ _)) ?_ ?_
  · obtain ⟨pp, O, vp, hFrob, g⟩ := hQ p (h p b).1
    obtain ⟨σ, uniform_period_consequence2, x, hValuation, mv, gen⟩ := g rfl
    obtain ⟨c₀, n0, mem⟩ := chart2 C hBounds2.1 O
    have f := fx O σ (valuation_natCast_eq_one6 O vp pp (h p b).2) uniform_period_consequence2
    obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) = 1 := by
      by_contra! q
      exact hFrob.1 ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩ rfl
    have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
    obtain ⟨c₁, hMax2⟩ := Finite.exists_max fun c => O.valuation (embed2 (C.θ 3) c₀ y c - σ (embed2 (C.θ 3) c₀ y c))
    refine ⟨(c₀, T, (σ : ℂ →+* ℂ).comp (algebraMap k₁ ℂ), c₁), n0, hT, pp, O, σ, vp, uniform_period_consequence2, f, fun _ => rfl, fun e => mv ?_, un, mem, hMax2⟩
    have q : ∀ c, σ (embed2 (C.θ 3) c₀ y c) = embed2 (C.θ 3) c₀ y c := fun c => by
      have := hMax2 c
      rw [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    let F : ComplexSubfield := ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q
    refine (gen.2 (k ⊓ F) ⟨hBounds2.1, FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : k ⊓ F ≤ k)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : k ⊓ F ≤ k)), ⟨hBounds2.2.2.1, galois_fix_level_three_root z f⟩, fun i j => ⟨hBounds2.2.2.2 i j, ?_⟩⟩ hValuation).2
    rw [← div_div_div_cancel_right₀ n0]
    exact F.div_mem (q i) (q j)
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, NumberField.Embeddings.card, mul_one]
    exact le_trans (by gcongr) (le_trans (by omega) hd : C.r 3 * (2 ^ C.r 3 * (P * a * C.r 3)) ≤ B)
  · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have := div_nonneg hs.1 P.cast_nonneg
    linarith
end PureShimura2.H.U
