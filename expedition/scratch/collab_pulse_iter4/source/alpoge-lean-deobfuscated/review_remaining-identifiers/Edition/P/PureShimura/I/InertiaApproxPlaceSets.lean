/- Reading edition
Constructs small moduli for inertia-compatible paired data and shows that place sets where
Galois conjugate theta coordinates nearly coincide admit approximation data, assembling
the true case of the reduction.
-/

import P.PureShimura.P.PlaceSetHeightBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.U.mappedPoly
open Matrix Complex Siegel2.FrobeniusProjectiveFiltration Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open MvPolynomial (aeval)
open Siegel2.F (embed2)
open Siegel2.uniformHeightOrSubspace (IsInertiaOnAlgebraic)
open MixedShimura2.Special2 (ht LaurentPoly)
open MixedShimura3.R (Place2)
open NumberField PureShimura2.H.HeightBoundedAlgebraics Height Module
variable {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} {m m₀ : ℕ}

theorem exists_relMatrix_constant (theta_values_galois_transform : GaloisConjugationStatement) (fr : explicitStabilizerConstants) (z : zFamily C ζ) : ∃ c : ℕ, ∀ (I : BoundedIndexData C m) x S X σ₁ u₁, FieldInequalityAt I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → C.GaloisCompatibleData σ₁ (x false) (x true) u₁ → ∀ l Y (Λ : BoxOutputIndex C ζ m₀ l Y), 0 < l → 2 ≤ Y →
    ∃ M : ℕ, 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ v, MixedShimura3.eligible C (x false) v → ∃ v', ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → IsInertiaOnAlgebraic O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      relMatrix I Λ (gatherAt l v) v' X x S O true := by
  obtain ⟨c, fr⟩ := fr D C ζ z m₀
  refine ⟨c, fun I x S X σ₁ u₁ hat his t alg m1 l Y Λ hLambdaProp threshold15 => ?_⟩
  obtain ⟨M, M0, hSqLeCube, fr⟩ := fr l Y Λ threshold15
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, M0, hSqLeCube, fun v isActiveSlot => ⟨gatherAt l (u₁ l) * gatherAt l v * gatherAt l (u' l), fun O σ hSigma hO uniform_period_consequence2 e f g rel => ?_⟩⟩
  obtain ⟨a1, a2, a3⟩ := hat.2 false
  obtain ⟨thetaWitness, hThetaWitness, hThetaValuesEq⟩ := hat.2 true
  obtain ⟨u, mk⟩ := theta_values_galois_transform D C ζ z σ I.c₀ _ a1 _ thetaWitness a2 e fun c => by rw [← a3, ← hThetaValuesEq, f]
  obtain ⟨g', r, h⟩ := Λ.is_galois_of_algebraic_alg_closed σ _ _ u e mk
  obtain ⟨T, q, A, -, hAuxSpec, hT⟩ := his.1
  obtain rfl : g' = g := Subtype.ext (Equiv.ext fun ω => fr _ thetaWitness _ O hThetaWitness hSigma (fun c => hThetaValuesEq c ▸ hO _) ⟨T, q, by
      simp only [← hThetaValuesEq]
      exact Siegel2.IsKeyConsistent.val_eq_one_of_mul_eq_one _ ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => hO _)) ((O.valuation_le_one_iff _).2 (hO (I.χ true)))
        (by rw [mul_comm, hT, hAuxSpec t, pow_zero, map_one])⟩ _ _ fun a => by
    have b := theta_coordinate_mem_hull (Λ := Λ) hat false (a, ω)
    have := O.valuation.map_add_lt (uniform_period_consequence2 _ (is_algebraic_of_mem_hull alg b) (mem_integral_hull_iff.1 b O hO)) (rel (a, ω))
    rwa [sub_add_sub_cancel, show σ (Λ.U I.c₀ (x false) (a, ω)) = Λ.U I.c₀ (x true) (a, g'.1 ω) from h _ _ _] at this)
  have hEvalI := reduce_mod_eq_of_congr (i l hLambdaProp)
  have hEvalMul := reduce_mod_eq_of_congr (isActiveSlot _ _ (C.mul _ _ _ _ _ _ _ mk m') l hLambdaProp)
  simp only [map_mul4] at hEvalI hEvalMul
  rw [r, mul_assoc, mul_assoc, ← hEvalMul, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (hEvalI.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]

def hPowLe14 (ζ : ℂ) {r : ℕ} (u u' : Fin r → ℂ) (T : Finset (Fin r)) (c₁ : Fin r) : Place2 := fun O => ∃ σ : ℂ ≃+* ℂ, IsInertiaOnAlgebraic O σ ∧ σ ζ = ζ ∧
  (∀ c, σ (u c) = u' c) ∧ u' c₁ ≠ u c₁ ∧ O.valuation (∏ c ∈ T, u c) = 1 ∧ (∀ c, u c ∈ O) ∧
    ∀ c, O.valuation (u c - u' c) ≤ O.valuation (u c₁ - u' c₁)
theorem exists_approx_closure (theta_values_galois_transform : GaloisConjugationStatement) (fr : explicitStabilizerConstants) (hIndexJ : Siegel2.uniformHeightOrSubspace.CartanConjugacy) (z : zFamily C ζ) (e : RefinementWitness (C.r 3) Empty ↪ Fin m) {a : ℕ} (ho : IsBoundedIntegral2 a ζ) :
    ∃ c : ℕ, ∀ y x' (k k' : ComplexSubfield) [NumberField k'] (η : ℝ) c₀ T c₁ (s : Place2) (B : ℕ), C.Support2 k y → C.Support2 k x' → 0 ≤ η →
    (∀ c (σ : ℂ ≃+* ℂ), HeightBounded η (σ (embed2 (C.θ 3) c₀ y c))) → k ≤ k' → ζ ∈ k' → finrank ℚ k' ≤ B * finrank ℚ k → C.θ 3 y c₀ ≠ 0 →
    T ∈ C.𝒯 3 → m * ((C.r 3 + 6) * (a + 1)) ≤ B → (∃ O, s O) →
    (∀ O, s O → hPowLe14 ζ (embed2 (C.θ 3) c₀ y) (embed2 (C.θ 3) c₀ x') T c₁ O) → approxClosure C ζ m₀ m c B η k y s := by
  obtain ⟨c, exists_relMatrix_constant⟩ := exists_relMatrix_constant (m := m) (m₀ := m₀) theta_values_galois_transform fr z
  refine ⟨c, fun y x' k k' _ η c₀ T c₁ s B hBProp hParam14 hDecay5 hs le hRel12 rk n0 hT hB ⟨O₁, hp₁⟩ hQ => ?_⟩
  obtain ⟨τ, -, f1, f2, hCombined3, hQSpec, -⟩ := hQ O₁ hp₁
  obtain ⟨u₁, m1⟩ := theta_values_galois_transform D C ζ z τ c₀ y hBProp.1 x' hParam14.1 n0 f1 f2
  have hyMemK : ∀ c, embed2 (C.θ 3) c₀ y c ∈ k' := fun c => le (hBProp.2.2.2 c c₀)
  have hxMemK : ∀ c, embed2 (C.θ 3) c₀ x' c ∈ k' := fun c => le (hParam14.2.2.2 c c₀)
  obtain ⟨u, u1, hUTrue⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = embed2 (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = embed2 (C.θ 3) c₀ x' c := ⟨fun j c => cond j ⟨_, hxMemK c⟩ ⟨_, hyMemK c⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, hySpec, hyData, hyEq, hyBound, -, -, hyAux⟩ := exists_slot_assignment e c₀ true (u false c₁ - u true c₁) ⟨ζ, hRel12⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => hCombined3 (by rw [← hUTrue, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, embed2 (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ∀ σ : ℂ ≃+* ℂ, (∀ c, σ (embed2 (C.θ 3) c₀ y c) = embed2 (C.θ 3) c₀ x' c) →
      ((∏ c ∈ T, u true c : k') : ℂ) = σ (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) := fun σ h => by simp [hUTrue, h]
  have p0 : ∏ c ∈ T, embed2 (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at hQSpec
  have hat : FieldInequalityAt (slotIndices e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [hySpec], Bool.forall_bool.2
    ⟨⟨hBProp.1, n0, fun c => by simp only [hyEq, u1]; rfl⟩, hParam14.1, (ConjugateThetaCoordinates.projective_theta_conj z f1 m1 c₀).1.1 n0, fun c => by simp only [hyEq, hUTrue]; rfl⟩⟩
  have his : ∀ X, Is (slotIndices e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [hyData, hyEq, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 ((p2 τ f2).symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, hyEq, hyEq]⟩, fun c => by rw [yz, hyEq, hyEq, hyBound, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (finrank ℚ k')
  obtain ⟨H, hHLower, hHUpper⟩ : ∃ H : ℝ, finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ finrank ℚ k' * (B * (η + 1)) :=
    ⟨finrank ℚ k' * ((a + 1) * (η + 1)), mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg a.cast_nonneg hDecay5]) d0, by
      have : ((m * ((C.r 3 + 6) * (a + 1)) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 hB
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) d0)
      push_cast; ring⟩
  have d1 := mul_nonneg d0 hDecay5
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, logHeight₁ (u j c) ≤ H := Bool.forall_bool.2 ⟨fun c => (hs c (.refl ℂ) k' _ (u1 c)).trans (by linarith),
    fun c => (hs c τ k' _ ((hUTrue c).trans (f2 c).symm)).trans (by linarith)⟩
  have hd : ∀ c, logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := logHeight_add_le_add (H := H) (by linarith) (u false c) (-u true c)
    rw [logHeight₁_neg, ← sub_eq_add_neg] at a
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose σ uniform_period_consequence2 g1 g2 _ un mem hMax2 using hQ
  have lt : ∀ (O : ValuationSubring ℂ) h, ∀ b ∈ k', b ∈ O → O.valuation (b - σ O h b) < 1 := fun O h b c d => by
    rw [Valuation.map_sub_swap]; exact uniform_period_consequence2 O h b (Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base _ c) d
  have hValDiffLtOne : ∀ O, s O → ∀ c, O.valuation (embed2 (C.θ 3) c₀ y c - embed2 (C.θ 3) c₀ x' c) < 1 := fun O h c =>
    g2 O h c ▸ lt O h _ (hyMemK c) (mem O h c)
  have hyMemO : ∀ O, s O → ∀ i, (y' i : ℂ) ∈ O := fun O h => by
    have hMemO := fun c => (O.valuation_le_one_iff _).1 (hValDiffLtOne O h c).le
    refine hyAux (fun x => (x : ℂ) ∈ O) (zero_mem _) (by simpa [u1, hUTrue] using hMemO c₁) (Siegel2.ValuationGaloisDescent.integers_mem_valuationSubring _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem O h c, fun c => by simpa [hUTrue] using sub_mem (mem O h c) (hMemO c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt O h _ (prod_mem fun c _ => hyMemK c) (prod_mem (t := T) fun c _ => mem O h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un O h, inv_one]
      · rw [p2 _ (g2 O h), ← sub_sub_cancel (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) (σ O h _),
          Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un O h).symm), un O h, inv_one]
    · simpa [u1, hUTrue] using div_le_one_of_le₀ (hMax2 O h c) zero_le
  refine ⟨slotIndices e c₀ true, (cond · x' y), k', ‹_›, y', le, rfl, hat, by rwa [yz], rk, ht_le_of_forall_logHeight_le (hyAux (logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((height_bound4 _ (one_mem _) one_ne_zero (isBoundedIntegral_one.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [logHeight₁_inv]; linarith [logHeight_prod_le2 (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, logHeight_div_le_add (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [logHeight₁_zero]; linarith) (·.elim)) hHUpper, fun P _ => ⟨his P, fun O h => ⟨hyMemO O h,
      by simpa [yz, u1, hUTrue] using hValDiffLtOne O h c₁⟩, fun l Y Λ lp _ threshold15 => ?_⟩⟩
  obtain ⟨M, M0, hSqLeCube, hM⟩ := exists_relMatrix_constant _ _ _ P τ u₁ hat (bounded_type_map_mono (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base _ (y' i).2) m1 l Y Λ lp.pos threshold15
  refine ⟨M, M0, hSqLeCube.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)),
    fun v isActiveSlot => (hM v isActiveSlot).imp fun v' hM O O' h _ n e' => ?_⟩
  obtain ⟨σ', hSigmaSpec, hσ'⟩ := hIndexJ k' O O' (σ O h) e'.symm (uniform_period_consequence2 O h)
  exact hM O' σ' (flattenMatrix e' n) (fun i => (e'.ge (hyMemO O h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) hSigmaSpec
    ((hσ' _ hRel12 ((g1 O h).symm ▸ hRel12)).trans (g1 O h)) fun c => by
      simp only [hyEq, u1, hUTrue, hσ' _ (hyMemK c) ((g2 O h c).symm ▸ hxMemK c), g2 O h c]

theorem _root_.MixedShimura3.R.main_of_theta (wt : MixedShimura2.Special2.WeightedTensor) (h0 : MixedShimura2.Special2.GlobalSections2) (theta_values_galois_transform : GaloisConjugationStatement) (fr : explicitStabilizerConstants) (hIndexJ : Siegel2.uniformHeightOrSubspace.CartanConjugacy) : MixedShimura3.R.ResidueSubspaceFamily true := by
  intro D C ζ z m₀
  classical
  obtain ⟨a, a0, ho, fx, hFxProp⟩ := zeta z.1
  obtain ⟨c, cl⟩ := exists_approx_closure (m₀ := m₀) theta_values_galois_transform fr hIndexJ z (Fintype.equivFin _).toEmbedding ho
  generalize Fintype.card (RefinementWitness (C.r 3) Empty) = m at cl
  obtain ⟨d, hd⟩ := Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const (m * ((C.r 3 + 6) * (a + 1)) + C.r 3 * (2 ^ C.r 3 * C.r 3) + a)
  refine ⟨m, d + c, fun y y' k _ ξ P pt hParam14 hPtProp => ?_⟩
  obtain ⟨k₁, _, le, hRel12, r⟩ := hFxProp k
  replace hd := (hd P hPtProp).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have hDecay5 := ht_nonneg13 ξ
  have key : SegmentOutputs k (approxClosure C ζ m₀ m (d + c) B (ht ξ) k y) B (ht ξ / P + B) fun O => ¬ errorSubspace C y O ∧
      MixedShimura2.Special2.isInertConjugate (MixedShimura2.Special2.coordinateRatio (C.θ 3 y)) (MixedShimura2.Special2.coordinateRatio (C.θ 3 y')) O ∧ y' ∉ orbitSet (D.level2 3) {y} := by
    refine (SegmentOutputs.of_split_by_predicate (W := approxClosure C ζ m₀ m c B (ht ξ) k y) wt (bound_of_divides_nat wt a0) (SegmentOutputs.of_finite_cover3 wt
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × Fin (C.r 3)) (fun i O => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        hPowLe14 ζ (embed2 (C.θ 3) i.1 y) (embed2 (C.θ 3) i.1 y') i.2.1 i.2.2 O) le_rfl (fun O _ b => ?_) fun i ⟨O, b⟩ => .one2 wt
      (cl y y' k k₁ _ _ _ _ _ B pt.1 hParam14 hDecay5 (heights_bounded_conj_theta h0 pt _) le hRel12 (r.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)))
        b.1 b.2.1 (by omega) ⟨O, b⟩ fun O b => b.2.2))).mono (fun s h => h.mono hDecay5 le_rfl (Nat.le_add_left _ _)) ?_ ?_
    · obtain ⟨⟨hBase, ⟨σ, uniform_period_consequence2, mv⟩, no⟩, va⟩ := b
      obtain ⟨c₀, n0, mem⟩ := chart2 C pt.1.1 O
      obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) = 1 := by
        by_contra! q
        exact hBase ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩
      have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
      obtain ⟨c₁, hMax2⟩ := Finite.exists_max fun c => O.valuation (embed2 (C.θ 3) c₀ y c - embed2 (C.θ 3) c₀ y' c)
      refine ⟨(c₀, T, c₁), n0, hT, σ, uniform_period_consequence2, fx O σ (scaleParameter va) uniform_period_consequence2, fun c => (congrFun mv (c, c₀)).symm, fun e => no ?_, un, mem, hMax2⟩
      have q : ∀ c, C.θ 3 y c / C.θ 3 y c₀ = C.θ 3 y' c / C.θ 3 y' c₀ := fun c => by
        have := hMax2 c
        rwa [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      have n1 : C.θ 3 y' c₀ ≠ 0 := fun h => one_ne_zero ((div_self n0).symm.trans ((q c₀).trans (by rw [h, div_zero])))
      obtain ⟨γ, g, h⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y pt.1.1 y' hParam14.1).1 ⟨C.θ 3 y' c₀ / C.θ 3 y c₀, div_ne_zero n1 n0,
        funext fun c => by rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, q c, div_mul_cancel₀ _ n1]⟩
      exact ⟨γ, g, y, rfl, h⟩
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, mul_one]
      omega
    · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
      have := div_nonneg hDecay5 P.cast_nonneg
      linarith
  obtain ⟨F, f1, f2, hCombined3⟩ := key
  exact ⟨F, f1, mono_of_imp_of_le2 f2 (fun O b => ⟨⟨fun q => b.1.1 q rfl, b.2.1 rfl⟩, b.2.2⟩) le_rfl, hCombined3⟩

end PureShimura2.H.U.mappedPoly
