/- Reading edition
Choose independent coordinates and distinguish the empty and nonempty cases. Produce a bounded integer polynomial nonzero at
the original coordinates, then bound the sum of heights at admissible number field specializations where it stays nonzero.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.B.BoundedIndependentCoordinateSelection
public import P.Consequences.P.PolynomialDetectingExceptionalTuples
public import P.Consequences.S.SpecialisedCoordinateHeightEstimate
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Consequences.H.HeightOfBoundedPolynomialRoots

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

private theorem iterate_le_of_iterated_lift {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨hGrowth9, hj⟩ := hIndexJ
  obtain ⟨-, -, -, hmono, -, -, -, -, hClosureProp, -⟩ := ArithmeticCore.V.Vojta.growth_closure_properties_hold G hGrowth9
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ jump2 G b' := hClosureProp 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

private theorem alg_of_size_of_exceptional_singleton {τ C : Type} [CommRing C] {e : ℕ} (u : τ → C) {t : C}
    (ht : Exceptional2 e fun _ : Unit => t) : AlgOfSize2 e u t := by
  obtain ⟨H, hPolyNeZero8, hPolyBound18, hHEvalZero⟩ := ht
  have hFormProp := (ArithmeticCore.V.Vojta.polynomial_bound_properties2 Unit (Option τ) e 0 H H).2.2.2.2.2.2.2.2.2.1
  refine ⟨rename (fun _ => (none : Option τ)) H, ?_, hFormProp hPolyBound18 _, ?_⟩
  · exact fun h => hPolyNeZero8 (rename_injective _ (fun _ _ _ => rfl) (h.trans (map_zero _).symm))
  · rw [aeval_rename]; exact hHEvalZero

private theorem alg_of_size_mono2 {τ C : Type} [CommRing C] {e e' : ℕ} (u : τ → C) {t : C} (he : e ≤ e')
    (ht : AlgOfSize2 e u t) : AlgOfSize2 e' u t := by
  obtain ⟨H, hPolyNeZero8, hPolyBound18, hHNe9⟩ := ht
  exact ⟨H, hPolyNeZero8, (ArithmeticCore.V.Vojta.polynomial_bound_properties2 _ τ e e' H H).1 he hPolyBound18, hHNe9⟩

private theorem exceptional_singleton_algebra_map {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {e : ℕ} {t : A}
    (ht : Exceptional2 e fun _ : Unit => t) : Exceptional2 e fun _ : Unit => algebraMap A B t := by
  obtain ⟨H, hPolyNeZero8, hPolyBound18, hHNe9⟩ := ht
  refine ⟨H, hPolyNeZero8, hPolyBound18, ?_⟩
  have : (fun _ : Unit => algebraMap A B t) = algebraMap A B ∘ fun _ : Unit => t := rfl
  rw [this, MvPolynomial.aeval_algebraMap_apply, hHNe9, map_zero]

theorem specialised_coordinate_height_bound_of_quantitative_inputs : CoordinateHeightReduction := by
  intro G G' hIndexJ hT S g θ hS C _ _ _ _ _ a N p u n o y lam w hN hg hu hProp1 hProp2 hy hProp3 W
  classical
  have hGrowth9 := hIndexJ.1
  obtain ⟨-, -, -, hmono, hGrowthMono, -⟩ := ArithmeticCore.V.Vojta.growth_closure_properties_hold G hGrowth9
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS'
  obtain ⟨-, ⟨μ, hμ0, hMuDeg, hMuBound⟩, -, hr, -, hDBound, -⟩ := hD
  have hWEq : W = CoordinateHeightReduction.coordinateGenerators θ lam y := rfl
  have hCardEq : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) =
      p * S.ω.g + N * (S.r + 1) + 1 := by
    simp [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
  have h2 : g + 2 ≤ G^[1] g := by
    have := (hGrowth9.2 g)
    have h' : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    simpa using h'.trans this
  have hSquareLe : (g + 2) * (g + 2) ≤ G^[2] g := (hGrowthMono 1 g _ _ h2 h2).2.1
  have hCubeLe : (g + 2) * (g + 2) * (g + 2) ≤ G^[3] g :=
    (hGrowthMono 2 g _ _ hSquareLe ((hmono 1 2 g g (by norm_num) le_rfl).trans' h2)).2.1
  set m₀ := G^[3] g with hm₀
  have hgm₀ : g ≤ m₀ := (hmono 0 3 g g (by norm_num) le_rfl)
  have hcard : a + Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1 ≤ m₀ := by
    rw [hCardEq]
    refine le_trans ?_ hCubeLe
    have hp : p ≤ g := by omega
    have hN' : N ≤ g := by omega
    have ha : a ≤ g := by omega
    have h1 : p * S.ω.g ≤ g * g := Nat.mul_le_mul hp hDBound
    have h3 : N * (S.r + 1) ≤ g * g := Nat.mul_le_mul hN' hr
    nlinarith
  have hW : ∀ i, AlgOfSize2 m₀ u (W i) := by
    intro i
    refine alg_of_size_mono2 u hgm₀ ?_
    rcases i with _ | i | idx34
    · exact alg_of_size_of_exceptional_singleton u (exceptional_singleton_algebra_map (B := C) ⟨μ, hμ0, hMuDeg, hMuBound⟩)
    · exact alg_of_size_of_exceptional_singleton u (exceptional_singleton_algebra_map (B := C) (hProp2 i))
    · exact hProp1 idx34
  obtain ⟨T₀, hind, hTSpec⟩ := CoordinateHeightReduction.exists_bounded_independent_subfamily hT.1 u hu W m₀ hcard hW
  have hST : ∀ {F : Type} [Field F] [NumberField F] (T : Finset (FinitePlace F)),
      0 ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
    fun T => Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
  have hdisc : ∀ (F : Type) [Field F] [NumberField F], 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    intro F _ _
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have := Int.one_le_abs (NumberField.discr_ne_zero F)
      exact_mod_cast this
    linarith [Real.log_nonneg h1]
  have hCardLe : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ m₀ := by omega
  by_cases hNonzero : T₀.Nonempty
  ·
    have hCardLeG : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ G m₀ :=
      (by omega : _ ≤ m₀).trans (hmono 0 1 m₀ m₀ (by norm_num) le_rfl)
    have hgm : g ≤ G m₀ := hgm₀.trans (hmono 0 1 m₀ m₀ (by norm_num) le_rfl)
    obtain ⟨h, hb, hHBound, hHSpec⟩ := CoordinateHeightReduction.specialised_coordinate_height_bound hGrowth9 hT S g θ hS C N p n o y lam w
      hN hProp2 hy hProp3 (G m₀) hgm hCardLeG T₀ hNonzero hind hTSpec
    have e1 : G^[90] (G m₀) = G^[94] g := by
      rw [hm₀, ← Function.iterate_succ_apply' G, ← Function.iterate_add_apply]
    have hA : G^[90] (G m₀) ≤ G' g := by rw [e1]; exact iterate_le_of_iterated_lift hIndexJ (by norm_num) le_rfl
    refine ⟨h, (ArithmeticCore.V.Vojta.polynomial_bound_properties2 _ ℤ _ _ h h).1 hA hb, hHBound, ?_⟩
    intro F _ _ x hx hxh T hTi
    have hbd' := hHSpec F x hx hxh T hTi
    have hB : G^[90] (G m₀ + finrank ℚ F) ≤ G' (g + finrank ℚ F) := by
      have h4 : G m₀ ≤ G^[4] (g + finrank ℚ F) := by
        rw [hm₀, ← Function.iterate_succ_apply' G]; exact hmono 4 4 _ _ le_rfl (by omega)
      have hd : finrank ℚ F ≤ G^[4] (g + finrank ℚ F) := hmono 0 4 _ _ (by norm_num) (Nat.le_add_left _ _)
      have h5 := (hGrowthMono 4 _ _ _ h4 hd).1
      calc G^[90] (G m₀ + finrank ℚ F) ≤ G^[90] (G^[5] (g + finrank ℚ F)) := hmono 90 90 _ _ le_rfl h5
        _ = G^[95] (g + finrank ℚ F) := (Function.iterate_add_apply G 90 5 _).symm
        _ ≤ G' (g + finrank ℚ F) := iterate_le_of_iterated_lift hIndexJ (by norm_num) le_rfl
    have h1 : ((G^[90] (G m₀) : ℕ) : ℝ) * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
        (G' g : ℝ) * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (hST T)
    have h2 : ((G^[90] (G m₀ + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
        (G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by linarith [hdisc F])
    linarith
  ·
    rw [Finset.not_nonempty_iff_eq_empty] at hNonzero
    subst hNonzero
    refine ⟨1, ?_, by simp, ?_⟩
    · have h1 := (ArithmeticCore.V.Vojta.polynomial_bound_properties2 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ (G' g) 0
        0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
      simpa using h1
    intro F _ _ x hx _ T _
    have hx1 : ∀ i, logHeight₁ (x i) ≤ 2 * ((G m₀ : ℝ) + 1) * finrank ℚ F := by
      intro i
      obtain ⟨H, hPolyNeZero8, hPolyBound18, hHNe9⟩ := hTSpec i
      have hinj : Function.Injective fun _ : Option (↥(∅ : Finset (Option ((Fin p × Fin S.ω.g) ⊕
          (Fin N × Fin (S.r + 1)))))) => () := by
        intro a b _
        rcases a with _ | ⟨t, ht⟩
        · rcases b with _ | ⟨t', ht'⟩
          · rfl
          · simp at ht'
        · simp at ht
      set μ' : MvPolynomial Unit ℤ := rename (fun _ => ()) H
      have hMuNeZero : μ' ≠ 0 := fun h0 => hPolyNeZero8 (rename_injective _ hinj (h0.trans (map_zero _).symm))
      have hMuForm : Bounded2 (G m₀) μ' := (ArithmeticCore.V.Vojta.polynomial_bound_properties2 _ Unit _ 0 H H).2.2.2.2.2.2.2.2.2.1 hPolyBound18 _
      have hMuEvalW : aeval (fun _ : Unit => W i) μ' = 0 := by
        rw [aeval_rename]
        have hCompEq : ((fun _ : Unit => W i) ∘ fun _ => ()) = fun o : Option (↥(∅ : Finset (Option
            ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))) => o.elim (W i) fun t => W t := by
          funext a
          rcases a with _ | ⟨t, ht⟩
          · rfl
          · simp at ht
        rw [hCompEq]; exact hHNe9
      have hMuEvalX : aeval (fun _ : Unit => x i) μ' = 0 := by
        have h := hx (rename (fun _ => i) μ') (by rw [aeval_rename]; exact hMuEvalW)
        rwa [aeval_rename] at h
      exact ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates.log_height_le_of_bounded_root μ' hMuNeZero hMuForm (x i) hMuEvalX
    set b := g + finrank ℚ F
    set ι₀ := Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))
    have hCardMulLe : Fintype.card ι₀ * (2 * (G m₀ + 1) * finrank ℚ F) ≤ G' b := by
      have hc : Fintype.card ι₀ ≤ G^[3] b := hCardLe.trans (hmono 3 3 _ _ le_rfl (by omega))
      have hm : m₀ ≤ G^[3] b := hmono 3 3 _ _ le_rfl (by omega)
      have hGLe : G m₀ ≤ G^[4] b := (hGrowthMono 3 b _ _ hm hm).2.2.2.2.2
      have h1 : 1 ≤ G^[4] b := (hmono 0 4 _ _ (by norm_num) le_rfl).trans' (by simp [b]; omega)
      have hd : finrank ℚ F ≤ G^[6] b := hmono 0 6 _ _ (by norm_num) (Nat.le_add_left _ _)
      have s1 := (hGrowthMono 4 b _ _ hGLe h1).1
      have s2 := (hGrowthMono 5 b _ _ s1 s1).1
      have s2' : 2 * (G m₀ + 1) ≤ G^[6] b := by rw [two_mul]; exact s2
      have hIterBound := (hGrowthMono 6 b _ _ s2' hd).2.1
      have hCardLeIter : Fintype.card ι₀ ≤ G^[7] b := hc.trans (hmono 3 7 _ _ (by norm_num) le_rfl)
      have hFinal := (hGrowthMono 7 b _ _ hCardLeIter hIterBound).2.1
      exact hFinal.trans (iterate_le_of_iterated_lift hIndexJ (by norm_num) le_rfl)
    calc _ ≤ ∑ _i : ι₀, 2 * ((G m₀ : ℝ) + 1) * finrank ℚ F := Finset.sum_le_sum fun i _ => hx1 i
      _ = ((Fintype.card ι₀ * (2 * (G m₀ + 1) * finrank ℚ F) : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; push_cast; ring
      _ ≤ (G' b : ℝ) := by exact_mod_cast hCardMulLe
      _ ≤ G' b * (1 + Real.log |(discr F : ℝ)|) := le_mul_of_one_le_right (Nat.cast_nonneg _) (hdisc F)
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (hST T))

end ArithmeticResults.LogCotangent2
