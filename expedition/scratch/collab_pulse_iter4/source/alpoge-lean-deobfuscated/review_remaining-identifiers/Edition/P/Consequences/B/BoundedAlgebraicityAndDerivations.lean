/- Reading edition
Derives algebraicity from bounded polynomial witnesses over independent coordinates,
preserves a nonzero leading coefficient under specialization, and computes derivatives by
implicit differentiation.
-/

module
public import P.Consequences.I.IndependentSubfamiliesAndSpecialization
public import P.Consequences.I.IntermediateSpecializationField
public import P.Consequences.D.DifferentialSpecializationRing
public import P.Consequences.D.DerivationsAndTranscendenceBases
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta BoundedAlgebraicityStatement

namespace BoundedAlgebraicityStatement

theorem aeval_int_ne_zero_of_independent {β K : Type} [Field K] [CharZero K] {y : β → K} (hy : AlgebraicIndependent ℚ y)
    {f : MvPolynomial β ℤ} (hf : f ≠ 0) : aeval y f ≠ 0 := by
  intro h
  have h' : aeval y (MvPolynomial.map (algebraMap ℤ ℚ) f) = 0 := by rw [aeval_map_algebraMap]; exact h
  exact hf (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    ((hy.eq_zero_of_aeval_eq_zero _ h').trans (map_zero _).symm))

theorem is_algebraic_of_alg_of_size {β K : Type} [Field K] [CharZero K] {y : β → K} {a : K} {n : ℕ}
    (hy : AlgebraicIndependent ℚ y) (h : AlgOfSize2 n y a) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, hHNeZero10, -, hz⟩ := h
  have hnot : ¬ AlgebraicIndependent ℚ (fun o : Option β => o.elim a y) := fun hi =>
    aeval_int_ne_zero_of_independent hi hHNeZero10 hz
  rw [hy.option_iff_transcendental, Transcendental, not_not] at hnot
  exact IntermediateField.isAlgebraic_adjoin_iff.2 hnot

theorem exists_relation_leading_coeff_ne_zero {β hPoly3 E Ω : Type} [Field E] [CharZero E] [Field Ω] [CharZero Ω] [Algebra E Ω] (W : hPoly3 → Ω)
    (p : hPoly3 → E) (e : β → hPoly3) (y : β → Ω) (q : β → E) (hy : ∀ b, y b = W (e b)) (hq : ∀ b, q b = p (e b))
    (hind : AlgebraicIndependent ℚ y) {a : Ω} {n N : ℕ} (hnN : n ≤ N)
    (hSpecNonzero : ∀ h : MvPolynomial hPoly3 ℤ, Bounded2 N h → aeval W h ≠ 0 → aeval p h ≠ 0) (ha : AlgOfSize2 n y a) :
    ∃ P : Polynomial (MvPolynomial β E), P.eval₂ (aeval y).toRingHom a = 0 ∧ aeval q P.leadingCoeff ≠ 0 := by
  obtain ⟨H, hHNeZero10, hHBound, hHEval⟩ := ha
  set optionPoly := optionEquivLeft ℤ β H
  refine ⟨optionPoly.map (MvPolynomial.map (Int.castRingHom E)), (eval_map_option_equiv_left_eq_aeval H a y).trans hHEval, ?_⟩
  have hinj : Function.Injective (MvPolynomial.map (Int.castRingHom E) : MvPolynomial β ℤ →+* MvPolynomial β E) :=
    MvPolynomial.map_injective _ (Int.cast_injective)
  rw [Polynomial.leadingCoeff_map_of_injective hinj, ← algebraMap_int_eq, aeval_map_algebraMap]
  have hLeadNe : optionPoly.leadingCoeff ≠ 0 := fun h =>
    hHNeZero10 ((optionEquivLeft ℤ β).injective ((Polynomial.leadingCoeff_eq_zero.1 h).trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBoundProp, -⟩ := polynomial_bound_properties2 β hPoly3 n N 0 0
  have hb : Bounded2 n optionPoly.leadingCoeff := (hBoundProp H hHBound).2 _
  have hLeadBounded2 : Bounded2 N optionPoly.leadingCoeff := (polynomial_bound_properties2 β hPoly3 n N optionPoly.leadingCoeff 0).1 hnN hb
  obtain ⟨-, -, -, -, -, -, -, -, -, hRenameEval2, -⟩ := polynomial_bound_properties2 β hPoly3 N N optionPoly.leadingCoeff optionPoly.leadingCoeff
  have hWComp : W ∘ e = y := funext fun b => (hy b).symm
  have hpe : p ∘ e = q := funext fun b => (hq b).symm
  have h1 := hSpecNonzero (rename e optionPoly.leadingCoeff) (hRenameEval2 hLeadBounded2 e) (by
    rw [aeval_rename, hWComp]; exact aeval_int_ne_zero_of_independent hind hLeadNe)
  rwa [aeval_rename, hpe] at h1

theorem alg_of_size_sum_left {α β K : Type} [CommRing K] {y₁ : α → K} {y₂ : β → K} {a : K} {n : ℕ}
    (h : AlgOfSize2 n y₁ a) : AlgOfSize2 n (Sum.elim y₁ y₂) a := by
  obtain ⟨H, hHNeZero10, hb, hz⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hRenameEval2, -⟩ := polynomial_bound_properties2 (Option α) (Option (α ⊕ β)) n n H H
  refine ⟨rename (Option.map Sum.inl) H, fun h0 => hHNeZero10 (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h0, map_zero])), hRenameEval2 hb _, ?_⟩
  have e : (fun o : Option (α ⊕ β) => o.elim a (Sum.elim y₁ y₂)) ∘ Option.map Sum.inl =
      fun o : Option α => o.elim a y₁ := by
    funext o; cases o <;> rfl
  rw [aeval_rename, e]
  exact hz

theorem derivation_eq_neg_pderiv_div {β L : Type} [Field L] [CharZero L] [Fintype β] [DecidableEq β] (D : Derivation ℚ L L)
    (P : MvPolynomial (Option β) ℤ) (a : L) (y : β → L) (b : β) (hD : ∀ s, D (y s) = if s = b then 1 else 0)
    (hP : aeval (fun o : Option β => o.elim a y) P = 0)
    (h0 : aeval (fun o : Option β => o.elim a y) (pderiv none P) ≠ 0) :
    D a = -aeval (fun o : Option β => o.elim a y) (pderiv (some b) P) /
      aeval (fun o : Option β => o.elim a y) (pderiv none P) := by
  have h := FieldDerivations.map_aeval_of_intertwining (D.restrictScalars ℤ) (fun o : Option β => o.elim a y) P
  rw [hP, map_zero, Fintype.sum_option] at h
  simp only [Option.elim_none, Option.elim_some, Derivation.restrictScalars_apply, hD, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [eq_div_iff h0]
  linear_combination (-1 : L) * h

end BoundedAlgebraicityStatement

theorem bounded_algebraicity_result : BoundedAlgebraicityStatement := by
  intro G G' hG hGAux hL g γ ι E _ _ _ _ _ _ _ c x hcard
  classical
  obtain ⟨⟨-, -, hSizeGood, -, hQuotGood, -, hStepsGood, -⟩, -⟩ := hGAux
  obtain ⟨hlt, -, -, hGProp, -⟩ := growth_closure_properties_hold G hG
  obtain ⟨m₀, Ω, _, _, _, W', T', hgm, hIterBound, hSpecW, hBoundAux, hLogHeight, hRenameBound2⟩ :=
    hL g (γ ⊕ ι) E (Sum.elim c x) (by rw [Fintype.card_sum]; omega)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have hIterLe : ∀ k ≤ 48, G^[k] (G (m₀ + 1)) ≤ G^[50] m₀ := by
    intro k hk
    have e1 : G^[k] (G (m₀ + 1)) = G^[k + 1] (m₀ + 1) := (Function.iterate_succ_apply G k (m₀ + 1)).symm
    have e2 : G^[k + 1] (G m₀) = G^[k + 2] m₀ := (Function.iterate_succ_apply G (k + 1) m₀).symm
    rw [e1]
    calc G^[k + 1] (m₀ + 1) ≤ G^[k + 1] (G m₀) := hGProp _ _ _ _ le_rfl (hlt m₀)
      _ = G^[k + 2] m₀ := e2
      _ ≤ G^[50] m₀ := hGProp _ _ _ _ (by omega) le_rfl
  have hGLeShift : g ≤ G (m₀ + 1) := le_trans hgm (le_trans (Nat.le_succ m₀) (hlt (m₀ + 1)).le)
  obtain ⟨N, hN⟩ : ∃ N, G^[50] m₀ = N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, G (m₀ + 1) = m := ⟨_, rfl⟩
  rw [hN] at hIterBound hRenameBound2 hIterLe
  rw [hm] at hIterLe hGLeShift
  have hmN : ∀ k ≤ 48, G^[k] m ≤ N := hIterLe
  have hmm : ∀ k, m ≤ G^[k] m := fun k => hGProp 0 k m m (Nat.zero_le k) le_rfl
  have hDoubleLe : ∀ b, 2 * b ≤ G b := fun b => le_trans
    (le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega : 0 < b + 2) (by omega : 2 ≤ b + 2))) (hG.2 b)
  have hTwoG : 2 * G m ≤ N := le_trans (hDoubleLe (G m)) (hmN 2 (by omega))
  obtain ⟨U, T, hBasis, hAlgLeft, hAlgRight⟩ := exists_pair_det_eq_vanishingProduct (fun j => W' (.inl j)) (fun i => W' (.inr i))
  set v' : U ⊕ T → Ω := Sum.elim (fun u : U => W' (.inl u)) fun t : T => W' (.inr t) with hv'
  let e : U ⊕ T → γ ⊕ ι := Sum.elim (fun u => .inl u) fun t => .inr t
  have hVEq2 : ∀ s, v' s = W' (e s) := by rintro (s | s) <;> rfl
  have hIndepE : AlgebraicIndependent E v' := hBasis.extendScalars E
  have hvU : AlgebraicIndependent ℚ (fun u : U => W' (.inl u)) := hBasis.comp Sum.inl Sum.inl_injective
  have hUCard : U.card ≤ Fintype.card γ := Finset.card_le_univ U
  have hTCard2 : T.card ≤ Fintype.card ι := Finset.card_le_univ T
  have hTPrimeCard : T'.card ≤ Fintype.card γ + Fintype.card ι := by
    have := Finset.card_le_univ T'; rwa [Fintype.card_sum] at this
  let B : IndependentParameterField := { K := Ω, τ := T', y := fun t => W' t, indep := hBoundAux.1.restrictScalars (algebraMap ℚ E).injective }
  have hSizeU : ∀ j, AlgOfSize2 m (fun u : U => W' (.inl u)) (W' (.inl j)) := by
    intro j
    rw [← hm]
    refine hSizeGood B (m₀ + 1) (Option U) (fun o => o.elim (W' (.inl j)) fun u : U => W' (.inl u)) ⟨?_, ?_, ?_⟩ ?_
    · show Fintype.card T' ≤ m₀ + 1
      rw [Fintype.card_coe]; omega
    · rw [Fintype.card_option, Fintype.card_coe]; omega
    · rintro (_ | u) <;> exact alg_of_size_mono2 (Nat.le_succ _) (hLogHeight _)
    · rw [hvU.option_iff_transcendental, Transcendental, not_not]; exact hAlgLeft j
  have hSizeAll3 : ∀ i, AlgOfSize2 m v' (W' i) := by
    rintro (j | i)
    · exact alg_of_size_sum_left (hSizeU j)
    · rw [← hm]
      refine hSizeGood B (m₀ + 1) (Option (U ⊕ T)) (fun o => o.elim (W' (.inr i)) v') ⟨?_, ?_, ?_⟩ ?_
      · show Fintype.card T' ≤ m₀ + 1
        rw [Fintype.card_coe]; omega
      · rw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]; omega
      · rintro (_ | s)
        · exact alg_of_size_mono2 (Nat.le_succ _) (hLogHeight _)
        · show AlgOfSize2 (m₀ + 1) (fun t : T' => W' t) (v' s)
          rw [hVEq2]; exact alg_of_size_mono2 (Nat.le_succ _) (hLogHeight _)
      · rw [hBasis.option_iff_transcendental, Transcendental, not_not]; exact hAlgRight i
  have hinl : ∀ j, ∃ P : Polynomial (MvPolynomial U E),
      P.eval₂ (aeval fun u : U => W' (.inl u)).toRingHom (W' (.inl j)) = 0 ∧
        aeval (fun u : U => c u) P.leadingCoeff ≠ 0 := fun j =>
    exists_relation_leading_coeff_ne_zero W' (Sum.elim c x) (fun u : U => .inl u) _ _ (fun _ => rfl) (fun _ => rfl) hvU (hmN 0 (by omega))
      hRenameBound2 (hSizeU j)
  have hinr : ∀ i, ∃ P : Polynomial (MvPolynomial (U ⊕ T) E),
      P.eval₂ (aeval v').toRingHom (W' (.inr i)) = 0 ∧
        aeval (Sum.elim (fun u : U => c u) fun t : T => x t) P.leadingCoeff ≠ 0 := fun i =>
    exists_relation_leading_coeff_ne_zero W' (Sum.elim c x) e v' _ hVEq2 (by rintro (s | s) <;> rfl) hBasis (hmN 0 (by omega)) hRenameBound2 (hSizeAll3 (.inr i))
  obtain ⟨K₀, _, _, hK0Prop, hKBase, hadj, hSpec20, hK0Final⟩ := exists_intermediate_specialisation W' c x U T hIndepE hSpecW hinl hinr
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap E K₀).injective
  set w : γ ⊕ ι → K₀ := Sum.elim (fun j => algebraMap E K₀ (c j)) hK0Prop with hw
  let F := gen W'
  let W : γ ⊕ ι → F := fun i => ⟨W' i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have hAlgMapEval : ∀ f : MvPolynomial (γ ⊕ ι) ℤ, algebraMap F Ω (aeval W f) = aeval W' f := fun f =>
    (aeval_comp_ring_hom3 (algebraMap F Ω) W f).symm
  have hEvalNe : ∀ f : MvPolynomial (γ ⊕ ι) ℤ, aeval W f ≠ 0 → aeval W' f ≠ 0 := fun f hf h0 =>
    hf ((algebraMap F Ω).injective ((hAlgMapEval f).trans (h0.trans (map_zero _).symm)))
  have hgen : gen W = ⊤ := by
    have hGenMap : (gen W).map F.val = F := by
      show (IntermediateField.adjoin ℚ (Set.range W)).map F.val = IntermediateField.adjoin ℚ (Set.range W')
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    rw [← IntermediateField.comap_map F.val (gen W), hGenMap]
    exact eq_top_iff.2 fun y _ => y.2
  set v : U ⊕ T → F := Sum.elim (fun j : U => W (.inl j)) fun t : T => W (.inr t) with hvDef
  have hCompEq : algebraMap F Ω ∘ v = v' := by funext s; rcases s with s | s <;> rfl
  have hIndepQ : AlgebraicIndependent ℚ v :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ F Ω) (by
      have hc : ⇑(IsScalarTower.toAlgHom ℚ F Ω) ∘ v = v' := by
        funext s; rcases s with s | s <;> rfl
      rw [hc]; exact hBasis)
  have hIndepU2 : AlgebraicIndependent ℚ (fun u : U => W (.inl u)) := hIndepQ.comp Sum.inl Sum.inl_injective
  have hsize : ∀ i, AlgOfSize2 m v (W i) := fun i =>
    alg_of_size_of_injective_map (algebraMap F Ω) (algebraMap F Ω).injective (by rw [hCompEq]; exact hSizeAll3 i)
  have hAlgU : ∀ j, AlgOfSize2 m (fun u : U => W (.inl u)) (W (.inl j)) := fun j =>
    alg_of_size_of_injective_map (algebraMap F Ω) (algebraMap F Ω).injective (hSizeU j)
  choose D hD using fun t : T => FieldDerivations.exists_derivation_of_independent (E := ℚ) (C := F) (K := F) hIndepQ
    (Sum.elim (fun _ : U => (0 : F)) fun t' : T => if t = t' then 1 else 0)
  choose D₀ hDAux using fun t : T => FieldDerivations.exists_derivation_of_independent (E := E) (C := K₀) (K := K₀) hSpec20.1
    (fun t' : T => if t = t' then (1 : K₀) else 0)
  have hDerivZero : ∀ t j, D t (W (.inl j)) = 0 := by
    intro t j
    refine FieldDerivations.derivation_zero_of_algebraic_adjoin (D t) (S := Set.range fun u : U => W (.inl u)) ?_
      (is_algebraic_of_alg_of_size hIndepU2 (hAlgU j))
    rintro _ ⟨u, rfl⟩
    exact hD t (.inl u)
  have hspec : Specialises2 W w := by
    intro f hf
    have h1 : aeval W' (MvPolynomial.map (algebraMap ℤ E) f) = 0 := by
      rw [aeval_map_algebraMap, ← hAlgMapEval, hf, map_zero]
    have h2 := hKBase _ h1
    rwa [aeval_map_algebraMap] at h2
  obtain ⟨z, hZSpec, hZDeriv⟩ := exists_point_of_bounded W w hspec
  have hnz : ∀ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 N h → aeval W h ≠ 0 → aeval w h ≠ 0 := fun h hb hW hw0 =>
    hRenameBound2 h hb (hEvalNe h hW) (specialises_with_fixed_constants c hK0Prop x hK0Final h hw0)
  have hWInA : ∀ i, W i ∈ z.A ∧ z.val (W i) = w i := by
    intro i
    have := hZSpec (X i) 1 (by simp)
    simpa using this
  have hquot : ∀ (a : F) (p q : MvPolynomial (γ ⊕ ι) ℤ), Bounded2 N p → Bounded2 N q → aeval W q ≠ 0 →
      aeval W q * a = aeval W p → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0) := by
    intro a p q hp hq hQNeZero17 hqa
    have ha : a = aeval W p / aeval W q := by rw [eq_div_iff hQNeZero17, mul_comm]; exact hqa
    obtain ⟨hmem, hValEq14⟩ := hZSpec p q (hnz q hq hQNeZero17)
    refine ⟨by rw [ha]; exact hmem, fun ha0 => ?_⟩
    have hp0 : aeval W p ≠ 0 := fun h0 => ha0 (by rw [ha, h0, zero_div])
    rw [ha, hValEq14]
    exact div_ne_zero (hnz p hp hp0) (hnz q hq hQNeZero17)
  let B' : IndependentParameterField := { K := F, τ := U ⊕ T, y := v, indep := hIndepQ }
  have hLeadBounded2 : ∀ k ≤ 48, ∀ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 (G^[k] m) h → Bounded2 N h := fun k hk h hb =>
    (polynomial_bound_properties2 _ Unit _ _ h h).1 (hmN k hk) hb
  have hDInA : ∀ t i, D t (W i) ∈ z.A ∧ z.val (D t (W i)) = D₀ t (w i) := by
    intro t i
    obtain ⟨P, hPb, hP, h0⟩ := hStepsGood B' m (W i) (hsize i)
    let varMap : Option (U ⊕ T) → γ ⊕ ι := fun o => o.elim i e
    have hRenameEval2 : ∀ {L : Type} [CommRing L] (Z : γ ⊕ ι → L) (Q : MvPolynomial (Option (U ⊕ T)) ℤ),
        aeval Z (rename varMap Q) = aeval (fun o : Option (U ⊕ T) => o.elim (Z i) fun s => Z (e s)) Q := by
      intro L _ Z Q
      have hc : Z ∘ varMap = fun o : Option (U ⊕ T) => o.elim (Z i) fun s => Z (e s) := by
        funext o; cases o <;> rfl
      rw [aeval_rename, hc]
    have hyv : (fun o : Option (U ⊕ T) => o.elim (W i) v) = fun o => o.elim (W i) fun s => W (e s) := by
      funext o; rcases o with _ | s | s <;> rfl
    have hP' : aeval (fun o : Option (U ⊕ T) => o.elim (W i) fun s => W (e s)) P = 0 := by rw [← hyv]; exact hP
    have hPderivNoneNe : aeval (fun o : Option (U ⊕ T) => o.elim (W i) fun s => W (e s)) (pderiv none P) ≠ 0 := by
      rw [← hyv]; exact h0
    have hb2 : ∀ o, Bounded2 N (rename varMap (pderiv o P)) := by
      intro o
      obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := polynomial_bound_properties2 (Option (U ⊕ T)) (γ ⊕ ι) (G m) (G m) P P
      obtain ⟨hmono, -, -, -, -, -, -, -, -, hPderivBound, -⟩ :=
        polynomial_bound_properties2 (Option (U ⊕ T)) (γ ⊕ ι) N N (pderiv o P) (pderiv o P)
      exact hPderivBound ((polynomial_bound_properties2 (Option (U ⊕ T)) Unit (2 * G m) N (pderiv o P) 0).1 hTwoG (hpd hPb o)) varMap
    have hImplicit := derivation_eq_neg_pderiv_div (D t) P (W i) (fun s => W (e s)) (.inr t) (by
      rintro (u | t')
      · show D t (v (.inl u)) = _
        rw [hD t (.inl u)]
        simp
      · refine (hD t (.inr t')).trans ?_
        exact if_congr ⟨fun h => by rw [h], fun h => (Sum.inr_injective h).symm⟩ rfl rfl) hP' hPderivNoneNe
    have hB0 : aeval W (rename varMap (pderiv none P)) ≠ 0 := by rw [hRenameEval2]; exact hPderivNoneNe
    have hDFormula : D t (W i) = aeval W (-rename varMap (pderiv (some (.inr t)) P)) / aeval W (rename varMap (pderiv none P)) := by
      rw [hImplicit, map_neg, hRenameEval2, hRenameEval2]
    obtain ⟨hmem, hValEq14⟩ := hZSpec _ _ (hnz _ (hb2 none) hB0)
    refine ⟨by rw [hDFormula]; exact hmem, ?_⟩
    have hP0 : aeval (fun o : Option (U ⊕ T) => o.elim (w i) fun s => w (e s)) P = 0 := by
      rw [← hRenameEval2]; exact hspec _ (by rw [hRenameEval2]; exact hP')
    have hPderivNoneNeW : aeval (fun o : Option (U ⊕ T) => o.elim (w i) fun s => w (e s)) (pderiv none P) ≠ 0 := by
      rw [← hRenameEval2]; exact hnz _ (hb2 none) hB0
    have hK0 := derivation_eq_neg_pderiv_div ((D₀ t).restrictScalars ℚ) P (w i) (fun s => w (e s)) (.inr t) (by
      rintro (u | t')
      · show D₀ t (algebraMap E K₀ (c u)) = _
        rw [Derivation.map_algebraMap]
        simp
      · refine (hDAux t t').trans ?_
        exact if_congr ⟨fun h => by rw [h], fun h => (Sum.inr_injective h).symm⟩ rfl rfl) hP0 hPderivNoneNeW
    rw [hDFormula, hValEq14]
    rw [Derivation.restrictScalars_apply] at hK0
    rw [hK0, map_neg, hRenameEval2, hRenameEval2]
  refine ⟨m, F, K₀, inferInstance, inferInstance, inferInstance, inferInstance, W, U, T, hK0Prop, D, D₀, z, ?_⟩
  refine ⟨hGLeShift, ?_, hgen, hIndepQ, hsize, fun t => ⟨hDerivZero t, fun t' => hD t (.inr t')⟩, ?_, ?_, hadj, hSpec20, hK0Final,
    fun j => (hWInA (.inl j)).2, fun l => (hWInA (.inr l)).2, fun t a ha => hZDeriv (D t) ((D₀ t).restrictScalars ℚ)
      (fun i => hDInA t i) a ha, ?_⟩
  · calc G^[30] m ≤ N := hmN 30 (by omega)
      _ ≤ G' g := hIterBound
  · intro f hf
    have h1 : aeval W' (MvPolynomial.map (algebraMap ℤ E) f) = 0 := by
      rw [aeval_map_algebraMap, ← hAlgMapEval, hf, map_zero]
    have h2 := hSpecW _ h1
    rwa [aeval_map_algebraMap] at h2
  · intro h hb hW
    exact hRenameBound2 h (hLeadBounded2 30 (by omega) h hb) (hEvalNe h hW)
  · intro a ha
    obtain ⟨p, q, hp, hq, hQNeZero17, hqa⟩ := hQuotGood B' (G^[25] m) (γ ⊕ ι) W a
      ⟨by show Fintype.card (U ⊕ T) ≤ _; rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
          exact le_trans (by omega) (le_trans hGLeShift (hmm 25)),
        by rw [Fintype.card_sum]; exact le_trans (by omega) (le_trans hGLeShift (hmm 25)),
        fun l => alg_of_size_mono2 (hmm 25) (hsize l)⟩ ha (by rw [hgen]; exact IntermediateField.mem_top)
    have hIter26 : G (G^[25] m) = G^[26] m := (Function.iterate_succ_apply' G 25 m).symm
    rw [hIter26] at hp hq
    exact hquot a p q (hLeadBounded2 26 (by omega) p hp) (hLeadBounded2 26 (by omega) q hq) hQNeZero17 hqa

end ArithmeticResults.LogCotangent2
