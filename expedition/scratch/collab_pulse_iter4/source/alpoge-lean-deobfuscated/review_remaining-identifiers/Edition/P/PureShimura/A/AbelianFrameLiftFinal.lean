/- Reading edition
Derives the bounded abelian frame lift from finite fiber, central idempotent, local chart
retraction, field degree and field enlargement inputs.
-/

import P.PureShimura.B.BoundedAbelianFrameLiftAssembly
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.AbelianFrameLift
open Matrix Finset NumberField IntermediateField Polynomial LevelBoundAlgebraic LiftedCellExistence HeightsFromUniform CayleyChart
open Module (finrank)
open E (ComplexSubfield)
open GeometricPointStabilizers (AllIntegral)
open SubdataAndModularForms (hMem8)
set_option maxHeartbeats 800000 in
theorem boundedAbelianFrameLift_holds [PureShimuraBounds2.T.Sc] [PureShimuraBounds2.T.HasSizeBound Datum2] [hzPrimeBound] (hLiftStep3 : PureShimura2.PadicLevelBounds.T.BoundedDenominatorStatement) (main_assembly7 : PureShimura2.PadicLevelBounds.T.centralIdempotentDataStatement) (psi : PureShimura2.PadicLevelBounds.T.RetractionForLocalCharts) (hqMem3 : PureShimura2.PadicLevelBounds.T.FieldDegreeStatement) (evalRight : PureShimura2.PadicLevelBounds.T.FieldEnlargementBound) (pl : BoundedSplitPrimeForPairs) : PureShimura2.PadicLevelBounds.T.boundedAbelianFrameLift := by
  intro D D' hDCondition
  obtain ⟨c₁, hLiftStep3⟩ := hLiftStep3 D hDCondition
  obtain ⟨c₂, main_assembly7⟩ := main_assembly7 D
  obtain ⟨c₃, H₀, F₀, g₀, f₀, t₀, psi⟩ := psi D D'
  have i₀ := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le g₀.1
  have i₁ := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le boundedRepresentation_gaussian.1
  obtain ⟨c₄, hqMem3⟩ := hqMem3
  obtain ⟨d, hd⟩ : ∃ d, d = (D.n + 1) ^ D.n := ⟨_, rfl⟩
  have hBoundD4 := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le hd.le
  obtain ⟨d', hd'⟩ : ∃ x, x = d * finrank ℚ ℚ⟮Complex.I⟯ * finrank ℚ F₀ := ⟨_, rfl⟩
  have hBoundDPrime := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le hd'.le
  refine ⟨D.n + D'.n + 2 + d' * d + d' * c₄, fun c hc f => ?_⟩
  obtain ⟨H', F', g', f', hf, t', hqMem3⟩ := hqMem3 f
  have i₂ := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le g'.1
  have := adjoin.finiteDimensional (K := ℚ) isIntegral_I.tower_top
  obtain ⟨H, hHLe, -, hH⟩ : ∃ H, H ≤ 5 * (H₀ * H' + (H₀ + H')) + (5 + (H₀ * H' + (H₀ + H'))) ∧ BoundedRepresentation H _ :=
    ⟨_, le_rfl, boundedRepresentation_gaussian.sup2 (g₀.sup2 g')⟩
  replace hHLe := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le hHLe
  obtain ⟨degreeBound, evalRight⟩ := evalRight (d' * finrank ℚ F')
  obtain ⟨k, hk⟩ : ∃ x, x = (2 * c).factorial * (killingMatrix2 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  have hKBound := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le hk.le
  obtain ⟨k', hk'⟩ : ∃ x, x = (2 * c).factorial * (killingMatrix2 D'.L ℤ).det.natAbs := ⟨_, rfl⟩
  have hBoundKPrime := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le hk'.le
  obtain ⟨a₁, h₁⟩ : ∃ x, x = (c₁ + (H + 2) + 1) * degreeBound := ⟨_, rfl⟩
  have hBoundA1 := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le h₁.le
  obtain ⟨a₂, h₂⟩ : ∃ x, x = c₁ + (c₁ + 1 + 1) * c₂ + (c₃ + 3) + k + k' + 5 + (a₁ + a₁ + 1) := ⟨_, rfl⟩
  have hBoundA2 := PureShimuraBounds2.T.FieldInequalityAt.bound_of_le h₂.le
  refine ⟨(d' + 1) * finrank ℚ F', a₂ * 11, fun P => ?_⟩
  by_cases hP : P.natDegree ≤ D.n
  swap
  · exact ⟨F', ⟨⟩, Nat.le_mul_of_pos_left _ d'.succ_pos, hf, fun y U t E x 𝔱 δ e h =>
      let ⟨_, _, _, _, o, _⟩ := hLiftStep3 y U t E x 𝔱 δ h; (hP (e ▸ o)).elim⟩
  obtain ⟨hPolynomialCondition, hRootSetBound⟩ := rkRoot hP
  obtain ⟨L, hL⟩ : ∃ L : ComplexSubfield, L = adjoin ℚ (P.rootSet ℂ) ⊔ ℚ⟮Complex.I⟯ ⊔ F₀ := ⟨_, rfl⟩
  have fL : FiniteDimensional ℚ L := hL ▸ inferInstance
  have hFinrankLLe : finrank ℚ L ≤ d' := hL ▸ hd' ▸ (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ ((finrank_sup_le _ _).trans
    (Nat.mul_le_mul_right _ (hd ▸ hRootSetBound))))
  have fr : FiniteDimensional ℚ ↥(L ⊓ withTensor) := .of_injective (inclusion inf_le_left).toLinearMap (inclusion_injective inf_le_left)
  have hFinrankSupLe := (finrank_sup_le L F').trans (Nat.mul_le_mul_right _ hFinrankLLe)
  have hInfSupLeSup : L ⊓ withTensor ⊔ F' ≤ L ⊔ F' := sup_le_sup_right inf_le_left _
  have hInfSupNumberField : NumberField ↥(L ⊓ withTensor ⊔ F') := ⟨⟩
  have hSupNumberField : NumberField ↥(L ⊔ F') := ⟨⟩
  have hNestedSupNumberField : NumberField ↥(L ⊔ (L ⊓ withTensor ⊔ F')) := ⟨⟩
  refine ⟨L ⊓ withTensor ⊔ F', hInfSupNumberField, ((finrank_le_of_le_right hInfSupLeSup).trans hFinrankSupLe).trans (Nat.mul_le_mul_right _ d'.le_succ),
    hf.trans (finrank_le_of_le_right le_sup_right), fun y U t E x 𝔱 δ hDeltaCondition tr => ?_⟩
  subst hDeltaCondition
  obtain ⟨R, q₁, b₁, hRCondition, -, hχ⟩ := hLiftStep3 y U t E x 𝔱 δ tr
  have hAdjoinRootsLeL : adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ≤ L := hL ▸ le_sup_left.trans le_sup_left
  have hDiscrBound : ∀ (K : ComplexSubfield) [NumberField K], K ≤ L ⊔ F' → (discr K).natAbs ≤ (E + 2) ^ a₁ := fun K _ l =>
    (evalRight _ K {z ∈ L ⊔ F' | IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ (q₁ + H : ℕ)} _ hFinrankSupLe (le_antisymm (by
      have e : L ⊔ F' = adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ⊔ (ℚ⟮Complex.I⟯ ⊔ (F₀ ⊔ F')) := by rw [hL, sup_assoc, sup_assoc]
      refine e.trans_le (sup_le (adjoin_le_iff.2 fun χ m => ?_) (hH.trans (adjoin.mono _ _ _ fun z m =>
        ⟨(le_sup_right.trans e.ge) m.1, m.2.1, fun σ => (m.2.2 σ).trans (Nat.cast_le.2 (by omega))⟩)))
      rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hRCondition.pt.2.1.ne') χ]
      refine mul_mem (inv_mem (_root_.natCast_mem _ _)) (subset_adjoin _ _ ⟨mul_mem (_root_.natCast_mem _ _) ((hAdjoinRootsLeL.trans le_sup_left)
        (subset_adjoin _ _ m)), (hχ χ m).1, fun σ => ?_⟩)
      rw [map_mul, map_natCast, norm_mul, (hχ (σ χ) (rootSet_mapsTo σ.toRingHom.toRatAlgHom m)).2, mul_one, Complex.norm_natCast]
      exact Nat.cast_le.2 (by omega)) (adjoin_le_iff.2 fun z m => m.1)) l fun z m => m.2).trans
        (h₁ ▸ pow_le_pow_mul3 ((add_assoc q₁ H 2).trans_le (add_le_pow_succ3 (W := E + 2) (by omega) b₁ (abs_le_bound (by omega) (H + 2)))) _)
  refine ⟨(hDiscrBound _ hInfSupLeSup).trans (Nat.pow_le_pow_right (by omega) (by omega)), fun y' U' B β e e' ψ p p' x' tPrime δ' N gp ex ⟨M', m', hMPrimeCastLe⟩
    slotDegree pp hMulEq6 finiteness_branch_of_auxiliary_results ⟨g, g1, hStepAux5, j, inducedMap⟩ hDeltaBound24 ⟨g', hMulLog, hGammaZero2, j', hClass⟩ ir hN => ?_⟩
  obtain ⟨R', q₂, b₂, hRPrimeCondition, hRPrimeRelation, -⟩ := hLiftStep3 y U t E x' tPrime δ' hDeltaBound24
  obtain ⟨sl, eL, hSLCondition, ε, μ, w, q₃, b₃, hSLBound⟩ := main_assembly7 y U t B E q₁ e x 𝔱 δ R _ gp slotDegree.fac.1 tr hRCondition
  obtain ⟨sl', -, -, _, _, _, _, -, hSLPrimeBound⟩ := main_assembly7 y U t B E q₂ e x' tPrime δ' R' _ gp slotDegree.fac.1 hDeltaBound24 hRPrimeCondition
  obtain ⟨M, m, hMCastLe⟩ := gp.map9.2
  obtain ⟨hPermutation, hPsiRelation, hPsiSpec⟩ := psi y y' U U' β e e' ψ M M' gp.map9.1.1 ex.1 slotDegree hMCastLe hMPrimeCastLe
  obtain ⟨c0, hCoordBound, hCoordSpec⟩ := hPsiSpec _ R sl
  obtain ⟨l, hl⟩ : ∃ l, l = [q₁, q₂, q₃, c₃ * M ^ 2, c₃ * M' ^ 2 * g, c₃ * M' ^ 2 * g', k, k', 5, p * p',
    (discr ↥(L ⊓ withTensor ⊔ F')).natAbs + (discr ↥(L ⊔ (L ⊓ withTensor ⊔ F'))).natAbs] := ⟨_, rfl⟩
  have hFactDetPos : ∀ D : Datum2, 0 < (2 * c).factorial * (killingMatrix2 D.L ℤ).det.natAbs := fun D => mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2
    fun z => PureShimura2.L.killing_det_ne_zero (R := ℚ) D.mem (by rw [← CellAssignment.killingMatrix_map (Int.castRingHom ℚ), ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero]))
  have q0 : 0 < l.prod := List.prod_pos (by
    have := hMCastLe.1
    have := hMPrimeCastLe.1
    simp only [hl, List.forall_mem_cons]
    exact ⟨hRCondition.pt.2.1, hRPrimeCondition.pt.2.1, hSLBound.ww.2.2.2.1, by positivity, by positivity, by positivity, hk ▸ hFactDetPos D, hk' ▸ hFactDetPos D', by omega,
      mul_pos pp.pos hMulEq6.pos, Nat.add_pos_left (Int.natAbs_pos.2 (discr_ne_zero _)) _, by simp⟩)
  have hDvdProd : ∀ a ∈ l, a ∣ l.prod := fun a => List.dvd_prod
  generalize hq : l.prod = q at q0 hDvdProd
  simp only [hl, List.forall_mem_cons] at hDvdProd
  obtain ⟨v1, v2, v3, hInitialBound, hValBound, v6, hCountBound, hAux, hAuxPrime, v10, jointHeightCoords, -⟩ := hDvdProd
  have hLieStructure : Lie.IsSpecialPoint L := hL ▸ specialPoint_sup (specialPoint_sup_gaussian hRCondition.pt.2.2) ⟨f₀, t₀⟩
  have eK : entriesInField (L ⊓ withTensor) e := fun a b => ⟨hAdjoinRootsLeL (eL a b), congrFun₂ hSLCondition a b⟩
  have iK : ∀ {a b : Type} (A : Matrix a b ℂ), (∀ σ : ℂ ≃+* ℂ, IsRelated2 F₀ σ (.refl ℂ) → e.map σ = e → A.map σ = A) →
      entriesInField (L ⊓ (L ⊓ withTensor ⊔ F')) A := fun A h a b => (le_inf inf_le_left le_sup_left : L ⊓ withTensor ≤ L ⊓ (L ⊓ withTensor ⊔ F')) (hPartitionFixed fun σ hSigmaFix => congrFun₂ (h σ (fun z o => hSigmaFix z
    ⟨(hL ▸ le_sup_right : F₀ ≤ L) o, (t₀ z o σ).2⟩) (ext fun a b => hSigmaFix _ (eK a b))) a b)
  have hEpsMulMap : ∀ σ : ℂ ≃+* ℂ, e.map σ = e → ε * ε.map σ = ε := fun σ o => by
    obtain ⟨z, hz⟩ := hSLBound.fa.2.2.2 _ (CellAssignment.lie_center_map_aut σ hSLBound.fa.2.2.1)
    have := congrArg (· * e) hz
    simp only [mul_assoc, smul_mul_assoc, show ε.map σ * e = e by rw [← o, ← Matrix.map_mul, hSLBound.fa.2.1], hSLBound.fa.2.1] at this
    rw [hz, ← smul_left_injective ℂ (fun z => hSLBound.mu.2.2.2.1 (by rw [z, zero_mulVec])) ((one_smul _ _).trans this), one_smul]
  have pi : ∀ (T : Submodule ℂ _) (R : RootDecomposition D.L T) i, R.π i * R.π i = R.π i := fun T R i => CellAssignment.ext_of_mulVec2 fun y => by
    obtain ⟨s, o⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
    rw [← mulVec_mulVec, ← o, mulVec_smul, (R.consequence_of_common_and_shared i).2.1]
  refine ⟨q, hq ▸ (List.prod_le_pow_card l ((B + E + p + p' + 2) ^ a₂) ?_).trans_eq (by rw [hl, pow_mul]; rfl),
    ⟨⟨δ, δ', R, R', L, _, ε, μ, w, (3 + 4 * Complex.I) / 5, ⟨hDCondition, gp.map9.1.1, slotDegree, pp, hMulEq6, finiteness_branch_of_auxiliary_results, v10, ir, hN⟩,
    ⟨⟨⟨hRCondition.pt.1, q0, hLieStructure⟩, fun i => let ⟨a, b, c, d, e⟩ := hRCondition.pr i; ⟨a, of_dvd7 b v1, fun x y => hAdjoinRootsLeL (c x y), fun x => hAdjoinRootsLeL (d x), e⟩,
      fun c a m z => ⟨(hRCondition.inducedMap c a m z).1, fun j => hAdjoinRootsLeL ((hRCondition.inducedMap c a m z).2 j)⟩⟩, ⟨⟨hRPrimeCondition.pt.1, q0, hRPrimeCondition.pt.2.2⟩, fun i =>
      ⟨(hRPrimeCondition.pr i).1, of_dvd7 (hRPrimeCondition.pr i).2.1 v2, (hRPrimeCondition.pr i).2.2⟩, hRPrimeCondition.inducedMap⟩, (finrank_sup_le _ _).trans
        ((Nat.mul_le_mul hFinrankLLe (hd ▸ (rkRoot hRPrimeRelation).2)).trans (by omega))⟩,
    ⟨⟨hSLBound.fa, hSLBound.mu, let ⟨a, b, c, _, e, f, g⟩ := hSLBound.ww; ⟨a, b, c, q0, of_dvd7 e v3, of_dvd7 f v3, g⟩⟩, hSLPrimeBound.mu.2.2.2.2.2, hPermutation, sl, sl',
      of_dvd7 hCoordBound hInitialBound⟩, fun v o => ?_, ⟨⟨inferInstance, fun z m σ => ⟨sup_stable_of_stable (L := L ⊓ withTensor) (σ := σ) (fun z m => ⟨(hLieStructure.2.2 σ z m.1).1,
        (hLieStructure.2.2 σ z m.1).2.symm.trans (congrArg σ m.2)⟩) (fun z m => (t' z m σ).1) z m,
      sup_le (c := withTensor) inf_le_right (fun z m => (t' z m σ).2) m⟩⟩, fun z m o => (le_sup_left : L ⊓ withTensor ≤ _) ⟨m, o⟩, iK e fun _ _ => id,
      iK ε fun σ _ o => ?_, iK ψ hPsiRelation, fun l v => ?_, hInfSupNumberField, hNestedSupNumberField, Nat.le_of_dvd q0 jointHeightCoords⟩, ?_, by
        simp only [star_div₀, star_add, star_mul', star_ofNat, Complex.star_def, Complex.conj_I]
        linear_combination (-16 / 25) * Complex.I_mul_I, ?_, fun _ o _ => pythagorean_root_not_torsion o⟩⟩⟩
  · obtain ⟨W, hW⟩ : ∃ W, W = B + E + p + p' + 2 := ⟨_, rfl⟩
    have hPowDiv2 : 2 ≤ W := by omega
    have up : ∀ {x a}, x ≤ W ^ a → a ≤ a₂ → x ≤ W ^ a₂ := fun h o => h.trans (Nat.pow_le_pow_right (by omega) o)
    have hPowMono : ∀ {x a}, x ≤ (E + 2) ^ a → x ≤ W ^ a := fun h => h.trans (Nat.pow_le_pow_left (by omega) _)
    have hCubicBound : ∀ {x y}, x ≤ W → y ≤ W → c₃ * x ^ 2 * y ≤ W ^ a₂ := fun h o => up (a := c₃ + 2 + 1) (by
      rw [pow_succ W, pow_add W]; exact Nat.mul_le_mul (Nat.mul_le_mul (abs_le_bound hPowDiv2 _) (Nat.pow_le_pow_left h 2)) o) (by omega)
    simp only [hl, List.forall_mem_cons, ← hW]
    exact ⟨up (hPowMono b₁) (by omega), up (hPowMono b₂) (by omega), up (b₃.trans (pow_le_pow_mul3 ((by omega : B + q₁ + 2 ≤ q₁ + W).trans
      (add_le_pow_succ3 hPowDiv2 (hPowMono b₁) (pow_one W).ge)) _)) (by omega), mul_one (c₃ * _) ▸ hCubicBound (by omega) (by omega), hCubicBound (by omega) (by omega),
      hCubicBound (by omega) (by omega), up (abs_le_bound hPowDiv2 _) (by omega), up (abs_le_bound hPowDiv2 _) (by omega), up (abs_le_bound hPowDiv2 _) (by omega),
      up (a := 2) ((Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq W).symm) (by omega), up (add_le_pow_succ3 hPowDiv2 (hPowMono (hDiscrBound _ hInfSupLeSup))
        (hPowMono (hDiscrBound _ (sup_le le_sup_left hInfSupLeSup)))) (by omega), by simp⟩
  · have n1 : ∀ a : ℕ, v.ν a ≤ 1 := fun a => (pl 2).2.1 v _ (isIntegral_natCast a)
    replace o : v.ν p * v.ν p' = 1 := (map_mul _ _ _).symm.trans o
    exact ⟨⟨killing_level_bound pl v D q0 (by omega) (hk ▸ hCountBound), killing_level_bound pl v D' q0 (by omega) (hk' ▸ hAux)⟩, ⟨hPermutation, sl, sl'⟩,
      bounded_map_of_denominator v pl q0 (.refl ℂ) (of_dvd7 hCoordBound hInitialBound), bounded_map_of_denominator v pl q0 (.refl ℂ) (of_dvd7 hCoordSpec ((dvd_mul_right _ _).trans hValBound)),
      fun i => bounded_map_of_denominator v pl q0 (.refl ℂ) (of_dvd7 (hRCondition.pr i).2.1 v1), fun i => bounded_map_of_denominator v pl q0 (.refl ℂ) (of_dvd7 (hRPrimeCondition.pr i).2.1 v2),
      fun i => valuation_bound_proj_mulVec pl v q0 hValBound ((n1 p).antisymm (o.ge.trans (mul_le_of_le_one_right (v.ν.nonneg _) (n1 p')))) hPermutation.2.1.1 hPermutation.2.2.2.1 hCoordSpec
        (inducedMap _ (hRCondition.pr i).1 (pi _ R i)), fun i => valuation_bound_proj_mulVec pl v q0 v6 ((n1 p').antisymm (o.ge.trans (mul_le_of_le_one_left (v.ν.nonneg _)
          (n1 p)))) hPermutation.2.1.1 hPermutation.2.2.2.1 hCoordSpec (hClass _ (hRPrimeCondition.pr i).1 (pi _ R' i))⟩
  · have := congrArg (·.map σ) (hEpsMulMap σ.symm (ext fun a b => σ.symm_apply_eq.2 (congrFun₂ o a b).symm))
    simp only [Matrix.map_mul, Matrix.map_map, show ⇑σ ∘ ⇑σ.symm = id from funext σ.apply_symm_apply, Matrix.map_id] at this
    rw [← this, AdelicCongruence.center_elements_commute D.mem (CellAssignment.lie_center_map_aut σ hSLBound.fa.2.2.1) hSLBound.fa.2.2.1, hEpsMulMap σ o]
  · obtain ⟨s, s1, s2⟩ := exists_small_set_of_agreeing_auts L
    obtain ⟨s', s1', s2'⟩ := hqMem3 l v
    classical
    refine ⟨(s ×ˢ s').image fun a => Classical.epsilon fun σ => IsRelated2 L σ a.1 ∧ IsRelated2 F' σ a.2, card_image_le.trans ((card_product _ _).trans_le
      ((Nat.mul_le_mul (s1.trans hFinrankLLe) s1').trans (by omega))), fun σ hSigma => ?_⟩
    obtain ⟨τ, m, a⟩ := s2 σ
    obtain ⟨τ', m', a'⟩ := s2' σ hSigma
    have := Classical.epsilon_spec (p := fun σ => IsRelated2 L σ τ ∧ IsRelated2 F' σ τ') ⟨σ, a, a'⟩
    exact ⟨_, mem_image_of_mem _ (mk_mem_product m m'), charactersAgreeOn_sup (fun z o => (a z o.1).trans (this.1 z o.1).symm)
      fun z o => (a' z o).trans (this.2 z o).symm⟩
  · exact div_mem (add_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) ((hL ▸ le_sup_right.trans le_sup_left : _ ≤ L)
      (mem_adjoin_simple_self _ _)))) (ofNat_mem _ _)
  · obtain ⟨z, rfl⟩ := hAuxPrime
    convert (isIntegral_natCast z).mul ((isIntegral_natCast 3).add ((isIntegral_natCast 4).mul isIntegral_I)) using 1
    push_cast; ring
end PureShimura2.PadicLevelBounds.AbelianFrameLift
