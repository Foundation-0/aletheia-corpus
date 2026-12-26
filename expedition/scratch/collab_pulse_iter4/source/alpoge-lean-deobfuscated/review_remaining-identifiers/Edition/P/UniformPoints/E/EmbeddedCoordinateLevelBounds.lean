/- Reading edition
Combines valuation estimates and a comparison hypothesis for finite families of coordinate
vectors to bound the level by 2ᴺC + 1 + 2e.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.V.ValuationSpansAndFieldGenerators
import P.UniformPoints.V.ValuationThresholdInterpolation
set_option autoImplicit false

namespace UniformPoints2.BoxDescent.W
open IntermediateField Set UniformBounds2 ValuationSpans
open UniformPoints2.W (AdaptedChart Control)
open BoundContext (Over maxValuation2)
open Fintype (card)
open DerivationHeights.Frame2.J (map_log_jacobian_det)

theorem embedded_coordinate_level_bound (hAdaptedValuations : UniformPoints2.W.AdaptedValuationEstimates) (localJacobian : UniformBounds2.localJacobianBoundProperties) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (fix : UniformPoints2.W.integralFunctionsAlgebraic) (s e B C : ℕ)
    (tb : (fun s B : ℕ => ForAllFinGenExtensions fun k K σ _ _ _ _ _ => IsAlgClosed k → Uncountable k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → BoundedAlgebraicRelations2 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ UniformBounds2.toFamily2 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, isChartPlace k x σ O b → O.valuation φ * maxValuation2 O (U j) ^ J ≤ maxValuation2 O (U i) ^ J * ht x O ^ g) (B + s) C)
    (hIteratedImprovement : (fun s e : ℕ => UniformPoints2.W.ForAllEmbeddedDomainCoordinates s fun k K σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, AdaptedChart k x O b J → IsValuationUniformizer O π → ConductorBoundAtPowers D (l * (2 * s + 1)) O π ∨
  ∃ r ≤ e * (2 * s + 1), ((isIntegralChart k O fun a => x (J a) / x b) → r = 0) ∧ ∃ g, TaggedIndex D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ r * x b ^ (s + 4 * card σ * e) * map_log_jacobian_det D u ^ (m + 2 * e)) ≤ O.valuation g) s e)
    (emb : (fun s B : ℕ => UniformPoints2.W.ForAllEmbeddedDomainCoordinates s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, UniformBounds2.toFamily2 k U = weightedDerivationSpace D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ UniformBounds2.toFamily2 k x ^ B) (s + 4 * s * e) B)
    {N : ℕ} (hN : N = s ^ s * (s * (s * (e * (2 * s + 1))))) : UniformPoints2.W.ForAllEmbeddedDomainCoordinates s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ 2 ^ N * C + 1 + 2 * e := by
  intro k K _ _ _ _ fg σ _ _ z D coordForm cl truncatedPowerSpan ne M hM x l u x1 top scaleChain rel heightTransfer binaryEncode
  have hTorus := hIteratedImprovement k K fg σ z D coordForm cl truncatedPowerSpan ne M hM x l u x1 top scaleChain rel heightTransfer binaryEncode
  have fx := fix s k K fg σ z D coordForm cl truncatedPowerSpan ne M hM x l u x1 top scaleChain rel heightTransfer binaryEncode
  beta_reduce at hTorus fx ⊢
  have hTopLe := (card_basis_le_generator_count coordForm.tb top).trans hM
  have r' : ∀ t, s ≤ t → BoundedAlgebraicRelations2 k t x := fun t h n a y b c => (rel n a y b c).imp fun A q => ⟨q.1, q.2.1.trans h, q.2.2⟩
  have n' : ∀ t, s ≤ t → hDivLe D t x := fun t h m a => (binaryEncode m a).imp fun g q => ⟨q.1, fun O o => (q.2 O o).mono (pow_le_pow_right' (one_le_height7 x O) h)⟩
  have em := emb k K fg σ z D coordForm cl truncatedPowerSpan ne M (hM.trans le_self_add) x l u x1 top scaleChain (r' _ le_self_add)
    ⟨heightTransfer.1, heightTransfer.2.1, heightTransfer.2.2.1, fun b h => (heightTransfer.2.2.2 b h).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b le_self_add) _)⟩ (n' _ le_self_add)
  beta_reduce at em
  have t := tb k K fg σ cl truncatedPowerSpan M (hM.trans le_add_self) x x1 top (r' _ le_add_self)
  by_contra! lt
  obtain ⟨a₀, e1⟩ := id x1
  choose ψ hPsiNe2 U hU hψ using fun i : Fin (2 ^ N * C + 1) => em (i + 1 + 2 * e) (by omega) (s + 4 * card σ * e) (by gcongr)
  have : Nonempty (ValuationSubring K) := ⟨⊤⟩
  choose E hE using fun (J : σ → Fin M) i => exists_fin_range_cover_of_encard_le (hAdaptedValuations k K fg σ z D coordForm _ x top s (x ∘ J) i x1 rel (range_comp_subset_range J x)).1
  obtain ⟨f, hf⟩ := exists_order_embedding_constant_predicates (N := N) C (κ := (σ → Fin M) × σ × Fin s × Fin (e * (2 * s + 1))) (by
    have := a₀.pos
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hN]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right (by omega) hTopLe)) (Nat.mul_le_mul_right _ hTopLe))
    fun i q => HasScaledJacobianBound D x (s + 4 * card σ * e) (i + 1 + 2 * e) (ψ i) (Fin.append (fun a => ψ i * U i a) (0 : Fin s → K)) (E q.1 q.2.1 q.2.2.1) q.2.2.2
  have hV : ∀ i, Fin.append (fun a => ψ i * U i a) (0 : Fin s → K) ≠ 0 ∧ ∀ a, Fin.append (fun a => ψ i * U i a) (0 : Fin s → K) a ∈ UniformBounds2.toFamily2 k x ^ (B + s) := fun i => ⟨fun q => by
    obtain ⟨g, hgNeZero, hg⟩ := n' (s + 4 * card σ * e) le_self_add (i + 1 + 2 * e) (by omega)
    refine hgNeZero ((Submodule.span_le (p := ⊥)).2 (range_subset_iff.2 fun a => ?_) ((hU i).ge (mem_weightedDerivationSpace_iff.2 hg)))
    exact (mul_eq_zero.1 ((Fin.append_left (fun a => ψ i * U i a) (0 : Fin s → K) a).symm.trans (congrFun q _))).resolve_left (hPsiNe2 i), fun a => by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · beta_reduce
      rw [Fin.append_left]
      exact scale2 x1 B s (hψ i a)
    · beta_reduce
      rw [Fin.append_right]
      exact zero_mem _⟩
  obtain ⟨i, j, hij, g, hg⟩ := t (fun i => Fin.append (fun a => ψ (f i) * U (f i) a) 0) fun i => hV (f i)
  replace hf := hf i j
  replace hij := f.strictMono hij
  beta_reduce at hf hg
  generalize f i = i, f j = j at hf hij hg
  obtain ⟨φ, hPhiSpec, hφ⟩ := hg (l * (g + 1))
  obtain ⟨δ, hδ⟩ : ∃ δ, (j : ℕ) + 1 + 2 * e = i + 1 + 2 * e + (δ + 1) := ⟨j - i - 1, by omega⟩
  have al : ∀ a, IsAlgebraic k (φ * (ψ j / ψ i) ^ (l * (g + 1)) * u ^ ((δ + 1) * (g + 1)) * x a) := fun a => fx (2 * s + 1) _ fun O b J π go un => by
    refine (hTorus (j + 1) j.1.succ_pos (by omega) O b J π go un).imp_right fun ⟨r, rR, hrLe, g', g1, g2⟩ => ?_
    obtain ⟨pd, go⟩ := go
    have h := hφ O b pd
    obtain ⟨pdData, pdBound, t, o, d, -⟩ := pd
    obtain ⟨dimGain, -, -, up, -⟩ := hAdaptedBasisProps k K fg σ O t o d
    have a' := fun m g γ => (localJacobian k K fg σ z D coordForm O dimGain).2.1 _ o m g γ (up π un) (by rwa [Function.update_self])
    have hUpdate := (hAdaptedBasisProps k K fg σ O _ o (up π un)).2.1
    generalize Function.update t o π = v at a' hUpdate
    have hx : ∀ a, O.valuation (x a) ≤ O.valuation (x b) := fun a => (O.valuation_le_iff _ _).2 ⟨⟨_, pdBound a⟩, div_mul_cancel₀ _ pdData⟩
    have X : ht x O = O.valuation (x b) := le_antisymm (ht_le_of_forall_valuation_le (by simpa only [e1, map_one] using hx a₀) hx) (valuation_le_inv_height x O b)
    have hu := (a' _ _ _).1 (heightTransfer.2.2.1 O dimGain)
    beta_reduce at hu
    have hNeZero : map_log_jacobian_det D v ≠ 0 := fun q => by
      rw [q, map_zero, zero_pow heightTransfer.1.ne', mul_zero] at hu
      exact heightTransfer.2.1 ((Valuation.zero_iff _).1 (le_zero_iff.1 hu))
    obtain ⟨ρ, lo, hi⟩ := eq_zero_of_zsmul_eq_zero (c := s + 4 * card σ * e) (m := i + 1 + 2 * e) (m' := j + 1 + 2 * e) (p := ψ i) (p' := ψ j) (U := Fin.append (fun a => ψ i * U i a) (0 : Fin s → K))
      (U' := Fin.append (fun a => ψ j * U j a) (0 : Fin s → K)) un hUpdate
      (fun w q => by simpa only [one_mul, pow_one] using (a' 1 (map_log_jacobian_det D w) 1).1 ⟨w, q, by rw [one_mul, pow_one]⟩) X (Finset.sup_le fun a _ => by
        refine Fin.addCases (fun a => ?_) (fun a => ?_) a
        · have := (a' _ _ _).1 (mem_weightedDerivationSpace_iff.1 ((hU i).le (Submodule.subset_span (mem_range_self a))) O dimGain)
          beta_reduce at this ⊢
          rw [Fin.append_left, map_mul, map_mul, map_mul, map_pow, map_pow, ← X]
          exact mul_le_mul' le_rfl this
        · beta_reduce
          rw [Fin.append_right, Pi.zero_apply, map_zero]
          exact zero_le) r
      ⟨π, un, fun w q => le_trans (by
        have := mul_le_mul' (le_refl (O.valuation (ψ j))) (g2 w q)
        simpa only [X, map_mul, map_pow, mul_assoc] using this) (valuation_mul_le_of_mem_span (p := ψ j) (U := U j) dimGain.2
          (fun a => (congrArg _ (Fin.append_left (fun a => ψ j * U j a) (0 : Fin s → K) a).symm).trans_le (valuation_le_maxValuation O _ _)) ((hU j).ge (mem_weightedDerivationSpace_iff.2 g1)))⟩ fun ρ p => by
      rcases go with hZero | ⟨sub, o', hAdapted26⟩
      · exact absurd (p.trans_eq (hrLe hZero)) ρ.not_lt_zero
      · choose J' hIndexJ using fun a => sub (mem_range_self a)
        obtain ⟨n, q⟩ := hE J' o' (show IsValuationAdaptedBasis k O (x ∘ J') o' from (funext hIndexJ : x ∘ J' = _) ▸ hAdapted26)
        have := congrFun hf (J', o', n, ⟨ρ, p.trans_le rR⟩)
        dsimp only at this
        rw [q] at this
        exact this.mp
    rw [X] at h hu
    rw [hδ] at lo
    rw [← mul_div_mul_right (ψ j) (ψ i) (pow_ne_zero ρ un.1)]
    exact scaled_ratio_pow_mul_mem_of_valuation_bounds pdData hNeZero (mul_ne_zero (hPsiNe2 i) (pow_ne_zero ρ un.1)) (by rw [← e1]; exact pdBound a₀) (pdBound a) h lo hi hu
  have h0 := mul_ne_zero (mul_ne_zero hPhiSpec (pow_ne_zero (l * (g + 1)) (div_ne_zero (hPsiNe2 j) (hPsiNe2 i)))) (pow_ne_zero ((δ + 1) * (g + 1)) heightTransfer.2.1)
  exact coordForm.tb.1.transcendental ne.some (is_algebraic_of_scaled_generators top x1 h0 al _)

theorem embedded_level_bound_of_bounded_vector_comparison (tb : UniformPoints2.W.boundedVectorComparison) (hIteratedImprovement : UniformPoints2.W.iteratedSectionImprovement) (emb : UniformPoints2.W.boundedSectionSpan) (fix : UniformPoints2.W.integralFunctionsAlgebraic) (hAdaptedValuations : UniformPoints2.W.AdaptedValuationEstimates) (localJacobian : UniformBounds2.localJacobianBoundProperties) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) : UniformPoints2.W.uniformLevelBound := by
  obtain ⟨tbBase, tbProp, tb⟩ := tb
  obtain ⟨cG, reindexExpansion, hIteratedImprovement⟩ := hIteratedImprovement
  obtain ⟨embData, pE, emb⟩ := emb
  refine ⟨_, fun s => ?_, fun s => embedded_coordinate_level_bound hAdaptedValuations localJacobian hAdaptedBasisProps fix s _ _ _ (tb _) (hIteratedImprovement s) (emb _) rfl⟩
  have e : Control 7 10000 s (cG s) := Control.mono (reindexExpansion s)
  have a : Control 7 10010 s (s + 4 * s * cG s) := .add .pairSub (.mul (.mul .discriminant_estimates_le_bound .pairSub) e.mono)
  have b : Control 7 20020 s (embData (s + 4 * s * cG s) + s) := .add (Control.map_mem2 (pE _) a).mono .pairSub
  have c : Control 7 100020020 s (tbBase (embData (s + 4 * s * cG s) + s)) := (Control.map_mem2 (tbProp _) b).mono
  have n : Control 7 10010 s (2 ^ (s ^ s * (s * (s * (cG s * (2 * s + 1)))))) :=
    .pow .discriminant_estimates_le_bound (.mul (.pow .pairSub .pairSub) (.mul .pairSub (.mul .pairSub (.mul e.mono (.succ_of_scale_by_q (.mul .discriminant_estimates_le_bound .pairSub))))))
  exact Control.mono (j := 100020030) (.add (.succ_of_scale_by_q (.mul n.mono c.mono)) (.mul .discriminant_estimates_le_bound e.mono))

end UniformPoints2.BoxDescent.W
