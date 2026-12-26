/- Reading edition
Combines valuation comparisons and bounded spanning families to bound the embedded
coordinate parameter by C + 1 + 2e.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.UniformPoints.V.ValuationSpansAndFieldGenerators
set_option autoImplicit false

namespace UniformPoints2.ValuationSpans
open IntermediateField Set UniformBounds2
open BoundContext (Over maxValuation2)
open Fintype (card)
open DerivationHeights.Frame2.J (map_log_jacobian_det)

theorem embedded_coordinate_bound_of_span_bounds (hChartCover : UniformPoints2.localChartsCoverPlaces) (hWronskian2 : UniformPoints2.chartWronskianProperties) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (fix : UniformPoints2.integralFunctionsAlgebraic) (s e B C : ℕ)
    (tb : (fun s B : ℕ => ForAllFinGenExtensions fun k K σ _ _ _ _ _ => IsAlgClosed k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → BoundedAlgebraicRelations2 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ UniformBounds2.toFamily2 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, isChartPlace k x σ O b → O.valuation φ * maxValuation2 O (U j) ^ J ≤ maxValuation2 O (U i) ^ J * ht x O ^ g) (B + s) C)
    (hIteratedImprovement : (fun s e : ℕ => ForAllEmbeddedDomainCoordinates s fun k _ σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, isChartPlace k x σ O b → (isIntegralChart k O fun a => x (J a) / x b) → IsValuationUniformizer O π → ConductorBoundAtPowers D (l * (2 * s + 1)) O π ∨
  ∃ g, TaggedIndex D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧ O.valuation (x b ^ (s + 4 * card σ * e) * (map_log_jacobian_det D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g) s e)
    (emb : (fun s B : ℕ => ForAllEmbeddedDomainCoordinates s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, UniformBounds2.toFamily2 k U = weightedDerivationSpace D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ UniformBounds2.toFamily2 k x ^ B) (s + 4 * s * e) B) :
    ForAllEmbeddedDomainCoordinates s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ C + 1 + 2 * e := by
  intro k K _ _ _ _ fg σ _ _ z D coordForm cl ne M hM x l u x1 top scaleChain rel hTransfer binaryEncode
  have hConjugate := hIteratedImprovement k K fg σ z D coordForm cl ne M hM x l u x1 top scaleChain rel hTransfer binaryEncode
  have fx := fix s k K fg σ z D coordForm cl ne M hM x l u x1 top scaleChain rel hTransfer binaryEncode
  beta_reduce at hConjugate fx ⊢
  have hTopLe := (card_basis_le_generator_count coordForm.tb top).trans hM
  have r' : ∀ t, s ≤ t → BoundedAlgebraicRelations2 k t x := fun t h n a y b c => (rel n a y b c).imp fun A q => ⟨q.1, q.2.1.trans h, q.2.2⟩
  have n' : ∀ t, s ≤ t → hDivLe D t x := fun t h m a => (binaryEncode m a).imp fun g q => ⟨q.1, fun O o => (q.2 O o).mono (pow_le_pow_right' (one_le_height7 x O) h)⟩
  have em := emb k K fg σ z D coordForm cl ne M (hM.trans le_self_add) x l u x1 top scaleChain (r' _ le_self_add)
    ⟨hTransfer.1, hTransfer.2.1, hTransfer.2.2.1, fun b h => (hTransfer.2.2.2 b h).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b le_self_add) _)⟩ (n' _ le_self_add)
  beta_reduce at em
  have t := tb k K fg σ cl M (hM.trans le_add_self) x x1 top (r' _ le_add_self)
  by_contra! lt
  choose ψ hPsiNe2 U hU hψ using fun i : Fin (C + 1) => em (i + 1 + 2 * e) (by omega) (s + 4 * card σ * e) (by gcongr)
  obtain ⟨i, j, hIJ, g, hg⟩ := t (fun i => Fin.append (fun a => ψ i * U i a) 0) fun i => ⟨fun q => by
    obtain ⟨g, hGBound, hg⟩ := n' (s + 4 * card σ * e) le_self_add (i + 1 + 2 * e) (by omega)
    refine hGBound ((Submodule.span_le (p := ⊥)).2 (range_subset_iff.2 fun a => ?_) ((hU i).ge (mem_weightedDerivationSpace_iff.2 hg)))
    exact (mul_eq_zero.1 ((Fin.append_left (fun a => ψ i * U i a) (0 : Fin s → K) a).symm.trans (congrFun q _))).resolve_left (hPsiNe2 i), fun a => by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · beta_reduce
      rw [Fin.append_left]
      exact scale2 x1 B s (hψ i a)
    · beta_reduce
      rw [Fin.append_right]
      exact zero_mem _⟩
  obtain ⟨φ, hPhiSpec, hφ⟩ := hg (l * (g + 1))
  obtain ⟨δ, hδ⟩ : ∃ δ, (j : ℕ) + 1 + 2 * e = i + 1 + 2 * e + (δ + 1) := ⟨j - i - 1, by omega⟩
  obtain ⟨a₀, e1⟩ := id x1
  have al : ∀ a, IsAlgebraic k (φ * (ψ j / ψ i) ^ (l * (g + 1)) * u ^ ((δ + 1) * (g + 1)) * x a) := fun a => fx (2 * s + 1) _ fun O b π pd un => by
    obtain ⟨J, hJSpec⟩ := (hChartCover k K fg σ z D coordForm _ x top cl x1 scaleChain).1 O b pd
    refine (hConjugate (j + 1) j.1.succ_pos (by omega) O b J π pd hJSpec un).imp_right fun ⟨g', g1, g2⟩ => ?_
    have h := hφ O b pd
    obtain ⟨hPdHead, hPdNext, t, o, d, -⟩ := pd
    have hDimGain := (hAdaptedBasisProps k K fg σ O t o d).1
    obtain ⟨hRelSpec, a', -⟩ := hWronskian2 k K fg σ z D coordForm O _ hDimGain.2 hJSpec
    have hx : ∀ a, O.valuation (x a) ≤ O.valuation (x b) := fun a => (O.valuation_le_iff _ _).2 ⟨⟨_, hPdNext a⟩, div_mul_cancel₀ _ hPdHead⟩
    have X : ht x O = O.valuation (x b) := le_antisymm (ht_le_of_forall_valuation_le (by simpa only [e1, map_one] using hx a₀) hx) (valuation_le_inv_height x O b)
    have hu := (a' _ _ _).1 (hTransfer.2.2.1 O hDimGain)
    beta_reduce at hu
    rw [X] at h hu
    rw [hδ] at g2
    refine scaled_ratio_pow_mul_mem_of_valuation_bounds (c := s + 4 * card σ * e) (m := i + 1 + 2 * e) hPdHead hRelSpec (hPsiNe2 i) (by rw [← e1]; exact hPdNext a₀) (hPdNext a) h (le_trans (by rw [map_mul, map_mul _ (ψ j)]; exact mul_le_mul' le_rfl g2)
      (valuation_mul_le_of_mem_span (p := ψ j) (U := U j) hDimGain.2 (fun a => ?_) ((hU j).ge (mem_weightedDerivationSpace_iff.2 g1)))) (Finset.sup_le fun a _ => ?_) hu
    · exact (congrArg _ (Fin.append_left (fun a => ψ j * U j a) (0 : Fin s → K) a).symm).trans_le (valuation_le_maxValuation O _ _)
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · have := (a' _ _ _).1 (mem_weightedDerivationSpace_iff.1 ((hU i).le (Submodule.subset_span (mem_range_self a))) O hDimGain)
        beta_reduce at this ⊢
        rw [Fin.append_left, map_mul, map_mul, map_mul, map_pow, map_pow, ← X]
        exact mul_le_mul' le_rfl this
      · beta_reduce
        rw [Fin.append_right, Pi.zero_apply, map_zero]
        exact zero_le
  have h0 := mul_ne_zero (mul_ne_zero hPhiSpec (pow_ne_zero (l * (g + 1)) (div_ne_zero (hPsiNe2 j) (hPsiNe2 i)))) (pow_ne_zero ((δ + 1) * (g + 1)) hTransfer.2.1)
  exact coordForm.tb.1.transcendental ne.some (is_algebraic_of_scaled_generators top x1 h0 al _)

theorem embedded_coordinate_length_bound_of_local_charts (hChartCover : UniformPoints2.localChartsCoverPlaces) (hWronskian2 : UniformPoints2.chartWronskianProperties) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hComputable22 : SmoothHypersurfaces2.Vojta.ArithmeticComputability2) : UniformPoints2.levelBoundFromInputs := by
  rintro ⟨hCard, hScalarPullback, tb⟩ ⟨cG, hReindex, hIteratedImprovement⟩ ⟨hFlipTheta, pE, emb⟩ fix
  have ad := fun f g a b => ((hComputable22 f g).2 a b).1
  have mu := fun f g a b => ((hComputable22 f g).2 a b).2.1
  have i0 : Computable fun s : ℕ => s := Computable.id
  exact ⟨_, ad _ _ (ad _ _ (hScalarPullback.comp (ad _ _ (pE.comp (ad _ _ i0 (mu _ _ (mu _ _ (.const 4) i0) hReindex))) i0)) (.const 1)) (mu _ _ (.const 2) hReindex),
    fun s => embedded_coordinate_bound_of_span_bounds hChartCover hWronskian2 hAdaptedBasisProps fix s _ _ _ (tb _) (hIteratedImprovement s) (emb _)⟩

end UniformPoints2.ValuationSpans
