/- Reading edition
Dropping the empty summand from the coefficient variables commutes with
evaluation. The proof uses this identity and closure of intermediate fields
under polynomial evaluation to establish the effective monic relation.
-/

module
public import P.Arithmetic.T.TranscendenceBasisValuationInputs
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.P.PairHeightTransferPreliminaries

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

namespace EffectiveMonicRelation

theorem alg_of_size_one_coord2 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    AlgOfSize2 1 y (y i) := by
  classical
  refine ⟨X (some i) - X none, sub_ne_zero.mpr fun h => Option.some_ne_none i (X_injective h),
    ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · have hsub : (X (some i) - X none : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single (some i) 1, Finsupp.single none 1} := by
      refine (support_sub _ _ _).trans ?_
      rw [support_X, support_X]
      intro m hm
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    have hcoeff : ∀ m, ((X (some i) - X none : MvPolynomial (Option τ) ℤ).coeff m).natAbs ≤ 1 := by
      intro m
      rw [coeff_sub, coeff_X, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, _
        ≤ ∑ _m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun m _ => hcoeff m
      _ ≤ 2 ^ 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp

theorem eval₂_mem {σ K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (v : σ → K) (hWitness : ∀ i, v i ∈ L) (q : MvPolynomial σ ℤ) :
    eval₂Hom (Int.castRingHom K) v q ∈ L := by
  induction q using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (hWitness i)

theorem eval_map_emptySum_eq {K : Type} [Field K] [CharZero K] {n : ℕ} (c : Empty → K) (z : Fin n → K) (y : K)
    (p : Polynomial (MvPolynomial (Empty ⊕ Fin n) ℤ)) :
    evalRelation z y (p.map (rename (Equiv.emptySum Empty (Fin n))).toRingHom) = evalCoeffPoly c z y p := by
  have h : (aeval z).toRingHom.comp (rename (Equiv.emptySum Empty (Fin n))).toRingHom = evaluationHom2 c z := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [evaluationHom2]
    · rintro (k | i)
      · exact k.elim
      · simp [evaluationHom2]
  rw [evalRelation, Polynomial.eval₂_map, h]
  rfl

end EffectiveMonicRelation

theorem effective_monic_relation : EffectiveMonicRelation := by
  intro hS dual G G' hL hEstimates hmonic g K _ _ n z hSpan
  classical
  have hG := hL.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := hSpan
  have hb : IsTranscendenceBasis ℚ z := (hS K n z).1 g ⟨hz, hn, s, hs, w, hw, hgen⟩
  let c : Empty → K := fun k => k.elim
  have hbot : gen c = ⊥ := by
    change IntermediateField.adjoin ℚ (Set.range c) = ⊥
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have : Algebra.IsIntegral ℚ (gen c) := by rw [hbot]; infer_instance
  have hbasis : IsTranscendenceBasis (gen c) z := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (gen c)).1 hb
  obtain ⟨D, hDSpec, hDBasis⟩ := dual K (gen c) n z hbasis
  have hmem : ∀ x : K, x ∈ gen w := fun x => hgen ▸ IntermediateField.mem_top
  have hfg : (⊤ : IntermediateField (gen c) K).FG := by
    refine ⟨(Set.finite_range w).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro x _
    have h1 : IntermediateField.adjoin ℚ (Set.range w) ≤
        (IntermediateField.adjoin (gen c) (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin (gen c) (Set.range w))
    exact h1 (hmem x)
  let X : DerivationFrame :=
    { K := K
      κ := gen c
      finiteSet := ⟨(Set.finite_range c).toFinset, by rw [Set.Finite.coe_toFinset]⟩
      fg := hfg
      s := n
      T := z
      basis := hbasis
      D := D
      vertical := hDSpec
      dual := hDBasis }
  have hFieldData : Field.Sized2 (3 * g + 1) X z c w := by
    refine ⟨hz, rfl, ?_, ?_, fun k => k.elim, fun l => EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 (by omega) (hw l),
      fun i => EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 (by omega) (EffectiveMonicRelation.alg_of_size_one_coord2 z i)⟩
    · change IntermediateField.adjoin ℚ (Set.range (Sum.elim c w)) = ⊤
      rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
      exact hgen
    · change Fintype.card (Fin n) + Fintype.card Empty + Fintype.card (Fin s) + n ≤ 3 * g + 1
      simp only [Fintype.card_fin, Fintype.card_empty]
      omega
  obtain ⟨ϑ, W, hThetaSize, hFrame, hWAux, hRoot, hDerivative, -, hrep⟩ := hmonic (3 * g + 1) X _ _ _ z c w hFieldData
  have hbound : G (3 * g + 1) ≤ G' g := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 3 * g + 1 ≤ (g + 2) ^ 2 := by nlinarith
    exact hL.le (i := 2) (show G (3 * g + 1) ≤ G (G g) from hG.1 ((h2.trans h1).trans (hG.2 g))) (by norm_num)
  have htop : (gen fun o : Option (Fin n) => o.elim ϑ z) = ⊤ := by
    set L := gen fun o : Option (Fin n) => o.elim ϑ z
    have hzMem : ∀ i, z i ∈ L := fun i => IntermediateField.subset_adjoin ℚ _ ⟨some i, rfl⟩
    have hThetaMem : ϑ ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    have hcz : ∀ k, Sum.elim c z k ∈ L := by
      rintro (k | i)
      · exact k.elim
      · exact hzMem i
    have hEvalMem : ∀ p : Polynomial (MvPolynomial (Empty ⊕ Fin n) ℤ), evalCoeffPoly c z ϑ p ∈ L := by
      intro p
      rw [evalCoeffPoly, Polynomial.eval₂_eq_sum_range]
      exact sum_mem fun k _ => mul_mem (EffectiveMonicRelation.eval₂_mem L _ hcz _) (pow_mem hThetaMem _)
    rw [eq_top_iff]
    intro x _
    refine IntermediateField.adjoin_le_iff.mpr ?_ (hmem x)
    rintro _ ⟨l, rfl⟩
    obtain ⟨q, p, -, -, hqBound, hRepEq⟩ := hrep (3 * g + 1) le_rfl (w l)
      (EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 (by omega) (hw l))
    have hwl : w l = evalCoeffPoly c z ϑ p / evaluationHom2 c z q := eq_div_of_mul_eq hqBound (by rw [mul_comm]; exact hRepEq)
    rw [hwl]
    exact div_mem (hEvalMem p) (EffectiveMonicRelation.eval₂_mem L _ hcz q)
  refine ⟨ϑ, W.map (rename (R := ℤ) (Equiv.emptySum Empty (Fin n))).toRingHom,
    ⟨hWAux.map _, ?_, ?_, htop⟩, ⟨?_, fun k => ?_⟩,
    EffectiveHeights.LiftedPairHeightBounds.alg_of_size_mono2 hbound hThetaSize⟩
  · rw [EffectiveMonicRelation.eval_map_emptySum_eq c]
    exact hRoot
  · rw [Polynomial.derivative_map, EffectiveMonicRelation.eval_map_emptySum_eq c]
    exact hDerivative
  · exact (Polynomial.natDegree_map_le).trans (hFrame.1.trans hbound)
  · rw [Polynomial.coeff_map]
    exact EffectiveHeights.LiftedPairHeightBounds.polynomial_bound_mono hbound
      ((polynomial_bound_properties2 _ (Fin n) (G (3 * g + 1)) 0 (W.coeff k) 0).2.2.2.2.2.2.2.2.2.1 (hFrame.2 k) _)

end ArithmeticCore.ProofSteps
