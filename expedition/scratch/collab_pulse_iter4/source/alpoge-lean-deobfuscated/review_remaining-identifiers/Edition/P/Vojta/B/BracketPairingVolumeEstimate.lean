/- Reading edition
Combines rational place estimates for logarithmic derivative pairings of Lie brackets with
a numerical inequality to obtain a volume estimate.
-/

module
public import P.Vojta.L.LogDerivPairingAndGermEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open ArithmeticCore.V.AtlasAssembly.CutWeightBasics
open Fintype (card)

namespace ContactApproximationReduction

private lemma projective_level_of_single_row_bound (hPL : stages2.ProductFormulaProperties) {ι A : Type} [Fintype A] (x : ι → ℚ)
    (V : Matrix A ι ℚ) (U₁ : Matrix Unit ι ℚ) (hThetaEq5 : ℚ) (Λ : ℝ) (hThetaNe7 : hThetaEq5 ≠ 0)
    (hS : IsBoundedTangentFunctional x (fromRows V U₁) (Real.exp (-Λ)) (Sum.elim 0 fun _ => hThetaEq5)) : DeterminantDecayBound x V U₁ Λ := by
  classical
  have habs : ∀ w t, placeNorm w t = stages2.stageFactor w t := fun w t => (hPL.1 w t).symm
  have hfin := (hPL.2.2 hThetaEq5 hThetaNe7).1
  have hSuppFinite : (Function.support fun w : Option Nat.Primes => w.elim Λ fun _ => (0 : ℝ)).Finite :=
    (Set.finite_singleton none).subset fun w hw => by cases w <;> simp_all
  refine ⟨fun w => Real.log (placeNorm w hThetaEq5) + w.elim Λ fun _ => 0, ?_, ?_, ?_⟩
  · refine (hfin.union hSuppFinite).subset fun w hw => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hw (show Real.log (placeNorm w hThetaEq5) + _ = 0 by rw [hc.1, hc.2, add_zero])
  · rw [finsum_add_distrib hfin hSuppFinite, (hPL.2.2 hThetaEq5 hThetaNe7).2.1,
      finsum_eq_single _ none fun w hw => by cases w <;> simp_all]
    simp
  · intro w C' C hball
    have hWitness : Sum.elim (C' ()) (fun _ => C () ()) ᵥ* fromRows V U₁ = (C' * V + C * U₁) () := by
      funext l
      simp [vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type]
    have hS' := hS w _ (by rw [hWitness]; exact hball ())
    have hDotEq : Sum.elim (C' ()) (fun _ => C () ()) ⬝ᵥ Sum.elim (0 : A → ℚ) (fun _ : Unit => hThetaEq5) =
        C () () * hThetaEq5 := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hDotEq, habs, map_mul, ← habs, ← habs] at hS'
    have hpos : 0 < placeNorm w hThetaEq5 := by rw [habs]; exact (stages2.stageFactor w).pos hThetaNe7
    have hExpEq : Real.exp (-(Real.log (placeNorm w hThetaEq5) + w.elim Λ fun _ => 0)) =
        Real.exp (-(w.elim Λ fun _ => 0)) / placeNorm w hThetaEq5 := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, div_eq_mul_inv,
        mul_comm]
    rw [det_unique, hExpEq, le_div_iff₀ hpos]
    refine hS'.trans (le_of_eq ?_)
    cases w <;> simp

private lemma place_norm_bracket_pairing_le_exp (hInput47 : DerivationIndependence) (hPL : stages2.ProductFormulaProperties) (hR : GermBasicProperties)
    (hLinearInput2 : RationalPlaceCrossTermBound) {𝒢 : Germ ℚ} {a X L R r c : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : ι → 𝒢.K} {f₀ g₀ : κ → 𝒢.K}
    {b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K} {ϑ : ℚ} {Λ : ℝ} {S : Finset Nat.Primes}
    (hsa : 𝒢.s ≤ a) (haLeL : a ≤ L) (hX : 2 ≤ X) (hOneLeA8 : 1 ≤ a) (hRealizableZero2 : 𝒢.Admissible4 a X L 0)
    (hRealizableTwo3 : 𝒢.Admissible4 a X (L + 1 + endpointCutWeight a 1) 2) (hU : 𝒢.NonexceptionalSUnitValuationBound a X L f) (hBasis19 : 𝒢.GridBoundary X L b)
    (hCardLe19 : ContactDerivationFrame f₀ g₀ b) (hSizePos2 : 0 < R) (w : Option Nat.Primes) (I : κ → ι) (γ : κ → 𝒢.K)
    (hGammaEq3 : ∀ x, logDerivPairing (f ∘ I) γ (b x) = logDerivPairing f₀ g₀ (b x)) (hRSpec17 : ratioCombinationsInRange R f γ)
    (hγ : ∀ i, 𝒢.weightedSimplex X L (γ i) ∧ (placeNorm w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R)
    (e e' : Fin r ⊕ Fin c → ℚ)
    (hu : WittCoeffFiltrationBound2 w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e x • b (.inl x)) (f l)))
    (hu' : WittCoeffFiltrationBound2 w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e' x • b (.inl x)) (f l))) :
    placeNorm w (ϑ * 𝒢.z.val (logDerivPairing f₀ g₀ ⁅∑ x, e x • b (.inl x), ∑ x, e' x • b (.inl x)⁆)) ≤
      Real.exp (w.elim (-Λ + Real.log (2 * card κ))
        fun q => if q ∈ S then Real.log (q : ℕ) else 0) := by
  classical
  have hX1 : 1 ≤ X := by omega
  have habs : ∀ w t, placeNorm w t = stages2.stageFactor w t := fun w t => (hPL.1 w t).symm
  have hL2 : 𝒢.Admissible4 a X L 2 := locally_realizable_of_level_add_weight_le2 hRealizableTwo3 haLeL (by omega)
  have hSimplex5 : ∀ x j, 𝒢.weightedSimplex X L (b x (𝒢.T j)) := hBasis19.2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hU.2 l).1.1
  have hValNe : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hU.2 l).2
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A := fun l => inv_mem_of_val_ne_zero (hfA l) (hValNe l)
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (weighted_simplex_derivation hR hL2 (hU.2 l).1 (hSimplex5 x)).1
  set D := ∑ x, e x • b (.inl x) with hD
  set D' := ∑ x, e' x • b (.inl x) with hD'
  have hSpanMem : ∀ e : Fin r ⊕ Fin c → ℚ,
      ∑ x, e x • b (.inl x) ∈ Submodule.span 𝒢.K (Set.range b) := fun e =>
    Submodule.sum_mem _ fun x _ => by
      rw [rat_smul_derivation_eq_cast]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hPairingZero : ∀ e : Fin r ⊕ Fin c → ℚ, logDerivPairing f₀ g₀ (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [log_deriv_pairing_sum]
    exact Finset.sum_eq_zero fun x _ => by rw [log_deriv_pairing_rat_smul, hCardLe19.kernel, mul_zero]
  have hEvalNeZero16 : logDerivPairing (f ∘ I) γ (b (.inr ())) ≠ 0 := by rw [hGammaEq3]; exact hCardLe19.ne_zero
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hEvalNeZero16
  have hGammaMem : ∀ i, γ i ∈ 𝒢.z.A := fun i => (hγ i).1.1
  have hv1 : 𝒢.z.val (γ i₁) ≠ 0 := val_ne_zero_of_weighted_simplex hR hRealizableZero2 (hγ i₁).1 (left_ne_zero_of_mul hi₁)
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun i => placeNorm w (𝒢.z.val (γ i)))
    ⟨i₁, Finset.mem_univ _⟩
  have hValPos2 : 0 < placeNorm w (𝒢.z.val (γ l)) :=
    (show 0 < placeNorm w (𝒢.z.val (γ i₁)) by rw [habs]; exact (stages2.stageFactor w).pos hv1).trans_le
      (hl i₁ (Finset.mem_univ _))
  have hValGammaNe : 𝒢.z.val (γ l) ≠ 0 := fun h => by
    rw [h, habs, map_zero] at hValPos2
    exact lt_irrefl _ hValPos2
  have hGammaNe : γ l ≠ 0 := fun h => hValGammaNe (by rw [h, val_zero2])
  have hInvMem12 : (γ l)⁻¹ ∈ 𝒢.z.A := inv_mem_of_val_ne_zero (hGammaMem l) hValGammaNe
  set g' : κ → 𝒢.K := fun i => γ i / γ l with hg'
  have hSimplex : ∀ i, 𝒢.weightedSimplex X (L + 1 + endpointCutWeight a 1) (g' i) := fun i => by
    simp only [g', div_eq_mul_inv]
    exact weighted_simplex_mul3 hR hsa (by omega) hX hOneLeA8 (weighted_simplex_mono hX1 le_rfl (by omega) (hγ i).1)
      (weighted_simplex_inv hR hRealizableZero2 (hγ l).1)
  have hgMem : ∀ i, g' i ∈ 𝒢.z.A := fun i => (hSimplex i).1
  have hBMem3 : ∀ x i, b x (g' i) ∈ 𝒢.z.A := fun x i =>
    (weighted_simplex_derivation hR hRealizableTwo3 (hSimplex i) fun j => weighted_simplex_mono hX1 le_rfl (by omega) (hSimplex5 x j)).1
  have hValDiv2 : ∀ i, 𝒢.z.val (g' i) = 𝒢.z.val (γ i) / 𝒢.z.val (γ l) := fun i => by
    simp only [g', div_eq_mul_inv]
    rw [mem_and_val_mul (hGammaMem i) hInvMem12, val_inv_of_mem (hGammaMem l) hInvMem12]
  have hEvalMem : ∀ (e : Fin r ⊕ Fin c → ℚ) i, (∑ x, e x • b (.inl x)) (g' i) ∈ 𝒢.z.A := fun e i =>
    (val_linear_combination e (fun x => b (.inl x)) fun x => hBMem3 _ i).1
  have hDf : ∀ (e : Fin r ⊕ Fin c → ℚ) l, (∑ x, e x • b (.inl x)) (f l) ∈ 𝒢.z.A := fun e l =>
    (val_linear_combination e (fun x => b (.inl x)) fun x => hbf _ l).1
  have hPairingEq : ∀ d ∈ Submodule.span 𝒢.K (Set.range b), logDerivPairing (f ∘ I) γ d = logDerivPairing f₀ g₀ d :=
    fun d hd => log_deriv_pairing_eq_of_mem_span _ _ _ _ b hGammaEq3 hd
  have hPairingZeroI : ∀ e : Fin r ⊕ Fin c → ℚ, logDerivPairing (f ∘ I) g' (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [log_deriv_pairing_div_const, hPairingEq _ (hSpanMem e), hPairingZero, mul_zero]
  have hBracket : logDerivPairing f₀ g₀ ⁅D, D'⁆ = γ l * logDifferentialPairing (f ∘ I) g' D D' := by
    rw [← hInput47 𝒢.K κ (f ∘ I) g' D D' (hPairingZeroI _) (hPairingZeroI _), log_deriv_pairing_div_const,
      hPairingEq _ (hCardLe19.spanBasis D (hSpanMem _) D' (hSpanMem _)), ← mul_assoc, mul_inv_cancel₀ hGammaNe,
      one_mul]
  obtain ⟨hEvalLeft, hEvalRight⟩ := mem_and_val_log_deriv_two_form (f ∘ I) g' D D' (hEvalMem _) (hEvalMem _) (fun i => hDf _ _)
    (fun i => hDf _ _) (fun i => hfA _) (fun i => hfi _)
  have hNormLe : ∀ i, placeNorm w (𝒢.z.val (g' i)) ≤ 1 := fun i => by
    rw [hValDiv2, habs, map_div₀, ← habs, ← habs]
    exact div_le_one_of_le₀ (hl i (Finset.mem_univ _)) hValPos2.le
  have hk : ∀ e : Fin r ⊕ Fin c → ℚ, ∑ i, 𝒢.z.val (g' i) *
      (𝒢.z.val ((∑ x, e x • b (.inl x)) (f (I i))) / 𝒢.z.val (f (I i))) = 0 := fun e => by
    have := val_log_deriv_pairing (f ∘ I) g' _ hgMem (fun i => hDf e _) (fun i => hfA _) (fun i => hfi _)
    rw [hPairingZeroI, val_zero2] at this
    exact this.symm
  have hValSum : ∀ n : κ → ℤ,
      𝒢.z.val (∑ i, (n i : 𝒢.K) * g' i) = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) := fun n => by
    rw [(sum_mem_and_val_sum6 Finset.univ fun i => (mem_and_val_int_mul (n i) (hgMem i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (mem_and_val_int_mul (n i) (hgMem i)).2
  have hExponentBound7 : ∀ (n : κ → ℤ) (e : Fin r ⊕ Fin c → ℚ),
      𝒢.z.val ((∑ x, e x • b (.inl x)) (∑ i, (n i : 𝒢.K) * g' i)) =
      ∑ i, (n i : ℚ) * 𝒢.z.val ((∑ x, e x • b (.inl x)) (g' i)) := fun n e => by
    rw [map_sum]
    simp only [derivation_int_mul]
    rw [(sum_mem_and_val_sum6 Finset.univ fun i => (mem_and_val_int_mul (n i) (hEvalMem e i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (mem_and_val_int_mul (n i) (hEvalMem e i)).2
  have hRelationCases : ∀ n : κ → ℤ, (∀ i, |n i| ≤ R) →
      (∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) = 0 ∧ ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) = 0) ∨
        ∃ l', (𝒢.z.val ∘ f) l' = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) ∧
          𝒢.z.val (D (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) ∧
          𝒢.z.val (D' (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) := fun n hn => by
    rcases hRSpec17 l n hn with h0 | ⟨l', hl'⟩
    · have hSumZero : ∑ i, (n i : 𝒢.K) * g' i = 0 := h0
      left
      refine ⟨?_, ?_⟩
      · rw [← hExponentBound7 n e, hSumZero, map_zero, val_zero2]
      · rw [← hExponentBound7 n e', hSumZero, map_zero, val_zero2]
    · have hfEq : f l' = ∑ i, (n i : 𝒢.K) * g' i := hl'
      right
      exact ⟨l', by simp only [Function.comp_apply]; rw [hfEq, hValSum], by rw [hfEq, hExponentBound7],
        by rw [hfEq, hExponentBound7]⟩
  have hValBound := hLinearInput2 ι κ w R (𝒢.z.val ∘ f) _ _ I (fun i => 𝒢.z.val (g' i))
    (fun i => 𝒢.z.val (D (g' i))) (fun i => 𝒢.z.val (D' (g' i))) hSizePos2 hValNe hu hu' hNormLe
    (hk e) (hk e') hRelationCases
  rw [hBracket, mem_and_val_mul (hGammaMem l) hEvalLeft, hEvalRight, ← mul_assoc, habs, map_mul, ← habs, ← habs]
  have h1 := (hγ l).2.1
  have hn1 : 0 ≤ placeNorm w (ϑ * 𝒢.z.val (γ l)) := by rw [habs]; exact (stages2.stageFactor w).nonneg _
  have hn2 : 0 ≤ placeNorm w (∑ i,
      (𝒢.z.val (D' (g' i)) * (𝒢.z.val (D ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)) -
      𝒢.z.val (D (g' i)) * (𝒢.z.val (D' ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)))) := by
    rw [habs]; exact (stages2.stageFactor w).nonneg _
  cases w with
  | none =>
    have hCardPos : (0 : ℝ) < 2 * card κ := by
      have : 0 < card κ := Fintype.card_pos_iff.mpr ⟨l⟩
      positivity
    refine (mul_le_mul h1 hValBound hn2 (Real.exp_pos _).le).trans (le_of_eq ?_)
    simp only [Option.elim]
    rw [Real.exp_add, Real.exp_log hCardPos]
  | some q =>
    refine (mul_le_mul h1 hValBound hn2 zero_le_one).trans ?_
    have hqGeOne : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
    simp only [Option.elim, one_mul]
    by_cases hqMem18 : q ∈ S
    · simp only [hqMem18, ite_true, Real.exp_log (show (0 : ℝ) < ((q : ℕ) : ℝ) by positivity)]
      split_ifs
      · exact hqGeOne
      · exact le_rfl
    · simp only [hqMem18, ite_false, Real.exp_zero]
      split_ifs with hc
      · exact le_rfl
      · exact absurd (fun i => (hγ i).2.2 q hqMem18) hc

private lemma contact_approximation_exponent_le (a r c k : ℕ) (Λ T : ℝ) (hk : k ≤ a) (hkPos : 0 < k)
    (hrc : r + c + 1 ≤ a) :
    ((c : ℝ) / 2 + 1) * Λ - c / 2 * T - 9 * ((a : ℝ) + 1) ^ 2 ≤
      Λ + (-((c : ℝ) / 2 * (-Λ + Real.log (2 * (k : ℝ)) + T)) - (c : ℝ) ^ 2) -
        4 * ((r + c + 1 + 1 : ℕ) : ℝ) ^ 2 := by
  have hk' : (k : ℝ) ≤ a := by exact_mod_cast hk
  have hRcLe : (r : ℝ) + c + 1 ≤ a := by exact_mod_cast hrc
  have hkp : (0 : ℝ) < k := by exact_mod_cast hkPos
  have hLogLe : Real.log (2 * k) ≤ 2 * k :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have e1 : (c : ℝ) / 2 * Real.log (2 * k) ≤ c * a :=
    calc (c : ℝ) / 2 * Real.log (2 * k)
        ≤ c / 2 * (2 * k) := mul_le_mul_of_nonneg_left hLogLe (by positivity)
      _ = c * k := by ring
      _ ≤ c * a := mul_le_mul_of_nonneg_left hk' hc0
  have e2 : (c : ℝ) * a ≤ (a + 1) ^ 2 := by nlinarith
  have hcSqLe : (c : ℝ) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  have hRcSqLe : ((r : ℝ) + c + 1 + 1) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  push_cast
  nlinarith [e1, e2, hcSqLe, hRcSqLe]

end ContactApproximationReduction

open ContactApproximationReduction in
theorem assemble_bracket_volume_estimate : ContactApproximationReduction := by
  intro hInput47 hPL hG0 hLeG hR hPairNondeg hLinearInput2 𝒢 a X L R r c ι κ _ _ f f₀ g₀ b ϑ Λ S hRInput hU hU₀ hg₀ hBasis19
    linIndep hCardLe19 hTheta13 hSizePos2 hMinimal hGroundFamily
  classical
  obtain ⟨hsa, haLeL, hX, -⟩ := id hRInput
  have hPairNe : logDerivPairing f₀ g₀ (b (.inr ())) ≠ 0 := hCardLe19.ne_zero
  obtain ⟨i₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hPairNe
  have hκ : card κ ≤ a := hU₀.1
  have hCardPos2 : 0 < card κ := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hOneLeA8 : 1 ≤ a := by omega
  have hc1 : 1000 ≤ endpointCutWeight a 1 := by simp only [endpointCutWeight, pow_one]; omega
  have hCutTwo : endpointCutWeight a 2 = endpointCutWeight a 1 * endpointCutWeight a 1 := by simp [endpointCutWeight]; ring
  have hCutFour : endpointCutWeight a 4 = endpointCutWeight a 1 * endpointCutWeight a 1 * (endpointCutWeight a 1 * endpointCutWeight a 1) := by simp [endpointCutWeight]; ring
  have hc0 : endpointCutWeight a 0 = 1 := endpoint_cut_weight_zero a
  have hRealizable : ∀ M k, a ≤ M → M + endpointCutWeight a k ≤ L + endpointCutWeight a 4 → 𝒢.Admissible4 a X M k := fun M k ha hle =>
    locally_realizable_of_level_add_weight_le2 hRInput ha hle
  have hCutMul : endpointCutWeight a 1 * endpointCutWeight a 1 * 4 ≤ endpointCutWeight a 1 * endpointCutWeight a 1 * (endpointCutWeight a 1 * endpointCutWeight a 1) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have hWeightLeSquare : endpointCutWeight a 1 ≤ endpointCutWeight a 1 * endpointCutWeight a 1 := Nat.le_mul_of_pos_left _ (by omega)
  set N := L + endpointCutWeight a 2 + 4 * endpointCutWeight a 1 with hN
  have hN2 : 𝒢.Admissible4 a X N 2 := hRealizable N 2 (by omega) (by rw [hN, hCutTwo, hCutFour]; nlinarith)
  have hRealizableShift : 𝒢.Admissible4 a X (N + endpointCutWeight a 2) 0 :=
    hRealizable _ 0 (by omega) (by rw [hN, hc0, hCutTwo, hCutFour]; nlinarith)
  have hRealizableN : 𝒢.Admissible4 a X N 0 := hRealizable _ 0 (by omega) (by rw [hN, hc0, hCutTwo, hCutFour]; nlinarith)
  have hL2 : 𝒢.Admissible4 a X L 2 := hRealizable L 2 haLeL (by rw [hCutTwo, hCutFour]; nlinarith)
  have hRealizableZero2 : 𝒢.Admissible4 a X L 0 := hRealizable L 0 haLeL (by rw [hc0, hCutFour]; nlinarith)
  have hRealizableTwo3 : 𝒢.Admissible4 a X (L + 1 + endpointCutWeight a 1) 2 := hRealizable _ 2 (by omega) (by rw [hCutTwo, hCutFour]; nlinarith)
  have hSimplex5 : ∀ x j, 𝒢.weightedSimplex X L (b x (𝒢.T j)) := hBasis19.2
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (weighted_simplex_derivation hR hL2 (hU.2 l).1 (hSimplex5 x)).1
  have hSimplexF : ∀ i, 𝒢.weightedSimplex X L (f₀ i) := fun i => (hU₀.2 i).1
  have hcard : r + c + 1 ≤ a := by
    have := linIndep.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit] at this
    exact this.trans hU.1
  set x : ι → ℚ := 𝒢.z.val ∘ f with hx
  set V := 𝒢.derivationEvalMatrix (b ∘ .inl ∘ .inl) f with hV
  set W := 𝒢.derivationEvalMatrix (b ∘ .inl ∘ .inr) f with hW
  set U₁ := 𝒢.derivationEvalMatrix (b ∘ .inr) f with hU₁
  have hrows : 𝒢.derivationEvalMatrix b f = fromRows (fromRows V W) U₁ := by
    ext ((j | j) | j) l <;> rfl
  have htarget : 𝒢.derivationEvalMatrix (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f = fromRows W U₁ := by
    ext (j | j) l <;> rfl
  have hSimplexN : 𝒢.weightedSimplex X N (logDerivPairing f₀ g₀ (b (.inr ()))) :=
    germ_bound_log_deriv_pairing hR hsa haLeL hX hOneLeA8 hκ hL2 hSimplexF hg₀ (hSimplex5 _)
  have hThetaMulNeZero : ϑ * 𝒢.z.val (logDerivPairing f₀ g₀ (b (.inr ()))) ≠ 0 :=
    mul_ne_zero hTheta13 (val_ne_zero_of_weighted_simplex hR hRealizableN hSimplexN hPairNe)
  have hRelation : DeterminantDecayBound x (fromRows V W) U₁ Λ := by
    refine projective_level_of_single_row_bound hPL x _ U₁ _ Λ hThetaMulNeZero ?_
    have hθ : (fun x => ϑ * 𝒢.z.val (logDerivPairing f₀ g₀ (b x))) =
        Sum.elim (0 : Fin r ⊕ Fin c → ℚ) fun _ => ϑ * 𝒢.z.val (logDerivPairing f₀ g₀ (b (.inr ()))) := by
      funext y
      rcases y with y | y
      · simp [hCardLe19.kernel, val_zero2]
      · rfl
    rw [← hrows, ← hθ]
    exact hMinimal
  obtain ⟨flagMatrix, hFlagSpec⟩ : ∃ flagMatrix : Matrix (Fin c) (Fin c) 𝒢.K,
      flagMatrix = Matrix.of fun i j => logDerivPairing f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := ⟨_, rfl⟩
  have hSimplexPair : ∀ i j, 𝒢.weightedSimplex X N (flagMatrix i j) := fun i j => by
    rw [hFlagSpec, of_apply, hInput47 𝒢.K κ f₀ g₀ _ _ (hCardLe19.kernel _) (hCardLe19.kernel _)]
    exact germ_bound_log_deriv_two_form hR hsa haLeL hX hOneLeA8 hκ hL2 hSimplexF hg₀ (hSimplex5 _) (hSimplex5 _)
  have hPairMem5 : ∀ i j, flagMatrix i j ∈ 𝒢.z.A := fun i j => (hSimplexPair i j).1
  have hFlagProp := ((hPairNondeg ℚ 𝒢 a X N hN2).2.1 (Fin c) flagMatrix (by simp only [Fintype.card_fin]; omega) hSimplexPair).1
  have hValDetNe : 𝒢.z.val flagMatrix.det ≠ 0 := val_ne_zero_of_weighted_simplex hR hRealizableShift hFlagProp (by rw [hFlagSpec]; exact hCardLe19.det_ne_zero2)
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin c) (Fin c) ℚ, B = Matrix.of fun i j => ϑ * 𝒢.z.val (flagMatrix i j) :=
    ⟨_, rfl⟩
  have hBDetNe : B.det ≠ 0 := by
    have : B = ϑ • flagMatrix.map 𝒢.z.val := by ext i j; simp [hB]
    rw [this, det_smul, ← val_det_of_mem flagMatrix hPairMem5]
    exact mul_ne_zero (pow_ne_zero _ hTheta13) hValDetNe
  have hFormEq : ∀ (xCoeffs : Fin r → ℚ) (y : Fin c → ℚ),
      xCoeffs ᵥ* V + y ᵥ* W = fun l => 𝒢.z.val ((∑ x, Sum.elim xCoeffs y x • b (.inl x)) (f l)) := by
    intro xCoeffs y
    funext l
    rw [(val_linear_combination (Sum.elim xCoeffs y) (fun x => b (.inl x)) fun x => hbf _ l).2]
    simp [hV, hW, Germ.derivationEvalMatrix, vecMul, dotProduct, Fintype.sum_sum_type]
  have hBilinEq : ∀ (xCoeffs otherCoeffs : Fin r → ℚ) (y y' : Fin c → ℚ), y ⬝ᵥ B *ᵥ y' =
      ϑ * 𝒢.z.val (logDerivPairing f₀ g₀
        ⁅∑ x, Sum.elim xCoeffs y x • b (.inl x), ∑ x, Sum.elim otherCoeffs y' x • b (.inl x)⁆) := by
    intro xCoeffs otherCoeffs y y'
    have h1 : ∀ i, (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * flagMatrix i j)) ∈ 𝒢.z.A ∧
        𝒢.z.val (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * flagMatrix i j)) =
          ∑ j, y i * (y' j * 𝒢.z.val (flagMatrix i j)) := fun i => by
      obtain ⟨hm, hWitness⟩ := sum_mem_and_val_sum6 Finset.univ fun j =>
        (mem_and_val_rat_mul (y i) (mem_and_val_rat_mul (y' j) (hPairMem5 i j)).1).1
      refine ⟨hm, hWitness.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
      rw [(mem_and_val_rat_mul _ (mem_and_val_rat_mul (y' j) (hPairMem5 i j)).1).2,
        (mem_and_val_rat_mul _ (hPairMem5 i j)).2]
    have hM : ∀ i j, flagMatrix i j = logDerivPairing f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := fun i j => by
      rw [hFlagSpec, of_apply]
    rw [log_deriv_pairing_lie_sum_block f₀ g₀ b hCardLe19.radical]
    simp only [← hM]
    rw [(sum_mem_and_val_sum6 Finset.univ fun i => (h1 i).1).2, Finset.sum_congr rfl fun i _ => (h1 i).2, hB]
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  set placeWeight : Option Nat.Primes → ℝ := fun w =>
    w.elim (-Λ + Real.log (2 * card κ)) fun q => if q ∈ S then Real.log (q : ℕ) else 0 with optionExtension
  have hSupportFinite2 : (Function.support (placeWeight ∘ some)).Finite :=
    S.finite_toSet.subset fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [optionExtension, h'])
  have hWeightSuppFin : (Function.support placeWeight).Finite := by
    refine ((hSupportFinite2.image some).union (Set.finite_singleton none)).subset fun w hw => ?_
    cases w with
    | none => right; rfl
    | some q => left; exact ⟨q, hw, rfl⟩
  have hWeightSum : ∑ᶠ w, placeWeight w = -Λ + Real.log (2 * card κ) + ∑ q ∈ S, Real.log (q : ℕ) := by
    rw [finsum_option hSupportFinite2, finsum_eq_sum_of_support_subset _ (s := S) fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [optionExtension, h'])]
    simp only [optionExtension, Option.elim]
    congr 1
    exact Finset.sum_congr rfl fun q hq => by simp [hq]
  have hbound : ∀ w (xCoeffs otherCoeffs : Fin r → ℚ) (y y' : Fin c → ℚ), WittCoeffFiltrationBound2 w 1 x (xCoeffs ᵥ* V + y ᵥ* W) →
      WittCoeffFiltrationBound2 w 1 x (otherCoeffs ᵥ* V + y' ᵥ* W) → placeNorm w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (placeWeight w) := by
    intro w xCoeffs otherCoeffs y y' hu hu'
    obtain ⟨I, γ, hGammaEq3, hRSpec17, hγ⟩ := hGroundFamily w
    rw [hFormEq] at hu hu'
    rw [hBilinEq xCoeffs otherCoeffs y y']
    exact place_norm_bracket_pairing_le_exp hInput47 hPL hR hLinearInput2 hsa haLeL hX hOneLeA8 hRealizableZero2 hRealizableTwo3 hU hBasis19 hCardLe19 hSizePos2 w I γ hGammaEq3 hRSpec17 hγ _ _
      hu hu'
  have hComparison25 := hLeG ι (Fin r) (Fin c) x V W B placeWeight hBDetNe hWeightSuppFin hbound
  have hG0Apply := hG0 ι (Fin r) (Fin c) Unit x V W U₁ Λ _ (fun l => (hU.2 l).2)
    (by rw [← hrows]; exact linIndep) hRelation hComparison25
  rw [htarget]
  refine matrix_bound_antitone4 hG0Apply ?_
  rw [hWeightSum]
  simp only [Fintype.card_fin, Fintype.card_unit]
  exact contact_approximation_exponent_le a r c (card κ) Λ _ hκ hCardPos2 hcard

end ArithmeticCore.V.AtlasAssembly
