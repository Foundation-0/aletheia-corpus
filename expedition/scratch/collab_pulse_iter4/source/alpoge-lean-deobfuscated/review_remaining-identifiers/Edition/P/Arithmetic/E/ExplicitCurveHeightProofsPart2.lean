/- Reading edition
Combines a prime selection bound with explicit growth estimates and a real inequality
transfer lemma to prove the base supplement, superelliptic, and smooth plane curve height
statements.
-/

import P.Arithmetic.E.ExplicitCurveHeightStatementsPart3
import P.Arithmetic.G.GoodPrimeLengthsToCoordinateVanishingPart2
import P.Arithmetic.E.EffectiveMordellHeightTransferPart2

noncomputable section
namespace ArithmeticCore.EffectiveMordell2
open NumberField Polynomial D E
open ControlledApproximation (complexityBlockSize explicitHeightThreshold WeightedParameterHeightBound coordinate_vanishing_to_prime_selection auxiliary_construction_holds resultant_coeff_bound_holds block_size_and_card_bounds height_threshold_bound
  superelliptic_packaging_add_two plane_curve_packaging_sixth_power)
open EffectiveMordell3 (ImportedBelow ht_nonneg log_abs_discr_nonneg43 one_le_curve_complexity)

def growthIndex (a N d : ℕ) : ℕ :=
  PrimeBounds.explicitGrowth 2 (amplifiedRuleSystemSize (10 * d) 1 2 (PositivelyHomogeneous.hSecondCoord (complexityBlockSize a N d)))
def selectionIndex (a N d : ℕ) : ℕ := combinedScale (10 * d) 1 2 (PositivelyHomogeneous.hSecondCoord (complexityBlockSize a N d))

theorem prime_selection_bound_holds (a N d : ℕ) (hd : 1 ≤ d) : NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1 (scaledPrimeThreshold a N d)
    (max (max (growthIndex a N d) (selectionIndex a N d)) ((10 ^ 4 * complexityBlockSize a N d ^ 8 * (selectionIndex a N d + 1)) ^ 2))
    ((selectionIndex a N d + 1 + 1) * complexityBlockSize a N d) := by
  have h5 := five_le_bound a N d
  have hSizeAux := five_mul_le_bound a N d
  have hSizeLe : scaledPrimeThreshold a N d ≤ complexityBlockSize a N d := le_trans (Nat.le_self_pow (by norm_num) _) (number_field_vanishing_reduction.1 _)
  have hLeSelfPow : complexityBlockSize a N d ≤ complexityBlockSize a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have hThousand : 1000 * complexityBlockSize a N d ≤ PositivelyHomogeneous.hSecondCoord (complexityBlockSize a N d) := by unfold PositivelyHomogeneous.hSecondCoord; omega
  have hι : Fintype.card (PositivelyHomogeneous.ExtendedIndex2 (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (PositivelyHomogeneous.RelationIndex (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := explicit_coordinate_vanishing (PositivelyHomogeneous.ExtendedIndex2 (Fin 5 × Fin d) Unit 1) (PositivelyHomogeneous.RelationIndex (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (PositivelyHomogeneous.hSecondCoord (complexityBlockSize a N d)) (by omega) (by omega) (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := coordinate_vanishing_to_prime_selection (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1 (complexityBlockSize a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact number_field_vanishing_reduction.2 d (Fin 5) (Fin 2) 2 1 (scaledPrimeThreshold a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

theorem base_supplement_of_selection {a N d J₀ Q : ℕ} (hO : NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1 (scaledPrimeThreshold a N d) J₀ Q) :
    WeightedParameterHeightBound a N d (explicitHeightThreshold a N d * (Q + 1) : ℕ) J₀ := by
  intro F _ _ hd G α β lam hD s t hst
  have hX := zero_le_one.trans (one_le_curve_complexity G α β lam)
  change StatementData.ht t ≤ ((explicitHeightThreshold a N d * (Q + 1) : ℕ) : ℝ) * curveComplexity G α β lam + (J₀ : ℝ)
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  have hIndexJ : (0 : ℝ) ≤ ((explicitHeightThreshold a N d * (Q + 1) : ℕ) : ℝ) * curveComplexity G α β lam :=
    mul_nonneg (Nat.cast_nonneg _) hX
  have hJLeHt : (J₀ : ℝ) ≤ StatementData.ht t := by linarith
  have hc : ((explicitHeightThreshold a N d * (Q + 1) : ℕ) : ℝ) * curveComplexity G α β lam < StatementData.ht t := by
    linarith [Nat.cast_nonneg (α := ℝ) J₀]
  obtain ⟨J, hParamIndex, m0, z, tauExt, M, hJLe, hJQ, hTauNonneg, hz, hρ, hnx, hγ, hMBound, hMk, hp⟩ :=
    auxiliary_construction_holds resultant_coeff_bound_holds explicit_lift_bound_holds a N d J₀ Q F hd G α β lam hD s t hst hc hJLeHt
  obtain ⟨p, hpp, σ, hSigma, hkp, -, hpBound⟩ := hO F hd J z (rho2 hParamIndex m0) (fun _ => 0) (fun _ => degreeBound17 a N + 1)
    (fun l => tauExt * wt a l) (fun _ => d * degreeBound17 a N * tauExt) M hJLe hJQ hz hρ
    (fun j _ => ⟨le_trans (curve_bound_succ_le a N) (curve_bound_le_extended_bound a N d), hnx,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hTauNonneg, hγ⟩)
    hMBound hMk
  have hk : hCompat8 a N < p := lt_of_le_of_lt (curve_bound_le_extended_bound a N d) hkp
  obtain ⟨hEmbed, hEmbedBound, hPairingNe⟩ := embedding_product_nonvanishing_holds a N d (scaledPrimeThreshold a N d) p σ hParamIndex m0 z tauExt hTauNonneg (twice_mul_curve_bound_le a N d) fun i => by
    obtain ⟨α', β', alpha, hFBound, hDAux, hDistBound, hxz, hx, hm, hEval⟩ := hp p (σ i) hSigma hkp
    exact single_witt_witness a N p hk (hParamIndex.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l)) α' β' alpha hFBound hDAux hDistBound hxz
      hx hm hEval
  exact hPairingNe (hpBound hEmbed hEmbedBound)

theorem growth_and_scale_bounds_of_index_bound {X d k : ℕ} (hd : 1 ≤ d) (hX : 30 * d ≤ X) (hk : ImportedBelow X 288 (2 * k + 2)) :
    ImportedBelow X (3100000000000000 * d) (PrimeBounds.explicitGrowth 2 (amplifiedRuleSystemSize (10 * d) 1 2 k)) ∧
      ImportedBelow X (154000000 * d) (combinedScale (10 * d) 1 2 k) := by
  have hXGe30 : 30 ≤ X := by omega
  have h2 : 2 ≤ X := by omega
  have hR : ImportedBelow X (527040 * d) (AbcCriteria.amplificationFactor (10 * d) 1 2 k) := (hk.pow _).mono h2 (by omega)
  have hE : ImportedBelow X 4608 (PrimeBounds.inputScale 1 k) := (hk.pow _).mono h2 (by omega)
  have hD := EffectiveMordell3.imported_below_auxiliary_height hd hX hE
  have ho : E.PrimeLifting.levelParameter2 2 * 530 = 1198860 := by
    unfold E.PrimeLifting.levelParameter2 E.hWMeasurable
    norm_num
  unfold combinedScale amplifiedRuleSystemSize ruleSystemSize auxiliarySize PrimeBounds.explicitGrowth
  rw [show (2 * 1 + 3) * (10 * d) = 50 * d by omega, ho]
  generalize AbcCriteria.amplificationFactor (10 * d) 1 2 k = R at hR ⊢
  generalize PrimeBounds.auxiliaryHeight (50 * d) 2 (PrimeBounds.inputScale 1 k) = D at hD ⊢
  have hm := (ImportedBelow.const (a := 100) hXGe30 2 (by norm_num)).mul (((hR.succ_of_scale_by_q h2).mul (hD.pow 2)).pow 3)
  exact ⟨(((hm.pow 200).mul ((ImportedBelow.const (a := 3) hXGe30 1 (by norm_num)).pow _)).pow _).mono h2 (by omega),
    (((hm.pow 12).succ_of_scale_by_q h2).mul hR).mono h2 (by omega)⟩

theorem weighted_parameter_height_bound : WeightedHeightLinearDegreeExponents := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hOneLeD16 : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨hK, -, hk⟩ := block_size_and_card_bounds a N d ha hN hOneLeD16
  have hc := height_threshold_bound a N d ha hN hOneLeD16
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨hIndexJ, hQ⟩ : ImportedBelow _ _ (growthIndex a N d) ∧ ImportedBelow _ _ (selectionIndex a N d) := growth_and_scale_bounds_of_index_bound hOneLeD16 hX ⟨hk⟩
  have h := base_supplement_of_selection (prime_selection_bound_holds a N d hOneLeD16) F hd G α β lam hD s t hst
  rw [cast, ← Nat.cast_pow, ← Nat.cast_pow]
  generalize 15 * a * N * d = X at hK hc hX hIndexJ hQ ⊢
  generalize growthIndex a N d = J at hIndexJ h
  generalize selectionIndex a N d = Q at hQ h
  generalize complexityBlockSize a N d = K at hK h
  have h2 : 2 ≤ X := by omega
  have hK' : ImportedBelow X 36 K := ⟨hK⟩
  have hS := (((ImportedBelow.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul (hQ.succ_of_scale_by_q h2)).pow 2
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
    (zero_le_one.trans (one_le_curve_complexity G α β lam))) (Nat.cast_le.2 ?_))
  · exact (((ImportedBelow.mk hc).mul ((((hQ.succ_of_scale_by_q h2).succ_of_scale_by_q h2).mul hK').succ_of_scale_by_q h2)).mono h2 (by omega)).le
  · exact max_le (max_le (hIndexJ.mono h2 (by omega)).le (hQ.mono h2 (by omega)).le) (hS.mono h2 (by omega)).le

theorem transfer {X Y B H L S T h : ℝ} {e e' f f' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L) (hYNonneg11 : 0 ≤ Y)
    (hY : Y ≤ X ^ e) (hB : B ≤ X ^ f) (he : e + 2 * k + 2 ≤ e') (hf : f + k ≤ f') (hS : S ≤ X ^ k * (1 + H))
    (hT : T ≤ Y * (1 + S + L) + B) (hh : h ≤ X ^ k * (1 + H + T)) : h ≤ X ^ e' * (1 + H + L) + X ^ f' := by
  have h₁ := EffectiveMordell3.transfer (T := T - B) (h := h - X ^ k * B) hX hH hL hYNonneg11 hY he hS (by linarith) (by linarith)
  have h₂ : X ^ k * B ≤ X ^ f' :=
    calc X ^ k * B ≤ X ^ k * X ^ f := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = X ^ (f + k) := by ring
      _ ≤ X ^ f' := pow_le_pow_right₀ (by linarith) hf
  linarith

theorem superelliptic_parameter_height_bound : sourceSuperelliptic := by
  rintro N m d ⟨hN, a, ha, hm⟩ F _ _ hd f hf hfBound s t hst
  obtain ⟨G, α, β, lam, hD, hS, hCoeffBound15⟩ := superelliptic_packaging_add_two N m a F hN ha hm f hf hfBound
  have hT := weighted_parameter_height_bound a N d F hd G α β lam hD s t (hCoeffBound15 s t hst)
  have hOneLeD16 : 1 ≤ d := hd ▸ Module.finrank_pos
  have haN : a * N ≤ m + 1 := by rcases hm with h | h <;> omega
  have hbase : (15 * a * N * d : ℝ) ≤ 15 * (m + 1) * d := by
    have : 15 * a * N * d ≤ 15 * (m + 1) * d := Nat.mul_le_mul_right d (by rw [mul_assoc]; omega)
    exact_mod_cast this
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD16
  have hmNonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : 0 ≤ univariateCoeffHeightSum f := Finset.sum_nonneg fun _ _ => ht_nonneg _
  have hc : ((m + 2 : ℕ) : ℝ) ≤ (15 * (m + 1) * d : ℝ) ^ 1 := by push_cast; nlinarith
  have hX : (2 : ℝ) ≤ 15 * (m + 1) * d := by nlinarith
  have he : 16 * 10 ^ 7 * d + 2 * 1 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 1 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  refine transfer hX hH (log_abs_discr_nonneg43 F) (by positivity) (pow_le_pow_left₀ (by positivity) hbase e)
    (pow_le_pow_left₀ (by positivity) hbase g) he hf'
    (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith))) (hT.trans_eq (by ring)) ?_
  exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith [ht_nonneg t]) (one_le_pow₀ (by linarith)))

theorem smooth_plane_ratio_height_bound : sourceSmoothPlane := by
  intro N d hN F _ _ hd G hG P hP0 i j hi
  obtain ⟨G', α, β, lam, hD, hS, hCoeffBound15⟩ := plane_curve_packaging_sixth_power N F hN G hG
  have hT := weighted_parameter_height_bound 1 N d F hd G' α β lam hD
  simp only [Nat.cast_one, mul_one] at hT
  have hOneLeD16 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hH : 0 ≤ multivariateCoeffHeightSum G := Finset.sum_nonneg fun _ _ => ht_nonneg _
  have hL := log_abs_discr_nonneg43 F
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hNLe : (15 : ℝ) * N ≤ 15 * N * d := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hOneLeD16)
  have he : 16 * 10 ^ 7 * d + 2 * 6 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 6 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  generalize (15 : ℝ) * N * d = X at hT hNLe ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have hXPowNonneg : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases hCoeffBound15 P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl le_rfl he hf'
      (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans (mul_le_mul_of_nonneg_right hc (by linarith [ht_nonneg t])))

end ArithmeticCore.EffectiveMordell2
