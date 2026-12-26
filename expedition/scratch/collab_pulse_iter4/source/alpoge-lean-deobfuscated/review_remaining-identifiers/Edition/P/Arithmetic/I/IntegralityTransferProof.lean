/- Reading edition
Shows small polynomial values, quotients and coordinate ratios remain of controlled size,
and that small derivatives force coordinate divisorial adaptation, assembling the
integrality transfer step.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds
public import P.Arithmetic.E.EffectiveValuationAndModelConditions
public import P.Arithmetic.S.SizeBoundedIntegralityTransfer

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.ProofSteps ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

namespace IntegralityTransfer

variable {a : ℕ} {G : ℕ → ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem add_two_le_growth (hG : ShiftChainCondition a G) (i b : ℕ) : a + G^[i] b + 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.val_add_le _

theorem aeval_small (hG : ShiftChainCondition a G) {z : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) {b : ℕ}
    (hb : 2 ≤ b) {c : MvPolynomial (Fin n) ℤ} (hc : Bounded2 b c) : AlgOfSize2 (G b) z (aeval z c) := by
  obtain ⟨-, -, -, hC, -⟩ := polynomial_bound_properties2 (Fin n) (Fin n) b b 0 0
  have h1 : Bounded2 b (1 : MvPolynomial (Fin n) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  refine (hG.field K n z hz hn).quot b (Fin n) z (aeval z c) ?_
    (fun l => alg_of_size_mono2 hb (ProofSteps.IntegralityTransfer.coordinate_small z l))
    ⟨c, 1, hc, h1, by simp, by rw [map_one]; exact one_mul _⟩
  rw [Fintype.card_fin]
  exact hn.trans ((Nat.le_add_right a 2).trans (Nat.le_self_pow (by norm_num) _))

theorem small_of_quotient (hG : ShiftChainCondition a G) {z : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) {B : ℕ}
    (hB : 2 ≤ B) {y x : K} (hy : AlgOfSize2 B z y) (hx : QuotOfSize2 B (fun o : Option (Fin n) => o.elim y z) x) :
    AlgOfSize2 (G B) z x := by
  refine (hG.field K n z hz hn).quot B (Option (Fin n)) _ x ?_ (fun l => ?_) hx
  · rw [Fintype.card_option, Fintype.card_fin]
    exact (Nat.add_le_add_right hn 1).trans ((by omega : a + 1 ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _))
  · cases l with
    | none => exact hy
    | some j => exact alg_of_size_mono2 hB (ProofSteps.IntegralityTransfer.coordinate_small z j)

theorem div_coordinate_small (hG : ShiftChainCondition a G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n) {b : ℕ} {x : K}
    (hx : AlgOfSize2 b z x) : AlgOfSize2 (G^[3] b) z (x / z i) := by
  obtain ⟨-, -, -, -, hBoundE2, -⟩ := hG.independence3 (ProofSteps.IntegralityTransfer.toIndependentFamily z hz) b x x hx hx
  obtain ⟨-, -, -, hinv, -⟩ := hG.independence3 (ProofSteps.IntegralityTransfer.toIndependentFamily z hz) (G b) (z i) (z i) (hBoundE2 i) (hBoundE2 i)
  have hb : b ≤ G (G b) := hG.le_growth_iterate 2 b
  obtain ⟨-, hmul, -⟩ := hG.independence3 (ProofSteps.IntegralityTransfer.toIndependentFamily z hz) (G (G b)) x (z i)⁻¹
    (alg_of_size_mono2 hb hx) hinv
  rw [div_eq_mul_inv]
  exact hmul

theorem coordinate_div_small (hG : ShiftChainCondition a G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n) {b : ℕ} {x : K}
    (hx : AlgOfSize2 b z x) : AlgOfSize2 (G^[3] b) z (z i / x) := by
  obtain ⟨-, -, -, hinv, hBoundE2, -⟩ := hG.independence3 (ProofSteps.IntegralityTransfer.toIndependentFamily z hz) b x x hx hx
  obtain ⟨-, hmul, -⟩ := hG.independence3 (ProofSteps.IntegralityTransfer.toIndependentFamily z hz) (G b) (z i) x⁻¹ (hBoundE2 i) hinv
  rw [div_eq_mul_inv]
  exact alg_of_size_mono2 (hG.mono (hG.le_growth_iterate 1 (G b))) hmul

variable {O : ValuationSubring K} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

theorem div_coordinate_mem (hG : ShiftChainCondition a G) (hz : AlgebraicIndependent ℚ z) (hD : isDualDerivationBasis D z) {b : ℕ}
    (hDerivMem23 : ∀ x ∈ O, AlgOfSize2 (G^[3] b) z x → ∀ j, D j x ∈ O) {x : K} (hxv : O.valuation x < 1)
    (hx : AlgOfSize2 b z x) : x / z i ∈ O := by
  by_contra hq
  have hx0 : x ≠ 0 := by rintro rfl; simp at hq
  have hu : z i / x ∈ O := by
    rcases O.mem_or_inv_mem (x / z i) with h | h
    · exact absurd h hq
    · rwa [inv_div] at h
  have hu1 : O.valuation (z i / x) < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hu) fun h1 => hq ?_
    rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
  have hxMem22 : x ∈ O := (O.valuation_le_one_iff x).1 hxv.le
  have h1 : D i (x * (z i / x)) = x * D i (z i / x) + z i / x * D i x := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hxz : x * (z i / x) = z i := by field_simp
  rw [hxz, hD i i, if_pos rfl] at h1
  have hlt : O.valuation (x * D i (z i / x) + z i / x * D i x) < 1 :=
    Valuation.map_add_lt _
      (ProofSteps.IntegralityTransfer.valuation_mul_lt_one_of_mem_right hxv (hDerivMem23 _ hu (coordinate_div_small hG hz i hx) i))
      (ProofSteps.IntegralityTransfer.valuation_mul_lt_one_of_mem_right hu1 (hDerivMem23 x hxMem22 (alg_of_size_mono2 (hG.le_growth_iterate 3 b) hx) i))
  rw [← h1, map_one] at hlt
  exact lt_irrefl _ hlt

theorem adapted_of_small_derivatives (hG : ShiftChainCondition a G) (hUnitDrop : DerivativeUnitDrop) (hT : IsTranscendenceBasis ℚ z) (hn : n ≤ a)
    (hD : isDualDerivationBasis D z) (hc : ContainsCoords O z) (hi : O.valuation (z i) < 1) {h : ℕ}
    (hDerivMem23 : ∀ x ∈ O, AlgOfSize2 (G^[3] (G (h * h + h + 2))) z x → ∀ j, D j x ∈ O) : isCoordinateDivisorialAt h O z i := by
  have hz : AlgebraicIndependent ℚ z := hT.1
  refine ⟨hc, hi, fun c hbc hdvd => ?_⟩
  have hsplit : aeval z c = z i * aeval z (divMonomial c (Finsupp.single i 1)) +
      aeval z (modMonomial c (Finsupp.single i 1)) := by
    conv_lhs => rw [← divMonomial_add_modMonomial_single c i]
    rw [map_add, map_mul, aeval_X]
  have hr1 : O.valuation (aeval z (modMonomial c (Finsupp.single i 1))) = 1 := by
    by_contra hNonzero
    have hlt := lt_of_le_of_ne ((O.valuation_le_one_iff _).2
      (ProofSteps.IntegralityTransfer.aeval_mem_of_contains_coords hc (modMonomial c (Finsupp.single i 1)))) hNonzero
    have hr0 : modMonomial c (Finsupp.single i 1) ≠ 0 := fun h0 => hdvd (X_dvd_iff_modMonomial_eq_zero.2 h0)
    obtain ⟨p, j, hp, hj, hPj, hpd⟩ :=
      hUnitDrop K O n h z _ hc hr0 (ProofSteps.IntegralityTransfer.bounded_mod_monomial i hbc) hlt
    have hji : j ≠ i := by rintro rfl; exact ProofSteps.IntegralityTransfer.not_mem_vars_mod_monomial c j hj
    have hx : AlgOfSize2 (G (h * h + h + 2)) z (aeval z p) :=
      aeval_small hG hT hn (by omega) (polynomial_bound_mono (by omega) hp)
    have hq := div_coordinate_mem (i := i) hG hz hD hDerivMem23 hPj hx
    have hd := hDerivMem23 _ hq (div_coordinate_small hG hz i hx) j
    have heq : D j (aeval z p) = z i * D j (aeval z p / z i) := by
      have hp' : aeval z p = z i * (aeval z p / z i) := by field_simp [hz.ne_zero i]
      conv_lhs => rw [hp']
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD j i, if_neg hji, mul_zero, add_zero]
    rw [← ProofSteps.IntegralityTransfer.derivation_aeval_eq_aeval_pderiv hD j p, heq] at hpd
    exact (ProofSteps.IntegralityTransfer.valuation_mul_lt_one_of_mem_right hi hd).ne hpd
  rw [hsplit, (O.valuation).map_add_eq_of_lt_right (by
    rw [hr1]; exact ProofSteps.IntegralityTransfer.valuation_mul_lt_one_of_mem_right hi (ProofSteps.IntegralityTransfer.aeval_mem_of_contains_coords hc _)), hr1]

end IntegralityTransfer

open ArithmeticCore.EffectiveTranscendence.IntegralityTransfer in
theorem integrality_transfer : IntegralityTransfer := by
  intro hUnitDrop hFApplied hOrderBound hWeightStep hAD hAdjoinRoot hComp a G G' hEnergy hRepr g K _ _ O n z D i hSpan hD hc hi hDerivMem23
  have hG : ShiftChainCondition a G := hEnergy.1
  have hT : IsTranscendenceBasis ℚ z := hSpan.1
  have hn : n ≤ a := hSpan.2.1
  have hz : AlgebraicIndependent ℚ z := hT.1
  have hzi : z i ≠ 0 := hz.ne_zero i
  have hIterMono : ∀ {m m' : ℕ}, m ≤ m' → G^[m] g ≤ G^[m'] g := fun hm => hG.iterate_mono_in_count hm le_rfl
  have star : ∀ m ≤ 99, ∀ x ∈ O, AlgOfSize2 (G^[m] g) z x → ∀ j, D j x ∈ O :=
    fun m hm x hx hs => hDerivMem23 x hx (alg_of_size_mono2 ((hIterMono hm).trans (hEnergy.2 g)) hs)
  obtain ⟨y, W, hgen, hW, hy⟩ := hRepr g K n z hSpan
  have hCompAll := fun k => hComp K n (G g) k z D i y W hD hgen hW
  have hTwoLeG : 2 ≤ G g := (hG.val_add_le g).trans' (by omega)
  have hg1 : G g ≤ a + G^[1] g := Nat.le_add_left _ _
  have h4 : 4 * G g ≤ G^[2] g := by
    have h : 4 * (G g * 0 + G g + 0 + 1) ≤ G^[2] g := hG.arithmetic_bounds_le_next_iterate hg1 (Nat.zero_le _)
    omega
  have hN : G (4 * G g) ≤ G^[3] g := hG.growth_le_step h4
  have hde : AlgOfSize2 (G (4 * G g)) z (evalRelation z y W.derivative) :=
    small_of_quotient hG hT hn (by omega) (alg_of_size_mono2 (by omega) hy) (hCompAll 0).2
  have hIterSize : ∀ k ≤ G (4 * G g) + 1, AlgOfSize2 (G^[7] g) z ((D i)^[k] y) := by
    intro k hk
    have hSumLeFourth : a + G^[3] g + 2 ≤ G^[4] g := add_two_le_growth hG 3 g
    have hGFour : G g ≤ G^[4] g := hIterMono (m := 1) (m' := 4) (by norm_num)
    have hGLeAFourth : G g ≤ a + G^[4] g := hGFour.trans (Nat.le_add_left _ _)
    have hKLe : k + 1 ≤ a + G^[4] g := by omega
    have h5 : 4 * (G g * (k + 1) + G g + (k + 1) + 1) ≤ G^[5] g := hG.arithmetic_bounds_le_next_iterate hGLeAFourth hKLe
    have hPowLeSixth : (2 * (G g + k + 1)) ^ 4 ≤ G^[6] g := hG.twice_pow_le (by omega)
    have hCubeLeQuartic : 30 * (G g + k + 1) ^ 3 ≤ (2 * (G g + k + 1)) ^ 4 := by
      have ht : 2 ≤ G g + k + 1 := by omega
      generalize G g + k + 1 = t at ht ⊢
      calc 30 * t ^ 3 ≤ 16 * t * t ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (2 * t) ^ 4 := by ring
    have h7 : G (30 * (G g + k + 1) ^ 3) ≤ G^[7] g := hG.growth_le_step (hCubeLeQuartic.trans hPowLeSixth)
    have hX : G g + k + 1 ≤ 30 * (G g + k + 1) ^ 3 :=
      (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
    exact alg_of_size_mono2 h7 (small_of_quotient hG hT hn (by omega) (alg_of_size_mono2 (by omega) hy) (hCompAll k).1)
  have hIterTwelve : G^[3] (G (G^[7] g * G^[7] g + G^[7] g + 2)) ≤ G^[12] g := by
    have h1 : 4 * (G^[7] g * G^[7] g + G^[7] g + G^[7] g + 1) ≤ G^[8] g :=
      hG.arithmetic_bounds_le_next_iterate (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    have h2 : G (G^[7] g * G^[7] g + G^[7] g + 2) ≤ G^[9] g := hG.growth_le_step (by omega)
    have e : G^[3] (G^[9] g) = G^[12] g := (Function.iterate_add_apply G 3 9 g).symm
    exact (hG.mono.iterate 3 h2).trans e.le
  have hFinal : isCoordinateDivisorialAt (G^[7] g) O z i :=
    adapted_of_small_derivatives hG hUnitDrop hT hn hD hc hi fun x hx hs => star 12 (by norm_num) x hx (alg_of_size_mono2 hIterTwelve hs)
  obtain ⟨O', hOPrime, hunit⟩ := hWeightStep K O n z i hz hc hi
  have hc' : ContainsCoords O' z := (hOPrime 0).1
  have step : ∀ a ∈ O, AlgOfSize2 (G^[7] g) z a → a ∈ O' := fun a ha hs =>
    ProofSteps.IntegralityTransfer.mem_of_adapted hFApplied hz hFinal hc' hunit ha hs
  have hYMem : y ∈ O := ProofSteps.IntegralityTransfer.mem_of_monic_root (aeval z).toRingHom
    (fun r => ProofSteps.IntegralityTransfer.aeval_mem_of_contains_coords hc r) hgen.1 (show W.eval₂ (aeval z).toRingHom y = 0 from hgen.2.1)
  have hIterMem : ∀ k ≤ G (4 * G g) + 1, (D i)^[k] y ∈ O := by
    intro k hk
    induction k with
    | zero => exact hYMem
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact star 7 (by norm_num) _ (ih (by omega)) (hIterSize k (by omega)) i
  have hGSeven : G g ≤ G^[7] g := hIterMono (m := 1) (by norm_num)
  have hYMemPrime : y ∈ O' := step y hYMem (alg_of_size_mono2 hGSeven hy)
  have hDerivMem : W.derivative.eval₂ (aeval z).toRingHom y ∈ O' :=
    ProofSteps.IntegralityTransfer.eval₂_mem (aeval z).toRingHom
      (fun r => ProofSteps.IntegralityTransfer.aeval_mem_of_contains_coords hc' r) W.derivative hYMemPrime
  have hquot := (hOrderBound K O' n (G (4 * G g)) z i _ hz (hOPrime _) hde hgen.2.2.1).1 hDerivMem
  refine ⟨O', hAD K O' n z i hzi hOPrime,
    hAdjoinRoot K O' n (G (4 * G g)) z D i y W hT hD hOPrime hgen hquot (fun k hk => step _ (hIterMem k hk) (hIterSize k hk)),
    fun x hx => ⟨fun hxMem22 => step x hxMem22 (alg_of_size_mono2 (hG.le_growth_iterate 7 g) hx), fun hxv => ?_⟩⟩
  have hq : x / z i ∈ O := div_coordinate_mem hG hz hD (fun x hx hs => star 3 (by norm_num) x hx hs) hxv hx
  have hq' : x / z i ∈ O' := step _ hq (alg_of_size_mono2 (hIterMono (by norm_num)) (div_coordinate_small hG hz i hx))
  have hxz : x = z i * (x / z i) := by field_simp
  rw [hxz]
  exact ProofSteps.IntegralityTransfer.valuation_mul_lt_one_of_mem_right (hOPrime 0).2.1 hq'

end ArithmeticCore.EffectiveTranscendence
