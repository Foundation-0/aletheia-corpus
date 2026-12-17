/- Reading edition
Combines stabilization of specialized derivative spans, local span reconstruction, and
explicit height estimates to establish a first integral relation.
-/

module
public import P.Vojta.D.DerivativeSpanHeightsAndFirstIntegrals

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open Fintype (card)

private lemma basis_height_bound_nonneg {ν : Type} [Fintype ν] {W : Submodule ℚ (ν → ℚ)} {b : ℝ}
    (hW : HasBasisHeightBound W b) : 0 ≤ b := by
  obtain ⟨m, B, -, -, hB⟩ := hW
  exact le_trans (by unfold maximalMinorLogHeight; exact logHeight_nonneg _) hB

private lemma basis_height_bound_mono {ν : Type} [Fintype ν] {W : Submodule ℚ (ν → ℚ)} {b b' : ℝ}
    (hW : HasBasisHeightBound W b) (hb : b ≤ b') : HasBasisHeightBound W b' := by
  obtain ⟨m, B, h1, h2, h3⟩ := hW
  exact ⟨m, B, h1, h2, h3.trans hb⟩

private lemma basis_height_bound_bot {ν : Type} [Fintype ν] {b : ℝ} (hb : 0 ≤ b) :
    HasBasisHeightBound (⊥ : Submodule ℚ (ν → ℚ)) b := by
  refine ⟨0, 0, linearIndependent_empty_type, ?_, ?_⟩
  · simp [Set.range_eq_empty]
  · unfold maximalMinorLogHeight
    rw [logHeight_eq_zero_of_subsingleton]
    exact hb

private lemma specialized_derivative_span_zero (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K) :
    𝒢.specializedDerivativeSpan v Ψ 0 = ⊥ := by
  unfold Germ.specializedDerivativeSpan
  simp

private lemma specialized_derivative_span_mono (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (Ψ : ν → 𝒢.K)
    {i j : ℕ} (hij : i ≤ j) : 𝒢.specializedDerivativeSpan v Ψ i ≤ 𝒢.specializedDerivativeSpan v Ψ j := by
  unfold Germ.specializedDerivativeSpan
  apply Submodule.span_mono
  rintro x ⟨ℓ, hℓ, rfl⟩
  exact ⟨ℓ, lt_of_lt_of_le hℓ hij, rfl⟩

private lemma specialization_mem_derivative_span_one (𝒢 : Germ ℚ) {κ ν : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (Ψ : ν → 𝒢.K) : 𝒢.z.val ∘ Ψ ∈ 𝒢.specializedDerivativeSpan v Ψ 1 :=
  Submodule.subset_span ⟨[], by simp, rfl⟩

private lemma local_span_reconstruction_extend (𝒢 : Germ ℚ) {ι ι' κ ν : Type} [Fintype ν] (g : ι → 𝒢.K)
    (F : ι' → 𝒢.K) (e : ι → ι') (he : ∀ k, F (e k) = g k) (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (Ψ : ν → 𝒢.K) (j : ℕ) (hg : 𝒢.HasLocalSpanReconstruction g v Ψ j) : 𝒢.HasLocalSpanReconstruction F v Ψ j := by
  intro w
  obtain ⟨m, b, Q, h1, h2, h3, h4, h5⟩ := hg w
  refine ⟨m, b, Q, h1, h2, h3, fun i l => ?_, h5⟩
  obtain ⟨k, c, hk, hw⟩ := h4 i l
  exact ⟨e k, c, by rw [he]; exact hk, by rw [he]; exact hw⟩

private lemma exists_adjacent_eq_of_mono_submodules {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (O : ℕ → Submodule ℚ V) (hmono : ∀ i j, i ≤ j → O i ≤ O j) (h1 : O 1 ≠ ⊥) :
    ∃ j, 1 ≤ j ∧ j ≤ Module.finrank ℚ V ∧ O j = O (j + 1) := by
  by_contra hno
  push Not at hno
  have key : ∀ t, t ≤ Module.finrank ℚ V → t + 1 ≤ Module.finrank ℚ (O (t + 1)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact Nat.pos_of_ne_zero fun h => h1 (Submodule.finrank_eq_zero.mp h)
    | succ t ih =>
      intro ht
      have hlt : O (t + 1) < O (t + 1 + 1) :=
        lt_of_le_of_ne (hmono _ _ (by omega)) (hno (t + 1) (by omega) ht)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have := key _ le_rfl
  have := Submodule.finrank_le (O (Module.finrank ℚ V + 1))
  omega

private lemma four_mul_add_eight_le_two_pow (A : ℕ) (hA : 4 ≤ A) : 4 * A + 8 ≤ 2 ^ (A + 1) := by
  induction A, hA using Nat.le_induction with
  | base => norm_num
  | succ A hA ih =>
    rw [pow_succ]
    linarith

private lemma quartic_lt_specialization_bound (A L' X : ℕ) (J : ℝ) (hA : 4 ≤ A) (hALeL3 : A ≤ L') (hX : 2 ≤ X)
    (hIndexJ : ((2 ^ size L' : ℕ) : ℝ) * Real.log X ≤ J) : 100 * (A : ℝ) ^ 4 < J := by
  have h1 : A < 2 ^ A := Nat.lt_two_pow_self
  have h2 : 4 * A + 8 ≤ 2 ^ (A + 1) := four_mul_add_eight_le_two_pow A hA
  have h3 : 2 ^ (A + 1) ≤ 2 ^ 2 ^ A := Nat.pow_le_pow_right (by norm_num) h1
  have h4 : 2 ^ 2 ^ A ≤ size L' := by
    unfold size
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hALeL3)
  have h5 : 200 * A ^ 4 ≤ 2 ^ size L' := by
    calc 200 * A ^ 4 ≤ 2 ^ 8 * (2 ^ A) ^ 4 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1.le 4)
      _ = 2 ^ (4 * A + 8) := by ring
      _ ≤ 2 ^ size L' := Nat.pow_le_pow_right (by norm_num) (le_trans h2 (h3.trans h4))
  have hLogTwo : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLogTwoLeLogX : Real.log 2 ≤ Real.log X :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h6 : 200 * (A : ℝ) ^ 4 ≤ ((2 ^ size L' : ℕ) : ℝ) := by exact_mod_cast h5
  have hAPos : (0 : ℝ) < A := by
    have : (4 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have h7 : 200 * (A : ℝ) ^ 4 * Real.log X ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right h6 (by linarith)) hIndexJ
  have hLt : 100 * (A : ℝ) ^ 4 < 200 * A ^ 4 * Real.log X := by nlinarith [pow_pos hAPos 4]
  linarith

private lemma auxiliary_height_costs_lt_bound (A n h k r : ℕ) (J : ℝ) (hA : 16 ≤ A) (hn : 2 ≤ n) (hnA : n ≤ A) (hh : h ≤ A)
    (hKPos9 : 0 < k) (hk : k ≤ A) (hr : r ≤ A) (hIndexJ : 100 * (A : ℝ) ^ 4 < J) :
    0 ≤ Real.log n + r * Real.log 12 ∧
      (k : ℝ) * ((2 * h * k + 1) * (Real.log n + r * Real.log 12) + 2 * n) < J ∧
      3 * (n : ℝ) ^ 2 ≤ J ∧ Real.log n + r * Real.log 12 < J / k := by
  have hSixteen : (16 : ℝ) ≤ A := by exact_mod_cast hA
  have hnR : (n : ℝ) ≤ A := by exact_mod_cast hnA
  have hnReal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hhLe : (h : ℝ) ≤ A := by exact_mod_cast hh
  have hkLe : (k : ℝ) ≤ A := by exact_mod_cast hk
  have hrR : (r : ℝ) ≤ A := by exact_mod_cast hr
  have hkPos : (0 : ℝ) < k := by exact_mod_cast hKPos9
  have hANonneg : (0 : ℝ) ≤ A := by linarith
  have hLogLeSelf : Real.log n ≤ n := Real.log_le_self (Nat.cast_nonneg _)
  have hLogNonneg : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hLog12Le : Real.log 12 ≤ 12 := Real.log_le_self (by norm_num)
  have hLogTwelveNonneg : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  generalize hS : Real.log n + r * Real.log 12 = S
  have hS0 : 0 ≤ S := hS ▸ add_nonneg hLogNonneg (mul_nonneg (Nat.cast_nonneg _) hLogTwelveNonneg)
  have hSA : S ≤ 13 * A := by
    have := mul_le_mul hrR hLog12Le hLogTwelveNonneg hANonneg
    linarith
  have hA2 : (A : ℝ) ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hA4Nonneg : (0 : ℝ) ≤ A ^ 4 := by positivity
  have hKMulLt : (k : ℝ) * ((2 * h * k + 1) * S + 2 * n) < J := by
    have e0 : (h : ℝ) * k ≤ A * A := mul_le_mul hhLe hkLe (Nat.cast_nonneg _) hANonneg
    have e1 : (2 * h * k + 1 : ℝ) ≤ 2 * A * A + 1 := by linarith only [e0]
    have e2 : (2 * h * k + 1 : ℝ) * S ≤ (2 * A * A + 1) * (13 * A) :=
      mul_le_mul e1 hSA hS0 (by positivity)
    have hKSizeLe : (k : ℝ) * ((2 * h * k + 1) * S + 2 * n) ≤ A * ((2 * A * A + 1) * (13 * A) + 2 * A) :=
      mul_le_mul hkLe (by linarith only [e2, hnR]) (by positivity) hANonneg
    have hExpand23 : (A : ℝ) * ((2 * A * A + 1) * (13 * A) + 2 * A) = 26 * A ^ 4 + 15 * A ^ 2 := by ring
    linarith only [hKSizeLe, hExpand23, hA2, hA4Nonneg, hIndexJ]
  refine ⟨hS0, hKMulLt, ?_, ?_⟩
  · have : (n : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 := by gcongr
    linarith only [this, hA2, hA4Nonneg, hIndexJ]
  · rw [lt_div_iff₀ hkPos]
    have hKMulLe2 : (k : ℝ) * S ≤ k * ((2 * h * k + 1) * S + 2 * n) := by
      apply mul_le_mul_of_nonneg_left _ hkPos.le
      have : 0 ≤ (2 * h * k : ℝ) * S := by positivity
      linarith only [this, hnReal]
    linarith only [hKMulLe2, hKMulLt]

theorem assemble_first_integral_relation : FirstIntegralRelationAssembly := by
  intro hD hSizeAux hIB hCMul exists_approximation hSR 𝒢 a a' k h j₀ X L r J ι ν _ _ f v Ψ hk hka ha' hjPowHalf hhk hReduction hRescaledFiber
    hSizeLe23 hli hcomm hPsiData hPhiBound5
  classical
  obtain ⟨hsA, hALeL3, hXBound, hX2, -⟩ := id hReduction
  obtain ⟨hLarge, hDL⟩ := (hSizeAux ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ hReduction
  have hjZeroOne : 1 ≤ j₀ := by omega
  have hOneLeJPow : 1 ≤ j₀ ^ r := Nat.one_le_pow _ _ hjZeroOne
  have hn2 : 2 ≤ card ν := by omega
  have hOneLeCardPow : 1 ≤ card ν ^ 6 := Nat.one_le_pow _ _ (by omega)
  have hnA : card ν ≤ a' := hPsiData.1
  have hSixteenLe : 16 * (h + 1) ≤ 16 * card ν ^ 6 * (h + 1) := by
    calc 16 * (h + 1) = 16 * 1 * (h + 1) := by ring
      _ ≤ 16 * card ν ^ 6 * (h + 1) := by gcongr
  have hhLeA : h ≤ a' := by omega
  have hkLeA : k ≤ a' := by omega
  have haPrimeLarge : 16 ≤ a' := by omega
  have hnn : card ν ≤ card ν ^ 6 := by
    calc card ν = card ν ^ 1 := (pow_one _).symm
      _ ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h6 : 16 * card ν ^ 6 ≤ 16 * card ν ^ 6 * (h + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hnlt : card ν < a' := by omega
  have hCardPowLeA : 4 * card ν ^ 4 ≤ a' := by
    have : card ν ^ 4 ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hrLeA : r ≤ a' := by
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    have := hRescaledFiber.1.1
    omega
  have hWeightMono : ∀ i ≤ 6, endpointCutWeight a' i ≤ endpointCutWeight a' 6 := fun i hi => by
    unfold endpointCutWeight
    exact Nat.pow_le_pow_right (by omega) hi
  have hWeightSumLe3 : endpointCutWeight a' 5 + endpointCutWeight a' 2 ≤ endpointCutWeight a' 6 := by
    unfold endpointCutWeight
    generalize hB' : 1000 * (a' + 1) = B
    have hB : 2 ≤ B := by omega
    have hBSqLeB5 : B ^ 2 ≤ B ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    calc B ^ 5 + B ^ 2 ≤ B ^ 5 * 2 := by omega
      _ ≤ B ^ 5 * B := Nat.mul_le_mul_left _ hB
      _ = B ^ 6 := (pow_succ B 5).symm
  have ready : ∀ c k₁, c + endpointCutWeight a' k₁ ≤ endpointCutWeight a' 6 → 𝒢.Admissible4 a' X (L + c) k₁ := fun c k₁ hc =>
    (hDL a' (L + c) (L + c) hsA (by omega) (by omega)).2.1 k₁ (by omega)
  have hJLarge : 100 * (a' : ℝ) ^ 4 < J :=
    quartic_lt_specialization_bound a' (L + endpointCutWeight a' 6) X J (by omega) (by omega) hX2 hLarge
  clear hLarge
  have hReady5 : 𝒢.Admissible4 a' X L 5 := by simpa using ready 0 5 (by simpa using hWeightMono 5 (by norm_num))
  have hReady4 : 𝒢.Admissible4 a' X L 4 := by simpa using ready 0 4 (by simpa using hWeightMono 4 (by norm_num))
  have hLocalFive : 𝒢.Admissible4 a' X (L + endpointCutWeight a' 5) 2 := ready _ 2 hWeightSumLe3
  have hWeight5Le6 : endpointCutWeight a' 5 ≤ endpointCutWeight a' 6 := hWeightMono 5 (by norm_num)
  clear hDL hWeightMono hWeightSumLe3 ready
  have hSimplexMono : ∀ L₀ L₁ g, L₀ ≤ L₁ → 𝒢.weightedSimplex X L₀ g → 𝒢.weightedSimplex X L₁ g := fun L₀ L₁ g hL hg =>
    (hSizeAux ℚ 𝒢 a' X L₀).1 X L₁ g (by omega) le_rfl hL hg
  have hPsiSimplex : ∀ l, 𝒢.weightedSimplex X L (Ψ l) := fun l => (hPsiData.2 l).1
  have hIndBase := (hIB 𝒢 a' X L (card ν + 1) (Fin r) ν v Ψ hReady4 hnA (by omega) hSizeLe23 hPsiSimplex).1
  have : Nonempty ν := Fintype.card_pos_iff.mp (by omega)
  have hValCompNe : 𝒢.z.val ∘ Ψ ≠ 0 := fun h0 =>
    (hPsiData.2 (Classical.arbitrary ν)).2 (congrFun h0 (Classical.arbitrary ν))
  obtain ⟨hS0, hKMulLt, hSizeEstimate6, hJBound⟩ := auxiliary_height_costs_lt_bound a' (card ν) h k r J haPrimeLarge hn2 hnA hhLeA hk hkLeA hrLeA hJLarge
  have hHeightNonneg : 0 ≤ (card ν : ℝ) * h * J + card ν ^ 2 := by
    have : 0 < J := by linarith only [hSizeEstimate6, show (0:ℝ) < card ν ^ 2 by positivity]
    positivity
  have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
  have step : ∀ j ≤ card ν,
      (∀ i ≤ j, HasBasisHeightBound (𝒢.specializedDerivativeSpan v Ψ i) ((card ν : ℝ) * h * J + card ν ^ 2)) →
      ¬ 𝒢.HasExtensionWitness a' X (L + endpointCutWeight a' 6) J f v (J / k) →
      HasBasisHeightBound (𝒢.specializedDerivativeSpan v Ψ (j + 1)) ((card ν : ℝ) * h * J + card ν ^ 2) ∧
        𝒢.specializedDerivativeSpan v Ψ (j + 1) ≠ ⊤ := by
    intro j hj hS hno
    have hch := fun i : Fin (j + 1) => hCMul 𝒢 a' X L i ((card ν : ℝ) * h * J + card ν ^ 2)
      (Fin r) ν v Ψ hReady5 hCardPowLeA (by have := i.isLt; omega) hSizeLe23 hPsiSimplex (hS i (by have := i.isLt; omega))
    choose N g hgU hGH2 hChart17 using hch
    let e := Fintype.equivFin (Σ i : Fin (j + 1), Fin (N i))
    let f' : Fin (card (Σ i : Fin (j + 1), Fin (N i))) → 𝒢.K := fun m => g (e.symm m).1 (e.symm m).2
    have hcard : card (Σ i : Fin (j + 1), Fin (N i)) ≤ (j + 1) * (4 * card ν ^ 4) := by
      rw [Fintype.card_sigma]
      calc ∑ i, card (Fin (N i)) ≤ ∑ _i : Fin (j + 1), 4 * card ν ^ 4 :=
            Finset.sum_le_sum fun i _ => (hgU i).1
        _ = (j + 1) * (4 * card ν ^ 4) := by simp
    have hCardSigmaLe : card (Σ i : Fin (j + 1), Fin (N i)) ≤ 8 * card ν ^ 5 := by
      have hExpand23 : (j + 1) * (4 * card ν ^ 4) ≤ (2 * card ν) * (4 * card ν ^ 4) :=
        Nat.mul_le_mul_right _ (by omega)
      have hKMulLe2 : 2 * card ν * (4 * card ν ^ 4) = 8 * card ν ^ 5 := by ring
      omega
    have hPointsGood : ∀ x, 𝒢.weightedSimplex X (L + endpointCutWeight a' 5) (Sum.elim f f' x) := by
      rintro (l | m)
      · exact hSimplexMono _ _ _ (by omega) (hRescaledFiber.1.2 l).1
      · exact ((hgU (e.symm m).1).2 (e.symm m).2).1
    have hSumValNeZero : ∀ x, 𝒢.z.val (Sum.elim f f' x) ≠ 0 := by
      rintro (l | m)
      · exact (hRescaledFiber.1.2 l).2
      · exact ((hgU (e.symm m).1).2 (e.symm m).2).2
    have hJNonneg : 0 ≤ J := by linarith only [hSizeEstimate6, show (0 : ℝ) ≤ card ν ^ 2 by positivity]
    have hCombined : 𝒢.HeightBoundedValues a' X (L + endpointCutWeight a' 6) J (Sum.elim f f') := by
      refine ⟨⟨?_, fun x => ⟨hSimplexMono _ _ _ (by omega) (hPointsGood x), hSumValNeZero x⟩⟩, ?_⟩
      · rw [Fintype.card_sum, Fintype.card_fin]
        have := hRescaledFiber.1.1
        have : card ν ^ 5 ≤ card ν ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
        omega
      · rw [Fintype.sum_sum_type]
        have h1 := hRescaledFiber.2
        have h2 : ∑ m, logHeight₁ (𝒢.z.val (f' m)) ≤ (card (Σ i : Fin (j + 1), Fin (N i)) : ℝ) *
            ((card ν : ℝ) * h * J + card ν ^ 2 + 5 * card ν ^ 3) := by
          calc ∑ m, logHeight₁ (𝒢.z.val (f' m)) ≤ ∑ _m : Fin (card (Σ i : Fin (j + 1), Fin (N i))),
                ((card ν : ℝ) * h * J + card ν ^ 2 + 5 * card ν ^ 3) :=
                Finset.sum_le_sum fun m _ => hGH2 (e.symm m).1 (e.symm m).2
            _ = _ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hc : (card (Σ i : Fin (j + 1), Fin (N i)) : ℝ) ≤ 8 * card ν ^ 5 := by
          exact_mod_cast hCardSigmaLe
        have hSumNonneg : (0 : ℝ) ≤ card ν * h * J + card ν ^ 2 + 5 * card ν ^ 3 := by positivity
        have p1 := mul_le_mul_of_nonneg_right hc hSumNonneg
        have hMulLe : (16 : ℝ) * card ν ^ 6 * (3 * card ν ^ 2) ≤ 16 * card ν ^ 6 * J :=
          mul_le_mul_of_nonneg_left hSizeEstimate6 (by positivity)
        have hPow7Le8 : (card ν : ℝ) ^ 7 ≤ card ν ^ 8 :=
          pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ card ν by omega)) (by norm_num)
        have hProdNonneg : (0 : ℝ) ≤ card ν ^ 6 * h * J := by positivity
        have haPrimeReal : (a : ℝ) + 16 * card ν ^ 6 * (h + 1) ≤ a' := by exact_mod_cast ha'
        have hScaled := mul_le_mul_of_nonneg_right haPrimeReal hJNonneg
        simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
        linarith only [h1, h2, p1, hMulLe, hPow7Le8, hProdNonneg, hScaled]
    have hStages : ∀ i ≤ j, 𝒢.HasLocalSpanReconstruction (Sum.elim f f') v Ψ i := by
      intro i hi
      refine local_span_reconstruction_extend 𝒢 (g ⟨i, by omega⟩) (Sum.elim f f')
        (fun p => Sum.inr (e ⟨⟨i, by omega⟩, p⟩)) (fun p => ?_) v Ψ i (hChart17 ⟨i, by omega⟩)
      simp only [f', Sum.elim_inr]
      rw [Equiv.symm_apply_apply]
    have hRowIndep : LinearIndependent ℚ (𝒢.derivationEvalMatrix v (Sum.elim f f')).row := by
      apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ (Sum.inl : ι → ι ⊕ _))
      exact hli
    rcases hD (ι ⊕ Fin (card (Σ i : Fin (j + 1), Fin (N i)))) (Fin r) (𝒢.z.val ∘ Sum.elim f f')
      (𝒢.derivationEvalMatrix v (Sum.elim f f')) (Real.exp (J / k)) (fun x => hSumValNeZero x) hRowIndep (Real.exp_pos _)
      with hLeft17 | hSB
    · exact (hno ⟨_, f', hCombined, hLeft17⟩).elim
    have hMemNonzero : ∀ x, Sum.elim f f' x ∈ 𝒢.z.A ∧ 𝒢.z.val (Sum.elim f f' x) ≠ 0 ∧
        ∀ i, v i (Sum.elim f f' x) ∈ 𝒢.z.A := fun x =>
      ⟨(hPointsGood x).1, hSumValNeZero x, fun i => ((hSizeAux ℚ 𝒢 a' X (L + endpointCutWeight a' 5)).2.2.2.2.2.1 _ (v i) hLocalFive
        (hPointsGood x) fun t => hSimplexMono _ _ _ (by omega) (hSizeLe23.2 i t)).1⟩
    have hIteratedMem : ∀ ℓ : List (Fin r), ℓ.length ≤ j → ∀ l, iteratedDeriv2 v ℓ (Ψ l) ∈ 𝒢.z.A :=
      fun ℓ hℓ l => (hIndBase ℓ (by omega) l).1
    obtain ⟨p, hp, hApprox⟩ := exists_approximation 𝒢 j _ (Fin r) ν (Sum.elim f f') v Ψ
      (12 ^ card (Fin r) / Real.exp (J / k)) hMemNonzero hIteratedMem hStages (by positivity) hcomm hValCompNe hSB
    have hCardNeZero : (card ν : ℝ) ≠ 0 := by exact_mod_cast (show card ν ≠ 0 by omega)
    have hLogEq : Real.log (card ν * (12 ^ card (Fin r) / Real.exp (J / k))) =
        (Real.log (card ν) + r * Real.log 12) - J / k := by
      rw [Fintype.card_fin, Real.log_mul hCardNeZero (by positivity), Real.log_div (by positivity)
        (by positivity), Real.log_pow, Real.log_exp]
      ring
    rw [hLogEq] at hApprox
    have hm : Module.finrank ℚ (𝒢.specializedDerivativeSpan v Ψ (j + 1)) ≤ card ν :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℚ)
    have hlh : (Module.finrank ℚ (𝒢.specializedDerivativeSpan v Ψ (j + 1)) : ℝ) * logHeight (𝒢.z.val ∘ Ψ) ≤
        card ν * (h * J) := by
      calc _ ≤ (Module.finrank ℚ (𝒢.specializedDerivativeSpan v Ψ (j + 1)) : ℝ) * (h * J) :=
            mul_le_mul_of_nonneg_left hPhiBound5 (Nat.cast_nonneg _)
        _ ≤ card ν * (h * J) := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)
    have hpS : (p : ℝ) * (Real.log (card ν) + r * Real.log 12 - J / k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith only [hJBound])
    refine ⟨basis_height_bound_mono hApprox (by linarith only [hlh, hpS]), fun htop => ?_⟩
    have hmn : Module.finrank ℚ (𝒢.specializedDerivativeSpan v Ψ (j + 1)) = card ν := by
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]
    have hp' := hp j₀
    rw [hmn, Fintype.card_fin] at hp'
    have h2p : card ν * (2 * h * k + 1) ≤ 2 * p := by
      have hCardLeTwice : card ν ≤ 2 * (card ν - j₀ ^ r) := by
        generalize j₀ ^ r = t at hjPowHalf ⊢
        omega
      calc card ν * (2 * h * k + 1) ≤ card ν * j₀ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hhk)
        _ ≤ 2 * (card ν - j₀ ^ r) * j₀ := Nat.mul_le_mul_right _ hCardLeTwice
        _ = 2 * ((card ν - j₀ ^ r) * j₀) := by ring
        _ ≤ 2 * p := Nat.mul_le_mul_left _ hp'
    have hnn := basis_height_bound_nonneg hApprox
    rw [hmn] at hnn
    have hnpos : (0 : ℝ) < card ν := by exact_mod_cast (show 0 < card ν by omega)
    have hTwoPReal : (card ν : ℝ) * (2 * h * k + 1) ≤ 2 * p := by exact_mod_cast h2p
    generalize hSDef10 : Real.log (card ν) + r * Real.log 12 = S at hnn hJBound hKMulLt
    have hc : 0 < J / k - S := by linarith only [hJBound]
    have h1 : (p : ℝ) * (J / k - S) ≤ card ν * h * J + card ν ^ 2 := by
      have := mul_le_mul_of_nonneg_left hPhiBound5 (Nat.cast_nonneg (card ν))
      linarith only [hnn, this]
    have h3 : (card ν : ℝ) * (2 * h * k + 1) * (J / k - S) ≤ 2 * (card ν * h * J + card ν ^ 2) := by
      have := mul_le_mul_of_nonneg_right hTwoPReal hc.le
      linarith only [this, h1]
    have h4 : (2 * h * k + 1) * (J / k - S) ≤ 2 * h * J + 2 * card ν := by
      have hDiffLe : (card ν : ℝ) * ((2 * h * k + 1) * (J / k - S)) ≤
          card ν * (2 * h * J + 2 * card ν) := by
        linarith only [h3]
      exact le_of_mul_le_mul_left hDiffLe hnpos
    have h6 := mul_le_mul_of_nonneg_left h4 hkPos.le
    have hKCancel : (k : ℝ) * (J / k) = J := by field_simp
    have h5 : (k : ℝ) * ((2 * h * k + 1) * (J / k - S)) =
        (2 * h * k + 1) * (k * (J / k)) - k * (2 * h * k + 1) * S := by
      ring
    rw [hKCancel] at h5
    linarith only [h6, h5, hKMulLt]
  by_cases hSA : 𝒢.HasExtensionWitness a' X (L + endpointCutWeight a' 6) J f v (J / k)
  · exact Or.inl hSA
  right
  have hSpanBound : ∀ j ≤ card ν, ∀ i ≤ j,
      HasBasisHeightBound (𝒢.specializedDerivativeSpan v Ψ i) ((card ν : ℝ) * h * J + card ν ^ 2) ∧ 𝒢.specializedDerivativeSpan v Ψ i ≠ ⊤ := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      obtain rfl : i = 0 := by omega
      rw [specialized_derivative_span_zero]
      exact ⟨basis_height_bound_bot hHeightNonneg, bot_ne_top⟩
    | succ j ih =>
      intro hj i hi
      have IH := ih (by omega)
      rcases Nat.lt_or_ge i (j + 1) with hi' | hi'
      · exact IH i (by omega)
      · obtain rfl : i = j + 1 := by omega
        exact step j (by omega) (fun i hi => (IH i hi).1) hSA
  have h1 : 𝒢.specializedDerivativeSpan v Ψ 1 ≠ ⊥ := fun h0 => by
    have := specialization_mem_derivative_span_one 𝒢 v Ψ
    rw [h0, Submodule.mem_bot] at this
    exact hValCompNe this
  obtain ⟨j, hj1, hjn, hStable⟩ := exists_adjacent_eq_of_mono_submodules (fun j => 𝒢.specializedDerivativeSpan v Ψ j)
    (fun i j hij => specialized_derivative_span_mono 𝒢 v Ψ hij) h1
  rw [Module.finrank_fintype_fun_eq_card] at hjn
  obtain ⟨hTriangular, hTop⟩ := hSpanBound j hjn j le_rfl
  obtain ⟨y, hy0, hsum, hy⟩ := hSR 𝒢 a' X L j _ (Fin r) ν v Ψ hReady5 hnA (by omega) (by omega) hSizeLe23
    hPsiSimplex hTriangular hStable hTop
  refine ⟨y, hy0, hsum, fun l =>
    ⟨hSimplexMono _ _ _ (by omega) (hy l).1, (hy l).2.1.trans ?_, (hy l).2.2⟩⟩
  push_cast
  linarith only [hSizeEstimate6, show (0 : ℝ) ≤ card ν ^ 2 by positivity]

end ArithmeticCore.V.AtlasAssembly
