/- Reading edition
Combines rational place estimates, exceptional prime control, differential extensions, and
bracket estimates to establish the recursive step used in volume excess induction.
-/

module
public import P.Vojta.D.DescentBudgetArithmetic
public import P.Vojta.R.RankDescentHeightEstimates
public import P.Vojta.R.ReindexingAndTripleProductBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria AtlasAssemblyReduction CutWeightBasics
open Fintype (card)

theorem assemble_volume_excess_recursion : AtlasAssemblyReduction := by
  intro hPL hB3 hEquivExt hGEstimate hG0 hFH hIntegral hSizeAux hPairNondeg hXBound2 hAdjoin hTransfer hDF hConstruction5 hCB hLargeBound hTLe 𝒢 a a' k A X L r J G Λ ι β _ _ _ f v u hk hka hInd2 hA hReduction9 hDerivSpec2 hG hInitial5 hΛ hMinimal
  obtain ⟨hSupportFiber, hFiberSpec, hHeightAux2, hInv⟩ := hDerivSpec2
  obtain ⟨θ, hTheta, hθ⟩ := hMinimal
  have hX : 2 ≤ X := hReduction9.2.2.2.1
  have hSLeA : 𝒢.s ≤ a' := hReduction9.1
  have hALeL : a' ≤ L := hReduction9.2.1
  have hLPos : 0 < L := hReduction9.2.2.1
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · exact absurd (funext fun i => i.elim0) hTheta
    · exact h
  have hSLeCard : 𝒢.s ≤ card ι := by simpa using hFiberSpec.fintype_card_le_finrank
  have hCardLeA : card ι ≤ a := hSupportFiber.1.1
  have hrs : r + card β = 𝒢.s := by simpa using hHeightAux2.2
  have hra : r ≤ a := by omega
  have hBoundChain := (up_dominates_budget_terms hra hka).trans hInd2
  obtain ⟨h4, hTwoALe, hPowLe⟩ : 4 ^ r ≤ a' ∧ 2 * a ≤ a' ∧
      (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ a' := by
    generalize 4 ^ r = P at hBoundChain ⊢
    generalize (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) = Q at hBoundChain ⊢
    omega
  have ha0 : 0 < a := by omega
  have hA1 : 1 ≤ A := (one_le_endpoint_cut_weight a' 10).trans hA
  have hCutLePow : endpointCutWeight a' 10 ≤ A ^ (2 * r + 3) := hA.trans (Nat.le_self_pow (by omega) A)
  have hNLeBound : ∀ N, N ≤ endpointCutWeight a' 10 → N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    (hN.trans hCutLePow).trans (Nat.le_mul_of_pos_right _ hLPos)
  have hMulLBound : ∀ N, N ≤ endpointCutWeight a' 10 → N * L ≤ A ^ (2 * r + 3) * L := fun N hN =>
    Nat.mul_le_mul_right _ (hN.trans hCutLePow)
  have hCutSucc : 1 + endpointCutWeight a' 9 ≤ endpointCutWeight a' 10 := by simpa [endpoint_cut_weight_zero] using cutWeight_add_le_succ_max a' 0 9
  have hLAddNLe : ∀ N, N ≤ endpointCutWeight a' 9 → L + N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    calc L + N ≤ L + N * L := Nat.add_le_add_left (Nat.le_mul_of_pos_right N hLPos) L
      _ = (1 + N) * L := by ring
      _ ≤ A ^ (2 * r + 3) * L := Nat.mul_le_mul_right _ ((Nat.add_le_add_left hN 1).trans (hCutSucc.trans hCutLePow))
  have hsq : ∀ N, N ≤ a' → N ^ 2 ≤ endpointCutWeight a' 10 := fun N hN =>
    have h1 : a' ≤ endpointCutWeight a' 1 := le_endpoint_cut_weight_of_one_le le_rfl
    calc N ^ 2 = N * N := sq N
      _ ≤ endpointCutWeight a' 1 * endpointCutWeight a' 1 := Nat.mul_le_mul (hN.trans h1) (hN.trans h1)
      _ = endpointCutWeight a' 2 := (endpoint_cut_weight_add a' 1 1).symm
      _ ≤ endpointCutWeight a' 10 := endpoint_cut_weight_mono_right3 a' (by norm_num)
  have hNLeJ : ∀ N, N ≤ endpointCutWeight a' 10 → (N : ℝ) ≤ J := fun N hN => nat_le_budget_of_specialization hReduction9 (hNLeBound N hN)
  have hSizeSpec := ((hSizeAux ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ hReduction9).2
  have hx : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hSupportFiber.1.2 l).2
  have hfR : ∀ l, 𝒢.weightedSimplex X L (f l) := fun l => (hSupportFiber.1.2 l).1
  have hLocalFour : 𝒢.Admissible4 a' X L 4 := (hSizeSpec a' L 0 hSLeA hALeL hLPos).2.1 4 (hLAddNLe _ (endpoint_cut_weight_mono_right3 a' (by norm_num)))
  have hDerivSpan : ∀ (germ2 : Germ ℚ) (d : Derivation ℚ germ2.K germ2.K), d ∈ Submodule.span germ2.K (Set.range germ2.D) :=
    fun germ2 d => by
      rw [(hSizeAux ℚ germ2 0 0 0).2.2.1 d]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hSumRowsIndep : LinearIndependent ℚ (𝒢.derivationEvalMatrix (Sum.elim v u) f).row :=
    linear_independent_rows_of_mem_span hSizeAux hPairNondeg hLocalFour (by simpa using hSLeA) hHeightAux2.1 (basis_derivations_bounded hSizeAux 𝒢 hX) hfR
      (fun _ => hDerivSpan 𝒢 _) hFiberSpec
  have hRowIndep : LinearIndependent ℚ (𝒢.derivationEvalMatrix v f).row := by
    rw [derivMatrix_sumElim_eq_fromRows] at hSumRowsIndep
    exact hSumRowsIndep.comp Sum.inl Sum.inl_injective
  have hng : ¬ DeterminantDecayBound (𝒢.z.val ∘ f) (emptyRowMatrix ι) (𝒢.derivationEvalMatrix v f) (2 * J) :=
    not_gap_of_rank_descent hTransfer hG0 hGEstimate hSizeAux hPairNondeg ha0
      ((hSizeSpec a L _ (hSLeCard.trans hCardLeA) (by omega) hLPos).1
        (hMulLBound _ ((endpoint_cut_weight_mono_left2 9 (by omega)).trans (endpoint_cut_weight_mono_right3 a' (by norm_num)))))
      ⟨hSupportFiber, hFiberSpec, hHeightAux2, hInv⟩ hG hInitial5
  have hConstruct := inverse_logDeriv_height_le hFH _ _ θ hx hSupportFiber.2 (hNLeJ _ (hsq r (by omega))) hΛ hθ hng
  obtain ⟨I₀, hI₀, -⟩ := exists_log_minor_inv_mul_vec_bound hPL hB3 hEquivExt _ _ θ _ hx hRowIndep hθ none
  set M₀ := ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) I₀ with hM5
  set γ₀ := M₀⁻¹ *ᵥ θ with hGammaNonneg2
  have hMulVecEq3 : M₀ *ᵥ γ₀ = θ := by
    rw [hGammaNonneg2, mulVec_mulVec, Matrix.mul_nonsing_inv M₀ (isUnit_iff_ne_zero.2 hI₀), one_mulVec]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (show γ₀ ≠ 0 from fun h => hTheta (by rw [← hMulVecEq3, h, mulVec_zero]))

  have hτ : card {i : Fin r // i ≠ i₀} ≤ r - 1 := by
    have := Fintype.card_subtype_lt (p := fun i : Fin r => i ≠ i₀) (x := i₀) (by simp)
    rw [Fintype.card_fin] at this
    omega
  have hCutMulPos : 0 < endpointCutWeight a' 6 * L := Nat.mul_pos (endpoint_cut_weight_pos2 a' 6) hLPos
  obtain ⟨𝒢', ε, c, X', L', hXBound, hLLe, -, hs', hc, hT, hStepBounds⟩ :=
    hAdjoin 𝒢 a' X (endpointCutWeight a' 6 * L) (2 * A) J {i : Fin r // i ≠ i₀} (fun i => γ₀ i / γ₀ i₀) (by omega)
      (by have := endpoint_cut_weight_mono_right3 a' (show 3 ≤ 10 by norm_num); omega)
      ((hSizeSpec a' _ _ hSLeA (hALeL.trans (Nat.le_mul_of_pos_left L (endpoint_cut_weight_pos2 a' 6))) hCutMulPos).1
        ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))).trans (doubled_pow_cut_weight_le hr h4 hA)))
  have hX' : 2 ≤ X' := hStepBounds.2.2.2.1
  have hSPrimeLeA : 𝒢'.s ≤ a' := hStepBounds.1
  have hLLeNew : L ≤ L' := (Nat.le_mul_of_pos_left L (endpoint_cut_weight_pos2 a' 6)).trans hLLe
  have hWeightLeLPrime : endpointCutWeight a' 6 ≤ L' := (Nat.le_mul_of_pos_right _ hLPos).trans hLLe
  have hALeLPrime : a' ≤ L' := hALeL.trans hLLeNew
  have hLNewPos : 0 < L' := hLPos.trans_le hLLeNew
  have hLocalAux10 := ((hSizeAux ℚ 𝒢' a' X' L').2.2.2.2.2.2 _ _ hStepBounds).2
  have hLPrimeAddBound : L' + endpointCutWeight a' 6 ≤ 2 * A * L' :=
    calc L' + endpointCutWeight a' 6 ≤ L' + L' := Nat.add_le_add_left hWeightLeLPrime _
      _ = 2 * 1 * L' := by ring
      _ ≤ 2 * A * L' := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hA1)
  have hLocalRange : ∀ L₁ k₁, L₁ + endpointCutWeight a' k₁ ≤ L' + endpointCutWeight a' 6 → L' ≤ L₁ → 𝒢'.Admissible4 a' X' L₁ k₁ := fun L₁ k₁ h h' =>
    (hLocalAux10 a' L₁ 0 hSPrimeLeA (hALeLPrime.trans h') (hLNewPos.trans_le h')).2.1 k₁ (h.trans hLPrimeAddBound)
  have hc3 : ∀ j, j ≤ 5 → L' + endpointCutWeight a' j + endpointCutWeight a' 1 ≤ L' + endpointCutWeight a' 6 := fun j hj => by
    have h1 := cutWeight_add_le_succ_max a' j 1
    have h2 : endpointCutWeight a' (max j 1 + 1) ≤ endpointCutWeight a' 6 := endpoint_cut_weight_mono_right3 a' (by omega)
    omega
  have hCutSumLeFive : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + endpointCutWeight a' j + endpointCutWeight a' j' ≤ L' + endpointCutWeight a' 5 := fun j j' hj hj' => by
    have h1 := cutWeight_add_le_succ_max a' j j'
    have h2 : endpointCutWeight a' (max j j' + 1) ≤ endpointCutWeight a' 5 := endpoint_cut_weight_mono_right3 a' (by omega)
    omega
  have hCutSumLeSix : ∀ j, j ≤ 5 → L' + endpointCutWeight a' 5 + endpointCutWeight a' j ≤ L' + endpointCutWeight a' 6 := fun j hj => by
    have h1 := cutWeight_add_le_succ_max a' 5 j
    have h2 : endpointCutWeight a' (max 5 j + 1) ≤ endpointCutWeight a' 6 := endpoint_cut_weight_mono_right3 a' (by omega)
    omega
  have hValZero : ∀ germ2 : Germ ℚ, germ2.z.val 0 = 0 := fun germ2 => by
    simp only [ArithmeticCore.V.RationalPoint2.val, germ2.z.A.zero_mem, ↓reduceDIte]
    exact map_zero germ2.z.φ
  have hValOne : ∀ germ2 : Germ ℚ, germ2.z.val 1 = 1 := fun germ2 => by
    simp only [ArithmeticCore.V.RationalPoint2.val, germ2.z.A.one_mem, ↓reduceDIte]
    exact map_one germ2.z.φ
  obtain ⟨n₁, v', u', hB', hlift, hLiftAux13⟩ :=
    hConstruction5 𝒢 𝒢' ε X' L' (Fin r) β v u hX' ⟨grid_boundary_mono (by omega) hXBound hLLeNew hHeightAux2.1, hHeightAux2.2⟩
  have hLiftInl : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y) := fun y i => (hlift y).1 i
  have hnew : ∀ y i, v' (.inr i) (ε.j y) = 0 := fun y i => (hlift y).2.1 i
  have hLocalTwo2 : 𝒢.Admissible4 a' X L 2 := (hSizeSpec a' L 0 hSLeA hALeL hLPos).2.1 2 (hLAddNLe _ (endpoint_cut_weight_mono_right3 a' (by norm_num)))
  have hGridBoundary : 𝒢.GridBoundary X L v := grid_boundary_comp_injective hHeightAux2.1 Sum.inl Sum.inl_injective
  have hfU : 𝒢.NonexceptionalSUnitValuationBound a' X L f := nonexceptional_s_unit_valuation_bound_mono (by omega) (by omega) le_rfl le_rfl hSupportFiber.1
  have hVfMem : ∀ i l, v i (f l) ∈ 𝒢.z.A := fun i l =>
    ((hSizeAux ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (v i) hLocalTwo2 (hfR l) (fun m => hGridBoundary.2 i m)).1
  have hSimplexMem : ∀ l, 𝒢'.weightedSimplex X' L' (ε.j (f l)) := fun l =>
    hXBound2.1 ℚ ℚ 𝒢 𝒢' ε X' L' _ (weighted_simplex_mono (by omega) hXBound hLLeNew (hfR l))
  have hfv' : ∀ l, 𝒢'.z.val (ε.j (f l)) = 𝒢.z.val (f l) := fun l => (embedding_mem_and_val ε (hfR l).1).2
  have hImageFamily : 𝒢'.NonexceptionalSUnitValuationBound a' X' L' (ε.j ∘ f) := ⟨by omega, fun l => ⟨hSimplexMem l, by simp [hfv', hx]⟩⟩
  have hfne : ∀ l, ε.j (f l) ≠ 0 := fun l h0 => (hImageFamily.2 l).2 (by simp [h0, hValZero])
  set g₀ : Fin r → 𝒢'.K := fun i => if h : i = i₀ then 1 else c ⟨i, h⟩ with hg₀
  have hGSimplex : ∀ i, 𝒢'.weightedSimplex X' L' (g₀ i) := fun i => by
    by_cases h : i = i₀
    · simpa [hg₀, h] using weighted_simplex_one (𝒢 := 𝒢') (L := L') hX'
    · simpa [hg₀, h] using (hc ⟨i, h⟩).1
  have hValG2 : 𝒢'.z.val ∘ g₀ = (γ₀ i₀)⁻¹ • γ₀ := funext fun i => by
    by_cases h : i = i₀
    · subst h
      simp [hg₀, inv_mul_cancel₀ hi₀, hValOne]
    · simp [hg₀, h, (hc ⟨i, h⟩).2, div_eq_inv_mul]
  have hGridBoundaryNew : 𝒢'.GridBoundary X' L' v' := grid_boundary_comp_injective hB'.1 Sum.inl Sum.inl_injective

  obtain ⟨channelSide, finalCost, b, hbF, hSpanAux, hCardLe⟩ := hCB 𝒢' a' X' L' (Fin r) (Fin r ⊕ Fin n₁) (ε.j ∘ f ∘ I₀) g₀ v'
    (hLocalRange L' 4 (by have := endpoint_cut_weight_mono_right3 a' (show 4 ≤ 6 by norm_num); omega) le_rfl)
    ⟨by simp; omega, fun i => hImageFamily.2 (I₀ i)⟩ hGSimplex hGridBoundaryNew (hLiftAux13 hInv) ⟨i₀, by simp [hg₀]⟩
    (fun y => exists_derivation_with_logDerivs ε f I₀ v v' hSizeAux hLocalTwo2 hGridBoundary hfU hLiftInl hI₀ y)
    (fun d hd h => derivation_eq_zero_of_kills_generators ε f I₀ v v' hSizeAux hLocalTwo2 hGridBoundary hfU hLiftInl hnew hI₀ c hT d hd
      (fun i => by
        have := (h i).1
        rw [div_eq_zero_iff] at this
        exact this.resolve_right (hfne (I₀ i)))
      (fun i => by simpa [hg₀, i.2] using (h i.1).2))
  set R := 2 * r * a * k with hRDef
  have hRPos : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos hr) ha0) hk
  set Y := a + r * (a * (2 * R + 1)) ^ r with hY
  have hALeY : a * (2 * R + 1) ≤ Y :=
    ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_left _ _)
  have hYLeA : Y ≤ a' := (Nat.le_mul_of_pos_left Y (by omega)).trans hPowLe
  have hRLeA : R ≤ a' := ((Nat.le_succ_of_le (Nat.le_mul_of_pos_left R two_pos)).trans (Nat.le_mul_of_pos_left _ ha0)).trans (hALeY.trans hYLeA)
  have hCardLePow : 3 * card (Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_fin]
    have : 3 * r ≤ (2 * a + 5) * Y :=
      calc 3 * r ≤ 5 * a := by omega
        _ ≤ (2 * a + 5) * a := Nat.mul_le_mul_right a (by omega)
        _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (Nat.le_add_right a _)
    exact (this.trans hPowLe).trans (Nat.lt_two_pow_self).le
  set g : Fin r → 𝒢'.K := fun i => logDerivPairing (ε.j ∘ f ∘ I₀) g₀ (v' (.inl i)) with hg
  have hgA := fun i => lifted_pairing_mem_and_val ε f I₀ v v' hSizeAux hLocalTwo2 hGridBoundary hfU hLiftInl g₀ (fun i => (hGSimplex i).1) i
  have hValCompG : 𝒢'.z.val ∘ g = (γ₀ i₀)⁻¹ • θ := funext fun i => by
    rw [Function.comp_apply, (hgA i).2, hValG2, mulVec_smul, ← hM5, hMulVecEq3]
  have hValCompF : 𝒢'.z.val ∘ (ε.j ∘ f) = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have hMatrixEq : 𝒢'.derivationEvalMatrix (v' ∘ Sum.inl) (ε.j ∘ f) = 𝒢.derivationEvalMatrix v f := by
    ext i l
    simp only [Germ.derivationEvalMatrix, Matrix.of_apply, Function.comp_apply, hLiftInl]
    exact (embedding_mem_and_val ε (hVfMem i l)).2
  obtain ⟨n, f', hNBound13, hFPrime3, hγ⟩ := hTLe 𝒢' a' X' (L' + endpointCutWeight a' 3) R ((2 * a + 4) * J) ι (Fin r) (ε.j ∘ f)
    (v' ∘ Sum.inl) g (hLocalRange _ 4 (by have := hCutSumLeFive 3 4 (by norm_num) (by norm_num); have := endpoint_cut_weight_mono_right3 a' (show 5 ≤ 6 by norm_num); omega) (by omega))
    hRLeA (nonexceptional_s_unit_valuation_bound_mono (by omega) le_rfl le_rfl (by omega) hImageFamily)
    (grid_boundary_mono (by omega) le_rfl (by omega) (grid_boundary_comp_injective hGridBoundaryNew Sum.inl Sum.inl_injective))
    (fun i => weighted_simplex_log_deriv_pairing hSizeAux _ _ _ (hLocalRange L' 2 (by have := endpoint_cut_weight_mono_right3 a' (show 2 ≤ 6 by norm_num); omega) le_rfl)
      hCardLePow (fun i => hSimplexMem _) hGSimplex (fun m => hGridBoundaryNew.2 _ m))
    (fun I hI => by
      rw [hValCompF, hMatrixEq] at hI ⊢
      rw [hValCompG, mulVec_smul, logHeight_smul_eq_logHeight _ (inv_ne_zero hi₀)]
      exact hConstruct I hI)

  have hCutThreeFour : L' + endpointCutWeight a' 3 + endpointCutWeight a' 4 ≤ L' + endpointCutWeight a' 5 := hCutSumLeFive 3 4 (by norm_num) (by norm_num)
  have hcc : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + endpointCutWeight a' j + endpointCutWeight a' j' ≤ L' + endpointCutWeight a' 6 := fun j j' hj hj' => by
    have := hCutSumLeFive j j' hj hj'
    have := endpoint_cut_weight_mono_right3 a' (show 5 ≤ 6 by norm_num)
    omega
  set L₂ := L' + endpointCutWeight a' 5 with hL₂
  have hLPrimeLe : L' ≤ L₂ := Nat.le_add_right _ _
  set F : ι ⊕ Fin n → 𝒢'.K := Sum.elim (ε.j ∘ f) f' with hF
  have hγ' : ∀ I, (ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) I).det ≠ 0 → ∃ γ : Fin r → 𝒢'.K,
      (∀ i, 𝒢'.weightedSimplex X' L₂ (γ i)) ∧
      𝒢'.z.val ∘ γ = (γ₀ i₀)⁻¹ • ((ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) I)⁻¹ *ᵥ θ) ∧
      (∀ i, logDerivPairing (ε.j ∘ f ∘ I) γ (v' (.inl i)) = g i) ∧ ratioCombinationsInRange R F γ := fun I hI => by
    obtain ⟨γ, hGammaLevel, hGammaSpan, hGammaEq13, hγt⟩ := hγ I (by rwa [hValCompF, hMatrixEq])
    refine ⟨γ, fun i => weighted_simplex_mono (by omega) le_rfl hCutThreeFour (hGammaLevel i), ?_, hGammaEq13, ?_⟩
    · rw [hGammaSpan, hValCompF, hMatrixEq, hValCompG, mulVec_smul]
    · intro l e he
      rcases hγt l e he with h | ⟨m, hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨.inr m, hm⟩
  have hcF : ∀ i, c i ∈ Set.range F ∨ c i + 1 ∈ Set.range F := by
    obtain ⟨γ, -, -, hGammaEq13, hγt⟩ := hγ' I₀ hI₀
    have hGammaEq : γ = g₀ := pairing_injective_on_lifted ε f I₀ v v' hSizeAux hLocalTwo2 hGridBoundary hfU hLiftInl hI₀ γ g₀ hGammaEq13
    rw [hGammaEq] at hγt
    intro i
    simpa [hg₀, i.2] using mem_range_or_succ_mem_range hRPos F g₀ i₀ (by simp [hg₀]) hγt i.1 i.2
  obtain ⟨S, hSo, hSSpec⟩ := hIntegral ι (𝒢.z.val ∘ f) R
  have hLocalPrimeFour : 𝒢'.Admissible4 a' X' L₂ 4 := hLocalRange L₂ 4 (hCutSumLeSix 4 (by norm_num)) hLPrimeLe
  have hn : n ≤ r * (a * (2 * R + 1)) ^ r := by
    have := hNBound13.1
    simp only [Fintype.card_fin] at this
    exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hCardLeA) _))
  have hFSpec : ∀ l, 𝒢'.weightedSimplex X' L₂ (F l) ∧ 𝒢'.z.val (F l) ≠ 0 := by
    rintro (l | l)
    · exact ⟨weighted_simplex_mono (by omega) le_rfl hLPrimeLe (hSimplexMem l), (hImageFamily.2 l).2⟩
    · exact ⟨weighted_simplex_mono (by omega) le_rfl hCutThreeFour (hNBound13.2 l).1, (hNBound13.2 l).2⟩
  have hFAdmissible : 𝒢'.NonexceptionalSUnitValuationBound a' X' L₂ F := ⟨by simp; omega, hFSpec⟩
  have hBBoundary : 𝒢'.GridBoundary X' L₂ b :=
    grid_boundary_mono (by omega) le_rfl (by have := endpoint_cut_weight_mono_right3 a' (show 4 ≤ 5 by norm_num); omega) hbF
  have hVPrimeExtended : 𝒢'.GridBoundary X' (L' + endpointCutWeight a' 4) v' := grid_boundary_mono (by omega) le_rfl (Nat.le_add_right _ _) hGridBoundaryNew
  have hBSpan : ∀ y, b y ∈ Submodule.span 𝒢'.K (Set.range v') := fun y => by
    rw [← hSpanAux]
    exact Submodule.subset_span ⟨y, rfl⟩
  obtain ⟨N, hNBound, hNRelation⟩ := exists_weighted_simplex_coeffs_of_mem_span hPairNondeg (hLocalRange _ 2 (hcc 4 2 (by norm_num) (by norm_num)) (Nat.le_add_right _ _))
    hVPrimeExtended hbF.2 hBSpan
  have hSumCardLe : card ((Fin r ⊕ Fin n₁) ⊕ β) ≤ a' := by
    rw [Fintype.card_sum, hB'.2]
    exact hSPrimeLeA
  have hSumBoundary : 𝒢'.GridBoundary X' L₂ (Sum.elim v' u') := grid_boundary_mono (by omega) le_rfl hLPrimeLe hB'.1
  have hLiftRowsIndep : LinearIndependent ℚ (𝒢'.derivationEvalMatrix (Sum.elim v' u') F).row :=
    lifted_rows_independent hSizeAux hPairNondeg ε f F Sum.inl (fun l => rfl) v u v' u' hlift c hT hcF hLocalTwo2 hLocalPrimeFour
      (by omega) hfR hHeightAux2 ⟨hSumBoundary, hB'.2⟩ (fun i => weighted_simplex_mono (by omega) le_rfl hLPrimeLe (hc i).1) hSumRowsIndep
  have hSizeEst := mem_span_of_point_expansion hSizeAux (⟨hSumBoundary, hB'.2⟩ : 𝒢'.CompleteDerivationFrame X' L₂ v' u')
  have hBRowsIndep : LinearIndependent ℚ (𝒢'.derivationEvalMatrix b F).row :=
    linear_independent_rows_of_mem_span hSizeAux hPairNondeg hLocalPrimeFour hSumCardLe hBBoundary hSumBoundary (fun l => (hFSpec l).1) (fun i => hSizeEst _) hLiftRowsIndep

  have hLocallyRealizable2 : 𝒢'.Admissible4 a' X' L₂ 2 := hLocalRange L₂ 2 (hCutSumLeSix 2 (by norm_num)) hLPrimeLe
  have hVMem : ∀ m l, v' m (F l) ∈ 𝒢'.z.A := fun m l =>
    ((hSizeAux ℚ 𝒢' a' X' L₂).2.2.2.2.2.1 (F l) (v' m) hLocallyRealizable2 (hFSpec l).1 (fun i => hSumBoundary.2 (.inl m) i)).1
  have hValEq : ∀ i l, 𝒢'.z.val (ε.j (v i (f l))) = 𝒢.z.val (v i (f l)) := fun i l => (embedding_mem_and_val ε (hVfMem i l)).2
  have huF : 𝒢.GridBoundary X L u := grid_boundary_comp_injective hHeightAux2.1 Sum.inr Sum.inr_injective
  have hul : ∀ i l, 𝒢'.z.val (ε.j (u i (f l))) = 𝒢.z.val (u i (f l)) := fun i l =>
    (embedding_mem_and_val ε ((hSizeAux ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (u i) hLocalTwo2 (hfR l) (fun m => huF.2 i m)).1).2
  set P : Matrix (Fin r ⊕ Fin n₁) (Fin r) ℚ := Matrix.of fun m a => if m = Sum.inl a then 1 else 0 with hPEq
  have hP : (𝒢'.derivationEvalMatrix v' F).submatrix id Sum.inl = P * 𝒢.derivationEvalMatrix v f := by
    ext (m | m) l
    · simp [hPEq, Matrix.mul_apply, Germ.derivationEvalMatrix, hF, hLiftInl, hValEq]
    · simp [hPEq, Matrix.mul_apply, Germ.derivationEvalMatrix, hF, hnew, hValZero]
  have hSubmatrixEq : (𝒢'.derivationEvalMatrix u' F).submatrix id Sum.inl =
      (0 : Matrix β (Fin r) ℚ) * 𝒢.derivationEvalMatrix v f + (1 : Matrix β β ℚ) * (𝒢.derivationEvalMatrix u f).submatrix (Equiv.refl β) id := by
    ext m l
    simp [Germ.derivationEvalMatrix, hF, (hlift _).2.2, hul]
  have hω : ∀ m, logDerivPairing (ε.j ∘ f ∘ I₀) g₀ (v' m) ∈ 𝒢'.z.A ∧
      γ₀ i₀ * 𝒢'.z.val (logDerivPairing (ε.j ∘ f ∘ I₀) g₀ (v' m)) = (P *ᵥ θ) m := by
    rintro (m | m)
    · refine ⟨(hgA m).1, ?_⟩
      have hgm : 𝒢'.z.val (logDerivPairing (ε.j ∘ f ∘ I₀) g₀ (v' (.inl m))) = (γ₀ i₀)⁻¹ * θ m := congrFun hValCompG m
      rw [hgm, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      simp [hPEq, mulVec, dotProduct]
    · have h0 : logDerivPairing (ε.j ∘ f ∘ I₀) g₀ (v' (.inr m)) = 0 := by simp [logDerivPairing, hnew]
      rw [h0, hValZero]
      exact ⟨𝒢'.z.A.zero_mem, by simp [hPEq, mulVec, dotProduct]⟩
  have hRestriction9 := sloped_bound_of_combination F Sum.inl (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) θ (Real.exp (-Λ)) hθ (fun l => (hfv' l).symm)
    v' P hP hVMem (ε.j ∘ f ∘ I₀) g₀ (γ₀ i₀) hω b N (fun y m => (hNBound y m).1) hNRelation
  have hper : ∀ w, ∃ (I : Fin r → ι ⊕ Fin n) (γ : Fin r → 𝒢'.K),
      (∀ y, logDerivPairing (F ∘ I) γ (b y) = logDerivPairing (ε.j ∘ f ∘ I₀) g₀ (b y)) ∧ ratioCombinationsInRange R F γ ∧
      ∀ i, 𝒢'.weightedSimplex X' L₂ (γ i) ∧ (placeNorm w (γ₀ i₀ * 𝒢'.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
        ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢'.z.val (F (I i)))| ≤ R := fun w => by
    obtain ⟨I, hI, hISpec⟩ := exists_log_minor_inv_mul_vec_bound hPL hB3 hEquivExt _ _ θ _ hx hRowIndep hθ w
    obtain ⟨γ, hGammaLevel, hGammaSpan, hGammaEq13, hγt⟩ := hγ' I hI
    refine ⟨Sum.inl ∘ I, γ, fun y => log_deriv_pairing_eq_of_mem_span2 _ _ _ _ v' (fun m => ?_) (hBSpan y), hγt,
      fun i => ⟨hGammaLevel i, ?_, fun q hq => ?_⟩⟩
    · rcases m with m | m
      · exact hGammaEq13 m
      · simp [logDerivPairing, hnew, hF]
    · have hValGamma : 𝒢'.z.val (γ i) = (γ₀ i₀)⁻¹ * ((ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) I)⁻¹ *ᵥ θ) i :=
        congrFun hGammaSpan i
      rw [hValGamma, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      exact hISpec i
    · simpa [hF, hfv'] using hSo q hq (I i)
  have hLargeEstimate := hLargeBound 𝒢' a' X' L₂ R channelSide finalCost (ι ⊕ Fin n) (Fin r) F (ε.j ∘ f ∘ I₀) g₀ b (γ₀ i₀) Λ S hLocalPrimeFour hFAdmissible
    ⟨by simp; omega, fun i => ⟨weighted_simplex_mono (by omega) le_rfl hLPrimeLe (hSimplexMem _), (hImageFamily.2 _).2⟩⟩
    (fun i => weighted_simplex_mono (by omega) le_rfl hLPrimeLe (hGSimplex i)) hBBoundary hBRowsIndep hCardLe hi₀ hRPos hRestriction9 hper

  have hxF : (𝒢'.z.val ∘ F) ∘ Sum.inl = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have hCongV : DeterminantDecayBound (𝒢'.z.val ∘ F) (𝒢'.derivationEvalMatrix v' F) (𝒢'.derivationEvalMatrix u' F) G :=
    hGEstimate.1 ι (ι ⊕ Fin n) (Fin r) (Fin r ⊕ Fin n₁) β β (𝒢'.z.val ∘ F) Sum.inl (𝒢.derivationEvalMatrix v f) (𝒢.derivationEvalMatrix u f)
      (𝒢'.derivationEvalMatrix v' F) (𝒢'.derivationEvalMatrix u' F) P 0 1 (Equiv.refl β) G G le_rfl hP hSubmatrixEq (by simp) (by rw [hxF]; exact hInitial5)
  have hSpecialization5 := derivation_matrix_eq_val_mul_of_expansion 𝒢' b v' N F hNRelation (fun y m => (hNBound y m).1) hVMem
  have hCongB : DeterminantDecayBound (𝒢'.z.val ∘ F) (𝒢'.derivationEvalMatrix b F) (𝒢'.derivationEvalMatrix u' F) G :=
    hGEstimate.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.derivationEvalMatrix v' F) (𝒢'.derivationEvalMatrix u' F) (𝒢'.derivationEvalMatrix b F) (𝒢'.derivationEvalMatrix u' F)
      (N.map 𝒢'.z.val) 0 1 (Equiv.refl β) G G le_rfl (by simpa using hSpecialization5) (by simp) (by simp) hCongV
  have hσ : Matrix.fromRows (𝒢'.derivationEvalMatrix (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.derivationEvalMatrix (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F) =
      (𝒢'.derivationEvalMatrix b F).submatrix (Equiv.sumAssoc _ _ _).symm id := by
    ext (i | i | i) l <;> rfl
  have hGEst := hGEstimate.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.derivationEvalMatrix b F) (𝒢'.derivationEvalMatrix u' F)
    (Matrix.fromRows (𝒢'.derivationEvalMatrix (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.derivationEvalMatrix (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.derivationEvalMatrix u' F)
    (Matrix.of fun y m => if m = (Equiv.sumAssoc _ _ _).symm y then (1 : ℚ) else 0) 0 1
    (Equiv.refl β) G G le_rfl (by rw [Matrix.submatrix_id_id, hσ]; exact submatrix_eq_selection_mul _ _) (by simp) (by simp) hCongB
  have hΨ : LinearIndependent 𝒢'.K (Sum.elim b u') :=
    linearIndependent_sumElim_of_span_eq hbF.1 hSpanAux hB'.1.1
  set Φ : (Fin channelSide ⊕ (Fin finalCost ⊕ Unit)) ⊕ β → Derivation ℚ 𝒢'.K 𝒢'.K :=
    Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inl) (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr))) u' with hΦ
  set e₁ := Equiv.sumCongr (Equiv.sumAssoc (Fin channelSide) (Fin finalCost) Unit).symm (Equiv.refl β) with he₁
  have hPhiEq : Φ = Sum.elim b u' ∘ e₁ := by
    funext z
    rcases z with (i | i | i) | i <;> rfl
  have hPhiBoundary : 𝒢'.GridBoundary X' L₂ Φ := by
    refine ⟨hPhiEq ▸ hΨ.comp e₁ e₁.injective, ?_⟩
    rintro ((i | i | i) | i) m
    exacts [hBBoundary.2 _ m, hBBoundary.2 _ m, hBBoundary.2 _ m, hSumBoundary.2 (.inr i) m]
  have hPhiRows : 𝒢'.derivationEvalMatrix Φ F = Matrix.fromRows (Matrix.fromRows (𝒢'.derivationEvalMatrix (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.derivationEvalMatrix (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.derivationEvalMatrix u' F) := by
    ext ((i | i | i) | i) l <;> rfl
  have hPhiIndep : LinearIndependent ℚ (𝒢'.derivationEvalMatrix Φ F).row :=
    linear_independent_rows_of_mem_span hSizeAux hPairNondeg hLocalPrimeFour hSumCardLe hPhiBoundary hSumBoundary (fun l => (hFSpec l).1) (fun i => hSizeEst _) hLiftRowsIndep
  rw [hPhiRows] at hPhiIndep
  have hG0Applied := hG0 (ι ⊕ Fin n) (Fin channelSide) (Fin finalCost ⊕ Unit) β (𝒢'.z.val ∘ F) _ _ (𝒢'.derivationEvalMatrix u' F) G _
    (fun l => (hFSpec l).2) hPhiIndep hGEst hLargeEstimate
  set equivSum := (Fintype.equivFin ((Fin finalCost ⊕ Unit) ⊕ β)).symm with heAux2
  set u'' : Fin (card ((Fin finalCost ⊕ Unit) ⊕ β)) → Derivation ℚ 𝒢'.K 𝒢'.K :=
    fun i => Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) u' (equivSum i) with hu''
  have hURows : 𝒢'.derivationEvalMatrix u'' F = (Matrix.fromRows (𝒢'.derivationEvalMatrix (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)
      (𝒢'.derivationEvalMatrix u' F)).submatrix equivSum id := by
    ext i l
    simp only [Matrix.submatrix_apply, id, hu'', Germ.derivationEvalMatrix, Matrix.of_apply]
    generalize equivSum i = z
    rcases z with (z | z) | z <;> rfl
  have hcards : card (Fin channelSide) + card (Fin finalCost ⊕ Unit) + card β = 𝒢'.s := by
    have h1 := card_eq_of_span_eq hbF.1 hGridBoundaryNew.1 hSpanAux
    have h2 := hB'.2
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1 h2 ⊢
    omega
  have hKBound : k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin channelSide) + card (Fin finalCost ⊕ Unit) + card β + 1) ^ 2) ≤ endpointCutWeight a' 10 := by
    have h1 : card (Fin channelSide) + card (Fin finalCost ⊕ Unit) + card β + 1 ≤ a' + 1 := by omega
    have h2 : k ≤ a' + 1 := by omega
    calc k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin channelSide) + card (Fin finalCost ⊕ Unit) + card β + 1) ^ 2)
        ≤ (a' + 1) * (9 * (a' + 1) ^ 2 + 4 * (a' + 1) ^ 2) :=
          Nat.mul_le_mul h2 (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)) _)
      _ = 13 * (a' + 1) ^ 3 := by ring
      _ ≤ 1000 ^ 3 * (a' + 1) ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ = endpointCutWeight a' 3 := by rw [endpointCutWeight]; ring
      _ ≤ endpointCutWeight a' 10 := endpoint_cut_weight_mono_right3 a' (by norm_num)
  have hCongRestrict : DeterminantDecayBound (𝒢'.z.val ∘ F) (𝒢'.derivationEvalMatrix (b ∘ Sum.inl ∘ Sum.inl) F) (𝒢'.derivationEvalMatrix u'' F)
      (G + min Λ (r * Λ) - 2 * J / k) := by
    refine matrix_bound_antitone2 (hGEstimate.1 _ _ _ _ _ _ (𝒢'.z.val ∘ F) id _ _ (𝒢'.derivationEvalMatrix (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.derivationEvalMatrix u'' F) 1 0 1 equivSum _ _ le_rfl (by simp) (by simp [hURows]) (by simp) hG0Applied) ?_
    have hc : finalCost + 2 ≤ 2 * r := by simpa using hCardLe.rank.2
    have hLogSumLe : ((2 * r * a * k : ℕ) : ℝ) * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * (a * J) :=
      hSSpec.trans (by simpa using mul_le_mul_of_nonneg_left hSupportFiber.2 (by norm_num : (0 : ℝ) ≤ 2))
    have hBoundApp := hNLeJ _ hKBound
    have := slope_budget_combination (G := G) (Λ := Λ) hr hc ha0 hk hLogSumLe (C₁ := 9 * ((a' : ℝ) + 1) ^ 2)
      (C₂ := 4 * (((card (Fin channelSide) + card (Fin finalCost ⊕ Unit) + card β + 1 : ℕ) : ℝ)) ^ 2) (by positivity) (by positivity)
      (by push_cast at hBoundApp ⊢; linarith)
    push_cast at this ⊢
    linarith

  have hAdmissibleSpecialization : 𝒢'.StronglyAdmissible a' X' L₂ (A * L₂) J :=
    (hLocalAux10 a' L₂ (A * L₂) hSPrimeLeA (hALeLPrime.trans hLPrimeLe) (hLNewPos.trans_le hLPrimeLe)).1
      (calc A * L₂ ≤ A * (L' + L') :=
            Nat.mul_le_mul_left A (Nat.add_le_add_left ((endpoint_cut_weight_mono_right3 a' (by norm_num)).trans hWeightLeLPrime) L')
        _ = 2 * A * L' := by ring)
  have hrR : ((r * R : ℕ) : ℝ) ≤ J := by
    have h1 : a' ≤ endpointCutWeight a' 1 := le_endpoint_cut_weight_of_one_le le_rfl
    have h2 : r * R ≤ endpointCutWeight a' 1 * endpointCutWeight a' 1 := Nat.mul_le_mul (by omega) (by omega)
    exact hNLeJ _ (h2.trans ((endpoint_cut_weight_add a' 1 1).symm.le.trans (endpoint_cut_weight_mono_right3 a' (by norm_num))))
  have hn' : a + (2 * a + 5) * n ≤ a' :=
    calc a + (2 * a + 5) * n ≤ (2 * a + 5) * (a + n) := by
          rw [Nat.mul_add]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left a (by omega)) _
      _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (by omega)
      _ ≤ a' := hPowLe
  have hJNonneg : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans (hNLeJ 0 (Nat.zero_le _))
  have hFValid : 𝒢'.HeightBoundedValues a' X' L₂ J F := by
    refine ⟨hFAdmissible, ?_⟩
    rw [Fintype.sum_sum_type]
    refine height_sum_budget_le hJNonneg ?_ ?_ hrR hn'
    · simpa [hF, hfv'] using hSupportFiber.2
    · refine (Finset.sum_le_sum (g := fun _ => (2 * (a : ℝ) + 4) * J + r * R) fun m _ => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      simpa [hF] using hFPrime3 m
  have hDF : LinearIndependent ℚ (𝒢'.derivationEvalMatrix 𝒢'.D F).row :=
    linear_independent_rows_of_mem_span hSizeAux hPairNondeg hLocalPrimeFour hSumCardLe (basis_derivations_bounded hSizeAux 𝒢' hX') hSumBoundary (fun l => (hFSpec l).1)
      (fun i => hSizeEst _) hLiftRowsIndep
  set e₂ := (Equiv.sumCongr (Equiv.refl (Fin channelSide)) equivSum).trans (Equiv.sumAssoc _ _ _).symm with he₂
  have hΦ₂ : Sum.elim (b ∘ Sum.inl ∘ Sum.inl) u'' = Φ ∘ e₂ := by
    funext z
    rcases z with z | z
    · rfl
    · simp only [Function.comp_apply, he₂, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, hu'', Sum.elim_inr]
      generalize equivSum z = w
      rcases w with w | w <;> rfl
  have hFinal : 𝒢'.RankDescentHypotheses a' X' L₂ J F (b ∘ Sum.inl ∘ Sum.inl) u'' := by
    refine ⟨hFValid, hDF, ⟨hΦ₂ ▸ grid_boundary_comp_injective hPhiBoundary e₂ e₂.injective, ?_⟩, hCardLe.spanLeft⟩
    simp only [Fintype.card_fin, Fintype.card_sum] at hcards ⊢
    omega
  set equivIndex := (Fintype.equivFin (ι ⊕ Fin n)).symm with heF
  refine ⟨𝒢', X', L₂, card (ι ⊕ Fin n), channelSide, card ((Fin finalCost ⊕ Unit) ⊕ β), F ∘ equivIndex, b ∘ Sum.inl ∘ Sum.inl, u'',
    by simpa using hCardLe.rank.1, hAdmissibleSpecialization, rankDescent_reindex equivIndex hFinal, ?_⟩
  have h1 : 𝒢'.derivationEvalMatrix (b ∘ Sum.inl ∘ Sum.inl) (F ∘ equivIndex) = (𝒢'.derivationEvalMatrix (b ∘ Sum.inl ∘ Sum.inl) F).submatrix id equivIndex := rfl
  have h2 : 𝒢'.derivationEvalMatrix u'' (F ∘ equivIndex) = (𝒢'.derivationEvalMatrix u'' F).submatrix id equivIndex := rfl
  unfold Germ.HasVolumeExcess
  rw [h1, h2]
  exact gap_reindex hGEstimate equivIndex hCongRestrict

end ArithmeticCore.V.AtlasAssembly
