/- Reading edition
Proves symmetrization intertwines the coordinate and matrix modular actions, continuity of
symmetrization, monotonicity of smallness predicates, and combines exceptional moduli for
finitely many prime conditions into one.
-/

import P.Siegel.R.ReductionDependencyStatements
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
variable {g : ℕ}

theorem sym_action_eq_modular_action (hSum8 : AnalyticUniformization.hLambdaBounds) (γ : SubFamily g) {v : Point3 g} (hWitness : v ∈ heightSubmodule g) : sym (act5 γ v) = act2 γ.1 (sym v) := by
  obtain ⟨h1, -, h2, -⟩ := (hSum8 g).2.2.2 γ v hWitness
  rw [← fromBlocks_toBlocks (repMatrix ℂ γ), fromBlocks_mul_fromRows, fromRows_mul] at h2
  have h3 := congrArg toRows₁ h2
  simp only [toRows₁_fromRows, Matrix.mul_one] at h3
  exact (mul_nonsing_inv_cancel_right _ _ h1.isUnit).symm.trans (congrArg (· * (den γ.1 (sym v))⁻¹) h3.symm)

theorem continuous_sym : Continuous (sym (g := g)) := continuous_matrix fun i j => by
  simp only [sym, of_apply]
  split_ifs <;> exact continuous_apply _

theorem smallQuotient_mono {G : Type} [Group G] {K c c' : ℕ} {lam : G → Prop} (h : IsSpanQuotient K c lam) (hc : c ≤ c') : IsSpanQuotient K c' lam :=
  h.imp fun _ h γ => (h γ).trans hc

theorem small_mono26 {τ : CoordinateFamily g} {Y Y' : ℝ} (h : Small2 τ Y) (hY : Y ≤ Y') : Small2 τ Y' := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  exact ⟨𝔫, N, h1, h2, h3, h4, h5.trans hY⟩

theorem combine_exceptional_moduli {n : ℕ} {B : ℝ} (p p' : Fin n → ℕ → Prop)
    (h : ∀ i, ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → p i l)
    (h' : ∀ i, ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → p' i l) :
    ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ Real.exp (n * (2 * B)) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → ∀ i, p i l ∧ p' i l := by
  choose a a1 a2 a3 using h
  choose b b1 b2 first_index_card_le_two_pow_T using h'
  refine ⟨∏ i, a i * b i, Finset.prod_pos fun i _ => mul_pos (a1 i) (b1 i), ?_, fun l hl hd i => ?_⟩
  · rw [Nat.cast_prod, Real.exp_nat_mul]
    refine (Finset.prod_le_prod₀ (g := fun _ => Real.exp (2 * B)) (fun i _ => Nat.cast_nonneg _)
      fun i _ => ?_).trans_eq (by simp)
    rw [Nat.cast_mul, two_mul, Real.exp_add]
    exact mul_le_mul (a2 i) (b2 i) (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := Finset.dvd_prod_of_mem (fun i => a i * b i) (Finset.mem_univ i)
    exact ⟨a3 i l hl fun h => hd ((h.mul_right _).trans this), first_index_card_le_two_pow_T i l hl fun h => hd ((h.mul_left _).trans this)⟩

theorem interp : GeometryFromTransportAndInverse := by
  intro hSum8 _ hFirstStage oneUnitWitt hSecondStage g c₀ d _
  obtain ⟨c1, h1⟩ := hFirstStage g c₀
  obtain ⟨c2, h2⟩ := oneUnitWitt g c₀
  obtain ⟨finitenessConst, h3⟩ := hSecondStage g c₀
  refine ⟨(c1 + 2) * (c2 + finitenessConst) + 2, fun e _ X h S Γ ρ hX a1 a2 a3 hIterAckFour hIterAckFive hIterAckSix a7 hAckSixEight hGroundDominates => ?_⟩
  obtain ⟨r, y, n, β, hBeta, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 hIterAckFour hIterAckFive hIterAckSix a7 hAckSixEight hGroundDominates
  refine ⟨r, y, n, β, hBeta, T, hP, fun s hs 𝔥 N v K κ b1 b2 first_index_card_le_two_pow_T => ?_⟩
  by_cases hSmall32 : Small2 (sym (blockComponent3 false s.2.1)) (X ^ ((c1 + 2) * (c2 + finitenessConst) + 2))
  · exact Or.inl hSmall32
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hOneLeXK : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + finitenessConst, ¬ Small2 (sym (blockComponent3 false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => hSmall32 (small_mono26 h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ hOneLeXK (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ hOneLeXK (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + finitenessConst, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + finitenessConst))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ hOneLeXK) hc))
  have hN := first_index_card_le_two_pow_T.trans (Real.exp_le_exp.2 hXY)
  have hOneLeExp : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + finitenessConst))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((combine_exceptional_moduli (B := (X + K) ^ ((c1 + 2) * (c2 + finitenessConst))) _ _ (fun i => ?_) fun i => ?_).imp
    fun levelPowerOperator h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, HasTaggedMatrixLimit (fun u => blockComponent3 false (β i u).1) b ∧ HasTaggedMatrixLimit (fun u => blockComponent3 true (β i u).1) (act5 (κ i) b)
    swap
    · exact ⟨1, one_pos, hOneLeExp, fun _ _ _ h => absurd h hb⟩
    by_cases hNonzero : blockComponent3 true s.2.1 = act5 (κ i) (blockComponent3 false s.2.1)
    · exact ⟨1, one_pos, hOneLeExp, fun _ _ _ _ h => absurd hNonzero h⟩
    obtain ⟨b, l1, hbSpec⟩ := hb
    have hk := sym_action_eq_modular_action hSum8 (κ i) l1.1
    obtain ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3, level7⟩ := (h2 Γ ρ (weightPairs S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ b1 b2 hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (blockComponent3 j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (continuous_sym.tendsto _).comp l1.2
          · rw [← hk]
            exact (continuous_sym.tendsto _).comp hbSpec.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.monoElt i).2 (t * I) (by simpa [upperHalf] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ hbSpec)
      fun h => hNonzero (((hSum8 g).2.1 _).1.symm.trans (congrArg upperTriangularCoords h))).resolve_left (hno _ (by omega))
    exact ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3.trans (hB _ (by omega)), fun l hl hd _ _ v' => smallQuotient_mono (level7 l hl hd v') (by nlinarith)⟩
  · by_cases hNonzero : ρ false (T i) = 1
    · exact ⟨1, one_pos, hOneLeExp, fun _ _ _ h => absurd hNonzero h⟩
    obtain ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3, level7⟩ := (h3 Γ ρ (weightPairs S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ b1 b2 hN (hE i false).1
      hNonzero (hP.wittVariables i false).1 (hP.wittVariables i false).2).resolve_left (hno _ (by omega))
    exact ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3.trans (hB _ (by omega)), fun l hl hd _ => smallQuotient_mono (level7 l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + finitenessConst)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + finitenessConst))) := by gcongr <;> linarith
      _ = _ := by ring

end Siegel2.uniformHeightOrSubspace
