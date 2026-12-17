/- Reading edition
Shows that proportional mixed coordinates force proportional level theta values and theta
nulls, that i·1 lies in Siegel space, and that proportional coordinates come from the
projective stabilizer.
-/

import P.MixedShimura.M.MixedThetaCoordinatesUnderLowFixingAction

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.B
open Matrix Complex Siegel2

variable {g r M : ℕ}

theorem proportional_levelTheta_of_coord {T T' : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (hT' : T' ∈ siegelBlockMatrices g r) (h : NonzeroScalarProportional (co M T) (co M T'))
    (o : UpperIndex r) : NonzeroScalarProportional (eval2 M (tau2 T) (lowerUnit T *ᵥ normExponent o)) (eval2 M (tau2 T') (lowerUnit T' *ᵥ normExponent o)) := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨s * ex (quadraticFormValue (hSignSq T) o / 2) / ex (quadraticFormValue (hSignSq T') o / 2), div_ne_zero (mul_ne_zero hs (ex_ne_zero _)) (ex_ne_zero _),
    funext fun c => ?_⟩
  have := congrFun e (o, c)
  rw [Pi.smul_apply, coord_eq_levelTheta_mul_exp hT, coord_eq_levelTheta_mul_exp hT', smul_eq_mul] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (ex_ne_zero _), this]
  ring

theorem levelThetaNull_smul_of_coord {T T' : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (hT' : T' ∈ siegelBlockMatrices g r) {s : ℂ}
    (e : co M T' = s • co M T) : thetaConstantAtLevel M (tau2 T') = s • thetaConstantAtLevel M (tau2 T) := funext fun c => by
  rw [Pi.smul_apply, ← coord_none_eq_thetaNull hT.1, ← coord_none_eq_thetaNull hT'.1, e]; rfl

theorem proportional_levelTheta_integer {τ τ' : CoordinateFamily g} (h : NonzeroScalarProportional (thetaConstantAtLevel M τ) (thetaConstantAtLevel M τ')) (a : SymplecticIndex g → ℤ) :
    NonzeroScalarProportional (eval2 M τ (intVecToReal a)) (eval2 M τ' (intVecToReal a)) := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨s, hs, funext fun c => ?_⟩
  rw [Pi.smul_apply, ← zero_add (intVecToReal a), levelTheta_add_integer_shift, levelTheta_add_integer_shift, theta_at_zero_eq_theta_constants, theta_at_zero_eq_theta_constants, e, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_left_comm]

theorem I_smul_one_mem_siegel (g : ℕ) : (I • 1 : CoordinateFamily g) ∈ siegelProof g := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have : (I • 1 : CoordinateFamily g).map im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [this]; exact PosDef.one

theorem exists_int_of_ex_eq_one {a : ℂ} (h : ex a = 1) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (hn.trans (mul_comm _ _))⟩

namespace ThetaTransformationHypotheses
variable (X : ThetaTransformationHypotheses) {c₀ : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}
include X

theorem hLiftCongr (hG : Good g M c₀ 𝒯) (γ : SubFamily (g + r)) (hγ : γ ∈ degree_closure_realization g r M) :
    (CongruentMod (2 * M) (castBlock γ.1) 1 ∨ r = 0 ∧ CongruentMod (2 * M) (castBlock γ.1) (-1)) ∧
      ∀ i j, (M : ℤ) ∣ γ.1 (e3 g r (.inl i)) (.inr (Fin.natAdd g j)) := by
  obtain ⟨h, hp⟩ := (X.mem_projStabilizer_iff γ).1 hγ
  obtain ⟨-, γ₀, b, c, e0, e⟩ := (X.rho_inv_mul_rho g r).2.2.1 γ h
  have hn : ∀ τ ∈ siegelProof g, NonzeroScalarProportional (thetaConstantAtLevel M τ) (thetaConstantAtLevel M (act2 γ₀.1 τ)) := fun τ hτ => by
    obtain ⟨t1, t2, -⟩ := (X.base_ad_cube_mul_vec g r).2.1 τ hτ 0 0 isSymm_zero
    obtain ⟨s, hs, hsProp⟩ := hp _ t1
    have := levelThetaNull_smul_of_coord t1 (X.arithmeticAction_mem_of_terms h t1) hsProp
    rw [(X.action_components_of_decomp h e t1).1, t2] at this
    exact ⟨s, hs, this⟩
  have key : ∀ (j : Fin r) (a : SymplecticIndex g → ℤ) i, (M : ℤ) ∣ (γ₀.1 *ᵥ a) i + b i j - a i := fun j a i => by
    obtain ⟨t1, t2, hEstimate13, -⟩ := (X.base_ad_cube_mul_vec g r).2.1 _ (I_smul_one_mem_siegel g) (Matrix.of fun i _ => intVecToReal a i) 0 isSymm_zero
    have h1 := proportional_levelTheta_of_coord t1 (X.arithmeticAction_mem_of_terms h t1) (hp _ t1) (degree4 j)
    rw [(X.action_components_of_decomp h e t1).1, (X.action_components_of_decomp h e t1).2.1, t2, hEstimate13, pairVector_diag_eq_single, mulVec_single_one, mulVec_single_one] at h1
    obtain ⟨l, hl⟩ := (X.hf g M hG.grading_rep.1 (dvd_trans ⟨2, rfl⟩ hG.grading_rep.2.1) _ (X.action_mem_siegel3 γ₀ (I_smul_one_mem_siegel g))).2.1 _ _
      (projectively_equivalent_trans (projectively_equivalent_symm (proportional_levelTheta_integer (hn _ (I_smul_one_mem_siegel g)) a)) h1)
    have h2 : (toR (intToRat γ₀.1) *ᵥ intVecToReal a) i + ((b i j : ℚ) : ℝ) = a i + M * l i := congrFun hl i
    rw [show toR (intToRat γ₀.1) *ᵥ intVecToReal a = _ from (intCast_mulVec5 γ₀.1 _).symm, intVecToReal, Rat.cast_intCast] at h2
    have h3 : (γ₀.1 *ᵥ a) i + b i j = a i + M * l i := by exact_mod_cast h2
    exact ⟨l i, by linarith⟩
  have hb : ∀ i j, (M : ℤ) ∣ b i j := fun i j => by simpa using key j 0 i
  refine ⟨?_, fun i j => ?_⟩
  · rw [← e0]
    rcases hG.base.hLiftCongr γ₀ (((X.a2 g M 𝒯 hG.grading_rep).1 γ₀).2 hn) with h1 | h1
    · exact .inl h1
    rcases r.eq_zero_or_pos with h0 | h0
    · exact .inr ⟨h0, h1⟩
    refine .inl fun i _ => False.elim ?_
    have h4 : (4 : ℤ) ∣ M := by exact_mod_cast hG.grading_rep.2.1
    have h5 := h4.trans (key ⟨0, h0⟩ (Pi.single i 1) i)
    have hLtSucc := h4.trans (hb i ⟨0, h0⟩)
    have h7 := (h4.trans (by push_cast; exact dvd_mul_left _ _)).trans (h1 i i)
    simp only [mulVec_single_one, col_apply, Pi.single_eq_same, Matrix.sub_apply, Matrix.neg_apply, one_apply_eq]
      at h5 h7
    omega
  · have h1 : ((γ.1 (e3 g r (.inl i)) (.inr (Fin.natAdd g j)) : ℤ) : ℚ) = b i j :=
      (congrFun (congrFun e _) _).trans (liftMatrix_top_right_apply _ _ _ i j)
    rw [Int.cast_injective h1]
    exact hb i j

theorem sector_and_auxiliary_inputs (hG : Good g M c₀ 𝒯) (T : CoordinateFamily (g + r)) (hT : T ∈ siegelBlockMatrices g r) (T' : CoordinateFamily (g + r)) (hT' : T' ∈ siegelBlockMatrices g r)
    (hp : NonzeroScalarProportional (co M T) (co M T')) : ∃ γ ∈ degree_closure_realization g r M, T' = act2 γ.1 T := by
  have hM := hG.grading_rep.1
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hG.grading_rep.2.1
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨κ, hκ, hKappa⟩ := id hp
  have en := levelThetaNull_smul_of_coord hT hT' hKappa
  obtain ⟨γ₀, hc, hn, hSep10⟩ : ∃ γ₀ : SubFamily g, CongruentMod (2 * M) γ₀.1 1 ∧ (∀ τ ∈ siegelProof g, NonzeroScalarProportional (thetaConstantAtLevel M τ) (thetaConstantAtLevel M (act2 γ₀.1 τ))) ∧
      tau2 T' = act2 γ₀.1 (tau2 T) := by
    obtain ⟨γ₀, h0, hSep10⟩ := hG.base.sep (tau2 T) hT.2 (tau2 T') hT'.2 ⟨κ, hκ, en⟩
    have hn := ((X.a2 g M 𝒯 hG.grading_rep).1 γ₀).1 h0
    rcases hG.base.hLiftCongr γ₀ h0 with h1 | h1
    · exact ⟨γ₀, h1, hn, hSep10⟩
    have ha : ∀ τ ∈ siegelProof g, act2 (-γ₀.1) τ = act2 γ₀.1 τ := fun τ hτ => by
      have e : intToRat (-γ₀.1) = -1 * intToRat γ₀.1 := by ext i j; simp [intToRat]
      rw [(X.routing_lower_bound g).1, (X.routing_lower_bound g).1, e, (((X.routing_lower_bound g).2.2.2 _ ((X.routing_lower_bound g).2.1 γ₀).1).2 τ hτ).2.2 _
        (SymplecticGroup.neg_mem (one_mem _)), ((X.routing_lower_bound g).2.2.1 _).2]
    refine ⟨⟨-γ₀.1, SymplecticGroup.neg_mem γ₀.2⟩, fun i j => ?_, fun τ hτ => (ha τ hτ).symm ▸ hn τ hτ,
      hSep10.trans (ha _ hT.2).symm⟩
    rw [show (-γ₀.1 - 1) i j = -((γ₀.1 - -1) i j) by simp [sub_eq_add_neg, add_comm]]
    exact (h1 i j).neg_right
  have hLaw := levelTheta_transform_of_proportional X.law X.hf hM hG.grading_rep.2.1 hc (τ := tau2 T) hT.2 (hSep10 ▸ en)
  choose l hl using fun j => (X.hf g M hM h2 _ (X.action_mem_siegel3 γ₀ (τ := tau2 T) hT.2)).2.1 _ _
    (projectively_equivalent_trans (projectively_equivalent_symm ⟨κ, hκ, hLaw _⟩) (hSep10 ▸ proportional_levelTheta_of_coord hT hT' hp (degree4 j)))
  obtain ⟨B, hB⟩ : ∃ B : IsPowerProductForm g r ℤ, lowerUnit T' = toR (intToRat γ₀.1) * lowerUnit T + realMatrix (((M : ℤ) • B).map Int.cast) :=
    ⟨Matrix.of fun i j => l j i, Matrix.ext fun i j => by
      have := congrFun (hl j) i
      rw [mulVec_mulVec, pairVector_diag_eq_single, mulVec_single_one, mulVec_single_one] at this
      simpa [realMatrix] using this⟩
  obtain ⟨D, hD⟩ : ∃ D, D = hSignSq T' - hSignSq T -
    local_rules ((2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix (((M : ℤ) • B).map Int.cast)) (toR (intToRat γ₀.1) * lowerUnit T)) := ⟨_, rfl⟩
  have hDSymm : D.IsSymm := hD ▸ (((X.base_ad_cube_mul_vec g r).1 T' hT').2.1.sub ((X.base_ad_cube_mul_vec g r).1 T hT).2.1).sub
    (IsSymm.map (((X.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _) ofReal)
  obtain ⟨γ, h, c, e, hx⟩ := (X.rho_inv_mul_rho g r).2.2.2 γ₀ ((M : ℤ) • B) (-D.map re) (hDSymm.map _).neg
  obtain ⟨k, hk⟩ := h2
  have hEigenAction : ∀ S ∈ siegelBlockMatrices g r, ∀ t : ℂ, thetaConstantAtLevel M (act2 γ₀.1 (tau2 S)) = t • thetaConstantAtLevel M (tau2 S) → ∀ o i,
      co M (act2 γ.1 S) (o, i) = ex (quadraticFormValue (local_rules (realMatrix c)) o / 2) * (t * co M S (o, i)) := fun S hS t ht o i => by
    have e1 : leftRightDotProduct (((M : ℤ) • B) *ᵥ pairSupportIndicator o) = M * M * leftRightDotProduct (B *ᵥ pairSupportIndicator o) := by
      simp only [smul_mulVec, leftRightDotProduct, dotProduct, Finset.mul_sum, Function.comp, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : symplecticPairing (((M : ℤ) • B) *ᵥ pairSupportIndicator o) (finiteIndex i) = M * symplecticPairing (B *ᵥ pairSupportIndicator o) (finiteIndex i) := by
      rw [smul_mulVec]; exact smul_dotProduct _ _ _
    have e3 : (((M * M * leftRightDotProduct (B *ᵥ pairSupportIndicator o) : ℤ) : ℂ) / 2 + ((M * symplecticPairing (B *ᵥ pairSupportIndicator o) (finiteIndex i) : ℤ) : ℂ) / M) =
        ((k * M * leftRightDotProduct (B *ᵥ pairSupportIndicator o) + symplecticPairing (B *ᵥ pairSupportIndicator o) (finiteIndex i) : ℤ) : ℂ) := by
      have : (M : ℂ) = 2 * k := by exact_mod_cast hk
      push_cast
      rw [mul_div_cancel_left₀ _ hM']
      linear_combination ((M : ℂ) * leftRightDotProduct (B *ᵥ pairSupportIndicator o) / 2) * this
    rw [X.coord_action_of_decomp h e hS, levelTheta_transform_of_proportional X.law X.hf hM hG.grading_rep.2.1 hc (τ := tau2 S) hS.2 ht, e1, e2, e3, ex_add, ex_intCast, one_mul,
      coord_eq_levelTheta_mul_exp hS, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨p1, p2, hSubspace⟩ := X.action_components_of_decomp h e hT
  have hSubspaceEq : hSignSq (act2 γ.1 T) + D = local_rules (realMatrix c) + hSignSq T' := by
    rw [hSubspace, hD]
    ext i j
    simp only [local_rules, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, ofReal_add]
    ring
  have hq : ∀ o, ex (quadraticFormValue D o / 2) = 1 := fun o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.hf g M hM ⟨k, hk⟩ (tau2 T') hT'.2).1 (lowerUnit T' *ᵥ normExponent o))
    have h1 := hEigenAction T hT κ (hSep10 ▸ en) o i
    rw [show κ * co M T (o, i) = co M T' (o, i) from (congrFun hKappa _).symm, coord_eq_levelTheta_mul_exp (X.arithmeticAction_mem_of_terms h hT), coord_eq_levelTheta_mul_exp hT', p1, p2,
      ← hSep10, ← hB, mul_left_comm, ← ex_add, ← add_div, ← quadValue_add, ← hSubspaceEq, quadValue_add, add_div, ex_add, ← mul_assoc] at h1
    exact (mul_eq_left₀ (mul_ne_zero hi (ex_ne_zero _))).1 h1.symm
  have hRulesEq : local_rules (realMatrix c) = D := Matrix.ext fun i j => by
    choose n hn using fun o => exists_int_of_ex_eq_one (hq o)
    obtain ⟨a, ha⟩ : ∃ a : ℤ, D i j = a := by
      rcases entry_eq_or_twice_entry_eq_polarization hDSymm i j with h1 | ⟨o, h1⟩
      · exact ⟨2 * n (degree4 i), by push_cast; linear_combination h1 + 2 * hn (degree4 i)⟩
      · exact ⟨n o - n (degree4 i) - n (degree4 j), by
          push_cast; linear_combination (1 / 2 : ℂ) * h1 + hn o - hn (degree4 i) - hn (degree4 j)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : ℤ, c i j = a' := by
      have h1 : ((γ.1 (e3 g r (.inr (.inl i))) (e3 g r (.inr (.inr j))) : ℤ) : ℚ) = _ :=
        (congrFun (congrFun e _) _).trans (liftMatrix_middle_right_apply _ _ _ i j)
      have h3 : (((M : ℤ) • B).map (Int.cast : ℤ → ℚ))ᵀ * J (Fin g) ℚ * ((M : ℤ) • B).map Int.cast =
          (((M : ℤ) • B)ᵀ * J (Fin g) ℤ * ((M : ℤ) • B)).map (Int.castRingHom ℚ) := by
        rw [Matrix.map_mul, Matrix.map_mul]
        congr 2
        ext (i | i) (j | j) <;> simp [J, one_apply]
      replace h1 := h1.trans (congrArg (fun A : ReducedFourVertexData r ℚ => c i j - 2⁻¹ * A i j) h3)
      rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.map_apply, Matrix.smul_apply] at h1
      generalize (Bᵀ * J (Fin g) ℤ * ((M : ℤ) • B)) i j = w at h1
      have h4 : (M : ℚ) = 2 * k := by exact_mod_cast hk
      refine ⟨γ.1 (e3 g r (.inr (.inl i))) (e3 g r (.inr (.inr j))) + k * w, ?_⟩
      simp only [smul_eq_mul, eq_intCast, Int.cast_mul, Int.cast_natCast, Int.cast_add] at h1 ⊢
      rw [h1, h4]; ring
    have h5 := abs_le.1 (hx i j)
    simp only [Matrix.neg_apply, Matrix.map_apply, ha, ha', intCast_re, Rat.cast_intCast] at h5
    have hLtSucc : a' < a + 1 := by exact_mod_cast (by linarith [h5.2] : (a' : ℝ) < a + 1)
    have h7 : a < a' + 1 := by exact_mod_cast (by linarith [h5.1] : (a : ℝ) < a' + 1)
    simp only [local_rules, realMatrix, Matrix.map_apply, ha, ha', Rat.cast_intCast, ofReal_intCast]
    rw [show a' = a by omega]
  rw [hRulesEq] at hEigenAction hSubspaceEq
  refine ⟨γ, (X.mem_projStabilizer_iff γ).2 ⟨h, fun S hS => ?_⟩, ?_⟩
  · obtain ⟨t, ht, e'⟩ := hn (tau2 S) hS.2
    exact ⟨t, ht, funext fun ⟨o, i⟩ => by rw [hEigenAction S hS t e', hq, one_mul]; rfl⟩
  · rw [← ((X.base_ad_cube_mul_vec g r).1 T' hT').1, ← ((X.base_ad_cube_mul_vec g r).1 _ (X.arithmeticAction_mem_of_terms h hT)).1, p1, p2, ← hSep10, ← hB,
      add_right_cancel (hSubspaceEq.trans (add_comm _ _))]

theorem theta_tangent_eq_zero_of_proportional (hG : Good g M c₀ 𝒯) (T : CoordinateFamily (g + r)) (hT : T ∈ siegelBlockMatrices g r) (Δ : CoordinateFamily (g + r)) (s : ℂ) (hΔ : Δ.IsSymm)
    (hd : ∀ k, deriv (fun t : ℂ => co M (T + t • Δ) k) 0 = s * co M T k) : Δ = 0 := by
  have hF := X.hf g M hG.grading_rep.1 (dvd_trans ⟨2, rfl⟩ hG.grading_rep.2.1) (tau2 T) hT.2
  have hs : ∀ t : ℂ, (T + t • Δ).IsSymm := fun t => hT.1.add (hΔ.smul t)
  have t1 : ∀ t : ℂ, tau2 (T + t • Δ) = tau2 T + t • tau2 Δ := fun _ => rfl
  have t2 : ∀ t : ℂ, traceOrthogonalCenter (T + t • Δ) = traceOrthogonalCenter T + t • traceOrthogonalCenter Δ := fun _ => rfl
  have hEstimate13 : ∀ t : ℂ, (T + t • Δ).submatrix (Fin.natAdd g) (Fin.natAdd g) =
    T.submatrix (Fin.natAdd g) (Fin.natAdd g) + t • Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) := fun _ => rfl
  have h0 : ∀ c, deriv (fun t : ℂ => thetaConstantAtLevel M (tau2 T + t • tau2 Δ) c) 0 = s * thetaConstantAtLevel M (tau2 T) c := fun c => by
    simpa only [coord_none_eq_thetaNull (hs _), coord_none_eq_thetaNull hT.1, t1] using hd (none, c)
  have h1 : tau2 Δ = 0 := hG.base.theta_tangent_eq_zero_of_proportional (tau2 T) hT.2 _ s (hΔ.submatrix _) h0
  obtain rfl : s = 0 := by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ((X.a2 g M 𝒯 hG.grading_rep).2.2.2.1 (tau2 T) hT.2)
    have := h0 c
    simp only [h1, smul_zero, add_zero, deriv_const] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hc
  have h2 : ∀ k, HasDerivAt (fun t : ℂ => co M (T + t • Δ) k) 0 0 := fun k => by
    have d0 : DifferentiableAt ℂ (fun (t : ℂ) i j => T i j + t * Δ i j) 0 := by fun_prop
    have d1 := DifferentiableAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => rankStructure (Matrix.of T') (charVector k)) 0
      (by simpa only [zero_mul, add_zero] using (((X.b1 g r).1 T hT).2.2.1 (charVector k)).differentiableAt) d0
    have d2 : DifferentiableAt ℂ (fun t : ℂ => co M (T + t • Δ) k) 0 := by
      simp only [coord_eq_mixedTheta]; exact d1
    have := d2.hasDerivAt
    rwa [hd, zero_mul] at this
  generalize hW : T.submatrix (Fin.natAdd g) (Fin.natAdd g) = W at hEstimate13
  have h3 : ∀ (t : ℂ) o (c : LayeredIndex g M), co M (T + t • Δ) (o, c) = shiftedTeich (tau2 T) (fun i => ((c i : ℕ) : ℝ) / M)
      (traceOrthogonalCenter T *ᵥ realPeriodCoords (normExponent o) + t • traceOrthogonalCenter Δ *ᵥ realPeriodCoords (normExponent o)) *
        ex ((quadraticFormValue W o + t * quadraticFormValue (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o) / 2) := fun t o c => by
    rw [coord_eq_shiftedTheta_mul_exp (hs t), t1, t2, hEstimate13, h1, smul_zero, add_zero, castQ_pairVector_eq_castZ, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul]
    rfl
  have h4 : ∀ o, traceOrthogonalCenter Δ *ᵥ realPeriodCoords (normExponent o) = 0 := fun o => by
    obtain ⟨η, hη⟩ := stripParam_surjective (τ := tau2 T) hT.2 (traceOrthogonalCenter Δ *ᵥ realPeriodCoords (normExponent o))
    obtain ⟨y, hy⟩ := stripParam_surjective (τ := tau2 T) hT.2 (traceOrthogonalCenter T *ᵥ realPeriodCoords (normExponent o))
    generalize quadraticFormValue (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) = q at h3
    let G : ℂ → ℂ := fun t => ex (-((finiteness_statement_holds y + t • finiteness_statement_holds η) ⬝ᵥ (periodMap2 (tau2 T) y + t • periodMap2 (tau2 T) η)) / 2 -
      (quadraticFormValue W o + t * q o) / 2)
    have hGDiff : DifferentiableAt ℂ G 0 := by unfold G ex dotProduct; fun_prop
    have e : ∀ (t : ℝ) c, eval2 M (tau2 T) (y + t • η) c = G t * co M (T + (t : ℂ) • Δ) (o, c) := fun t c => by
      rw [h3, eval2, lower_tail_eq_ex_mul (τ := tau2 T) hT.2.1, bottomCoords_add, bottomCoords_smul, stripParam_add, stripParam_smul, ← hy, ← hη, mul_left_comm, ← ex_add,
        sub_add_cancel, mul_comm]
    have := hF.2.2.1 y η (deriv G 0 / G 0) fun c => by
      have d := (hGDiff.hasDerivAt.mul (h2 (o, c))).comp_ofReal (z := 0)
      have e0 := e 0 c
      rw [zero_smul, add_zero, ofReal_zero] at e0
      simp only [e]
      rw [e0, ← mul_assoc, div_mul_cancel₀ _ (show G 0 ≠ 0 from ex_ne_zero _)]
      rw [mul_zero, add_zero] at d
      exact d
    rw [← hη, this, ← zero_smul ℝ (0 : SymplecticIndex g → ℝ), stripParam_smul, ofReal_zero, zero_smul]
  have h5 : ∀ o, quadraticFormValue (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o = 0 := fun o => by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (hF.1 (lowerUnit T *ᵥ normExponent o))
    rw [eval2, lower_tail_eq_ex_mul (τ := tau2 T) hT.2.1, pairedStripParam_eq hT] at hc
    have d := h2 (o, c)
    simp only [h3, h4, smul_zero, add_zero] at d
    generalize quadraticFormValue (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o = q at d ⊢
    have d1 := ((((((hasDerivAt_id (0 : ℂ)).mul_const q).const_add (quadraticFormValue W o)).div_const 2).const_mul
      (2 * Real.pi * I)).cexp).const_mul (shiftedTeich (tau2 T) (fun i => ((c i : ℕ) : ℝ) / M) (traceOrthogonalCenter T *ᵥ realPeriodCoords (normExponent o)))
    have d2 := (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 (d1.unique d)).resolve_left
      (right_ne_zero_of_mul hc))).resolve_left (exp_ne_zero _))).resolve_left two_pi_I_ne_zero
    linear_combination 2 * d2
  have hLtSucc : ∀ i j, Δ (Fin.castAdd r i) (Fin.natAdd g j) = 0 := fun i j => by
    have := congrFun (h4 (degree4 j)) i
    rwa [complexPairVector_diag_eq_single, mulVec_single_one] at this
  ext a b
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) b
  · exact congrFun (congrFun h1 i) j
  · exact hLtSucc i j
  · exact (hΔ.apply _ _).trans (hLtSucc j i)
  · rcases entry_eq_or_twice_entry_eq_polarization (hΔ.submatrix (Fin.natAdd g)) i j with h | ⟨o, h⟩
    · exact h.trans (h5 _)
    · rw [h5, h5, h5, sub_zero, sub_zero] at h
      exact (mul_eq_zero.1 h).resolve_left two_ne_zero

end ThetaTransformationHypotheses

end MixedShimura2.B
