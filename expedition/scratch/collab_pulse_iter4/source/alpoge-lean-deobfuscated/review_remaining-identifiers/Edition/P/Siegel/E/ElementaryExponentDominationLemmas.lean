/- Reading edition
Proves elementary real inequalities showing that a single power of X dominates given cubic
and binomial expressions for X ≥ 2, and that exp V dominates small exponential and
quadratic terms.
-/

import P.Siegel.U.UpperRayAnalyticPeriodicity
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
variable {g : ℕ}

theorem exists_pow_dominates_cubic_and_sum (c₁ C c₀ : ℕ) : ∃ c : ℕ, ∀ X : ℝ, 2 ≤ X →
    3 * ((C + 3) * (X ^ (c₁ + 1)) ^ 3) ≤ X ^ c ∧ (X + X ^ c₁) ^ c₀ ≤ X ^ c := by
  refine ⟨3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀, fun X hX => ⟨?_, ?_⟩⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]

theorem pow_two_mul_three_and_sq_le_exp (k m : ℕ) (V : ℝ) (hk : (k : ℝ) + 2 ≤ V) (hm : 2 * (m : ℝ) + 2 ≤ V) :
    (2 : ℝ) ^ k * 3 ≤ Real.exp V ∧ (m : ℝ) ^ 2 + 4 ≤ Real.exp V := by
  constructor
  · refine le_trans ?_ (Real.exp_le_exp.2 hk)
    rw [Real.exp_add, ← Real.exp_one_pow]
    exact mul_le_mul (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) k)
      (by linarith [Real.add_one_le_exp 2]) zero_le_three (by positivity)
  · refine le_trans ?_ (Real.exp_le_exp.2 hm)
    have h1 := Real.add_one_le_exp ((m : ℝ) + 1)
    have h2 : (0 : ℝ) ≤ m := by positivity
    rw [show 2 * (m : ℝ) + 2 = (m + 1) + (m + 1) by ring, Real.exp_add]
    nlinarith

theorem zilber_pink2 : TaggedIndexAssembly := by
  classical
  intro hSum _ hRecursiveBound hExpArith intMatrixCastLinearMap short hCoordEqOne ch hChartBound monoElt hControlled ind bp hProjectionData weightedColumnBlocks g c₀
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := short
  obtain ⟨c, hc⟩ := exists_pow_dominates_cubic_and_sum c₁ C c₀
  obtain ⟨_, -, hCoordG⟩ := hCoordEqOne g
  obtain ⟨_, -, E2⟩ := hCoordEqOne (g + g)
  refine ⟨c, fun d e _ _ X h S Γ ρ hX hXBound hz hS hH hcon hB h4 hO hA => ?_⟩
  obtain ⟨n1, hNSpec⟩ := hc X hX
  have hF := weightedColumnBlocks g _ e _ S Γ ρ hS hH hcon hB h4
  obtain ⟨r, ε, a, o, D, hr, hε, hASpec, hD, ho, hfin, hnon, hcard, hsep, hSpec⟩ :=
    bp d h X hX hXBound (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := hASpec a (mem_ball_self hε) I I_mem_region
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hPowMono : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, hValid, hc0, hR, hk, hBall, hgen, hrep⟩ := short _ _ e _ S Γ _ o _ (X ^ (c₁ + 1)) hS hH hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg hPowMono))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (hRecursiveBound _ _ e _ S Γ hS hcon.nonempty _ hb)
    (intMatrixCastLinearMap _ _ e _ D S Γ _ o hS hH hcon.isPreconnected hD ho)
  have hPowCube : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hCNonneg : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  have hKBound : (k : ℝ) + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have hXBound2 : 2 * X + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have hSumBound2 : X + X ^ c₁ ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  generalize (C + 3) * (X ^ (c₁ + 1)) ^ 3 = V at hKBound hXBound2 hSumBound2 n1
  generalize X ^ c = W at n1 hNSpec ⊢
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hExpMul : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hOnePow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hInitial := (pow_two_mul_three_and_sq_le_exp k 0 V hKBound (by simp; linarith)).1
  obtain ⟨hπ, -, hpr, hWitness⟩ := hProjectionData g
  have han : ∀ j (D : Set (Point3 (g + g))), AnalyticOnNhd ℂ (blockComponent3 j) D := fun j D => by
    obtain ⟨π, hπ⟩ := hπ j
    rw [← funext hπ]
    exact π.analyticOnNhd D
  have hd : ∀ p ∈ S, p.2.1 = blockDiagPoint fun j => blockComponent3 j p.2.1 := fun p hp => by
    obtain ⟨v, e0⟩ := hB.1 p hp
    rw [e0, funext (hWitness v).1]
  have hm : ∀ p ∈ S, ∀ j, blockComponent3 j p.2.1 ∈ heightSubmodule g := fun p hp j => hpr j (hH p hp)
  have hact : ∀ p ∈ S, ∀ (γ : Γ) j, blockComponent3 j (act5 γ.1 p.2.1) = act5 (ρ j γ) (blockComponent3 j p.2.1) := fun p hp γ j => by
    have := ((hWitness _).2 (hm p hp)).2.2.1 γ.1 _ (hB.2 γ)
    rw [← hd p hp] at this
    rw [this, (hWitness _).1]
  have hE : ∀ p ∈ S, ∀ q ∈ S, ∀ κ, Eqv κ (sym p.2.1) (sym q.2.1) →
      ∀ j, Eqv κ (sym (blockComponent3 j p.2.1)) (sym (blockComponent3 j q.2.1)) := fun p hp q hq κ hκ =>
    ((hWitness _).2 (hm p hp)).2.2.2 κ _ (hm q hq) (by rwa [← hd p hp, ← hd q hq])
  obtain ⟨hA0, h₀⟩ := hBall 0 (mem_ball_self hValid.1)
  obtain ⟨ε', hε', hEpsApprox⟩ := hControlled _ _ e _ S Γ _ hS hH hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have hY := hASpec y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : upperRay r y I ∈ ball (upperRay r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨hMonoLeft, hMonoRight⟩ := monoElt _ d e _ S Γ X r y hS hH hO hY
  obtain ⟨T₀, hT₀, hTS, hT0Spec⟩ := hO (upperRay r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, IsUpperRayLift S r y β ∧ β I = actFiber γ (T₀.equivFin.symm i).1 ∧
      Eqv (Real.exp V) (sym (a₀.β 0)) (sym (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', e3⟩ := hEpsApprox _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := hMonoLeft I I_mem_region _ (hS.exists_stabilize_of_monotone γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, ?_⟩
    have e2 := ((ch _ k a₀ hValid).1 a' hst).2.1
    rw [hc0, e0] at e2
    have hDivEq8 := (((E2 _ (hH _ hq')).2.2.2 _ (hH _ hq)).2 3 (by norm_num) e3).2.2.2.1 γ
    rw [← sym_action_eq hSum γ _ (hH _ hq'), ← sym_action_eq hSum γ _ (hH _ hq)] at hDivEq8
    have hTrans := (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.exists_stabilize_of_monotone γ hγ _ hq'))).2 _ hOnePow e2).2.2.1 3 _ zero_le_three hDivEq8
    rw [e1]
    exact (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.exists_stabilize_of_monotone γ hγ _ hq))).2 _ (by linarith) hTrans).2.1 _ hInitial
  choose β γ hγ hβ hBetaMem3 hMem55 using h1
  have h2 := fun i => (hMonoRight _ (hβ i)).2
  choose remaining_condition T hT hp0 hpX hper using h2
  have hM := fun i j => hChartBound g (remaining_condition i) (fun u => blockComponent3 j (β i u).1) (ρ j ⟨T i, hT i⟩)
    ((han j Set.univ).comp (analyticOnNhd_fst (hβ i).1) (Set.mapsTo_univ _ _)) (fun u hu => hm _ ((hβ i).2 u hu) j) (hp0 i)
    (hF.four j _) fun u hu => by
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) ⟨T i, hT i⟩ j
  have hs₀ : ∀ j, sym (blockComponent3 j (a₀.β 0)) ∈ siegelProof g := hm _ h₀
  have hsa : ∀ v ∈ heightSubmodule g, ∀ δ : SubFamily g, act2 δ.1 (sym v) ∈ siegelProof g := fun v hWitness δ => by
    rw [← sym_action_eq hSum δ v hWitness]
    exact ((hSum g).2.2.2 δ v hWitness).2.1
  have hMapValid : (a₀.map (blockComponent3 false)).IsAnalyticDisc :=
    (((ch _ 0 a₀ hValid).1 a₀ ⟨fun _ => a₀, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).2.2 g _ (han false _)
      (hpr false)).1
  refine ⟨r, y, T₀.card, β, remaining_condition, fun i => ⟨T i, hT i⟩, _, a₀.map (blockComponent3 false), fun j => sym (blockComponent3 j (a₀.β 0)),
    ⟨hind, hr, hY, hT₀, hβ, fun β' hβ' => ?_, hMonoLeft, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => (hM i j).2.2.1, fun i j => (hM i j).2.2.2.1⟩,
    ⟨by linarith, hF, hgen, ⟨hMapValid, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, ⟨_, h₀, rfl⟩, rfl⟩,
      ⟨k + 1, by push_cast; linarith, fun δ hδ => ?_⟩, fun δ hδ j => ?_, fun m Q hQ hQDeg hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I I_mem_region
    obtain ⟨δ, hδ, hmem⟩ := hT0Spec _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (hMonoRight _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [hBetaMem3, Equiv.symm_apply_apply, ← transform_mul hSum _ _ _ (hH _ hq), action_inv_action7 hSum _ _ (hH _ hq)]
  · have s1 := (((ch _ k a₀ hValid).1 _ hδ).2.2 g _ (han false _) (hpr false)).2
    have s2 := (ch g k _ ((ch g k _ hMapValid).1 _ s1).1).2.1 ((a₀.map (blockComponent3 false)).map (act5 (ρ false δ))) rfl rfl
      fun t ht => by
        obtain ⟨ξ, hξ⟩ := hBall t (hc0 ▸ ht)
        exact hact _ hξ δ false
    exact (hExpArith _ Unit IntegralAdjoints (fun _ _ => True) k 1 _ _ _).2.1 s1
      ((hExpArith _ Unit IntegralAdjoints (fun _ _ => True) k 1 _ _ (a₀.map (blockComponent3 false))).2.2.2.1.1 s2)
  · have e2 : Eqv (2 ^ k) (sym (a₀.β a₀.c)) (sym (act5 δ.1 (a₀.β a₀.c))) := ((ch _ k a₀ hValid).1 _ hδ).2.1
    rw [hc0] at e2
    have e3 : Eqv (2 ^ k) (sym (blockComponent3 j (a₀.β 0))) (sym (blockComponent3 j (act5 δ.1 (a₀.β 0)))) :=
      hE _ h₀ _ (hS.exists_stabilize_of_monotone δ.1 δ.2 _ h₀) _ e2 j
    rw [hact _ h₀ δ j, sym_action_eq hSum _ _ (hm _ h₀ j)] at e3
    exact (((hCoordG _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ hOnePow e3).2.1 _
      (le_trans (by linarith) (hInitial.trans (Real.exp_le_exp.2 (by linarith))))
  · obtain ⟨ξ, hξ⟩ := hBall ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨𝔥, N, a1, a2, a3⟩ := (hA _ (by linarith) _ hξ (hSpec m Q hQ hQDeg)).1
    exact ⟨_, ⟨_, hξ, rfl⟩, rfl, 𝔥, N, a1, a2, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := hSpec 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, hα⟩ := (hA _ hx0 _ h₀ this).2
    refine ⟨α, fun i j => ?_⟩
    rw [← sym_action_eq hSum α _ (hm _ h₀ false)]
    exact (hα i j).trans (Real.exp_le_exp.2 hNSpec)
  · have hI := (hβ i).2 I I_mem_region
    have e1 : Eqv (Real.exp V) (sym (blockComponent3 j (a₀.β 0))) (sym (blockComponent3 j (β i I).1)) := hE _ h₀ _ hI _ (hMem55 i) j
    have hSymMem : sym (blockComponent3 j (β i I).1) ∈ siegelProof g := hm _ hI j
    have hp := (pow_two_mul_three_and_sq_le_exp k (remaining_condition i) V hKBound (by linarith [hpX i])).2
    have hp1 : (1 : ℝ) ≤ remaining_condition i := by exact_mod_cast hp0 i
    obtain ⟨f1, -, f2, -⟩ := ((hCoordG _ (hs₀ j)).2.2.2 _ hSymMem).2 _ hV1 e1
    have hOneLeExpSq : 1 ≤ Real.exp V * Real.exp V := one_le_mul_of_one_le_of_one_le hV1 hV1
    refine ⟨?_, fun b hb => ?_⟩
    · have e2 := (((hCoordG _ hSymMem).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ (by nlinarith) (hM i j).2.2.2.2.1).2.1 _ hp
      have e3 := (((hCoordG _ hSymMem).2.2.2 _ (hs₀ j)).2 _ hV1 f1).2.2.2.1 (ρ j ⟨T i, hT i⟩)
      have hDivEq8 := (((hCoordG _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ hOneLeExpSq (f2 _ _ (Real.exp_pos V).le e2)).2.2.1 _ _
        (Real.exp_pos V).le e3
      exact (((hCoordG _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ (one_le_mul_of_one_le_of_one_le hOneLeExpSq hV1) hDivEq8).2.1 _ hVW
    · have e2 := (((hCoordG _ hSymMem).2.2.2 _ hb.1).2 _ (by linarith) ((hM i j).2.2.2.2.2 b hb)).2.1 _
        (le_trans (by nlinarith [sq_nonneg ((remaining_condition i : ℝ) - 2)]) hp)
      exact (((hCoordG _ (hs₀ j)).2.2.2 _ hb.1).2 _ hOneLeExpSq (f2 _ _ (Real.exp_pos V).le e2)).2.1 _ hExpMul

end Siegel2.uniformHeightOrSubspace
