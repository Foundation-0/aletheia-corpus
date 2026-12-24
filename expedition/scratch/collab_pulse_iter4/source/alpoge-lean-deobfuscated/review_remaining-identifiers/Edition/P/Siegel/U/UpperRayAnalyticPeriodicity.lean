/- Reading edition
Proves the exponential ray parametrisation is analytic and invariant under integer
translation, that the target region is closed under such shifts and contains i, and
records basic action compatibility facts.
-/

import P.Siegel.S.SiegelActionBasics
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
variable {g : ℕ}

theorem upperRay_analytic {d : Type} [Fintype d] (r : ℝ) (y : d → ℂ) (D : Set ℂ) : AnalyticOnNhd ℂ (upperRay r y) D := by
  refine analyticOnNhd_pi_iff.2 ?_
  rintro (_ | i)
  · exact analyticOnNhd_const.mul (analyticOnNhd_const.mul analyticOnNhd_id).cexp
  · exact analyticOnNhd_const

theorem upperRay_add_nat {d : Type} (r : ℝ) (y : d → ℂ) (u : ℂ) (m : ℕ) : upperRay r y (u + m) = upperRay r y u := by
  funext i
  rcases i with _ | i
  · change (r : ℂ) * ex (u + m) = r * ex u
    unfold ex
    rw [mul_add, Complex.exp_add, mul_comm _ (m : ℂ), Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · rfl

theorem transform_mul (hSum8 : AnalyticUniformization.hLambdaBounds) {e : Type} (γ δ : SubFamily g) (q : StepFiber g e) (hq : q.1 ∈ heightSubmodule g) :
    actFiber (γ * δ) q = actFiber γ (actFiber δ q) := Prod.ext (((hSum8 g).2.2.2 δ _ hq).2.2.2 γ) rfl

theorem action_inv_action7 (hSum8 : AnalyticUniformization.hLambdaBounds) {e : Type} (γ : SubFamily g) (q : StepFiber g e) (hq : q.1 ∈ heightSubmodule g) : actFiber γ⁻¹ (actFiber γ q) = q := by
  rw [← transform_mul hSum8 _ _ _ hq, inv_mul_cancel]
  exact Prod.ext ((hSum8 g).2.2.1 _ hq) rfl

theorem add_nat_mem_region (u : ℂ) (hu : u ∈ upperHalf) (m : ℕ) : u + m ∈ upperHalf := by simpa [upperHalf] using hu
theorem I_mem_region : I ∈ upperHalf := by simp [upperHalf]

theorem analyticOnNhd_fst {e : Type} [Fintype e] {β : ℂ → StepFiber g e} {D : Set ℂ} (h : AnalyticOnNhd ℂ β D) :
    AnalyticOnNhd ℂ (fun u => (β u).1) D := fun u hu => analyticAt_fst.comp (h u hu)

theorem monoElt : HeightReductionImplication := by
  classical
  intro hSum8 hStep53 hDefinable2 uniq g d e _ _ h S Γ X r y hS hH hO hTerm
  have hact : ∀ β, IsUpperRayLift S r y β → ∀ γ ∈ Γ, IsUpperRayLift S r y fun u => actFiber γ (β u) := fun β hβ γ hγ =>
    ⟨(((hStep53 g).2.2 γ).1.comp (analyticOnNhd_fst hβ.1) fun u hu => hH _ (hβ.2 u hu)).prod
      fun u hu => analyticAt_snd.comp (hβ.1 u hu), fun u hu => hS.exists_stabilize_of_monotone γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', IsUpperRayLift S r y β → IsUpperRayLift S r y β' → ∀ u ∈ upperHalf, β u = β' u → Set.EqOn β β' upperHalf :=
    fun β β' h1 h2 => uniq g _ e h S Γ hS ℂ upperHalf (upperRay r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (upperRay_analytic r y upperHalf).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I I_mem_region e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := hDefinable2 g _ e h S Γ hS _ (upperRay_analytic r y upperHalf) hTerm u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, hT2⟩ := hO (upperRay r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, actFiber γ (β (I + j)) ∈ T := fun j =>
    hT2 _ (by rw [← upperRay_add_nat r y I j]; exact hβ.2 _ (add_nat_mem_region _ I_mem_region j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, actFiber (γ j) (β (I + j)) = actFiber (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ upperHalf, β (u + m) = actFiber ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => add_nat_mem_region u hu m,
      fun u hu => by rw [← upperRay_add_nat r y u m]; exact hβ.2 _ (add_nat_mem_region u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (add_nat_mem_region _ I_mem_region j) ?_
    rw [transform_mul hSum8 _ _ _ (hH _ (hβ.2 _ (add_nat_mem_region _ I_mem_region j))), e0, action_inv_action7 hSum8 _ _ (hH _ (hβ.2 _ (add_nat_mem_region _ I_mem_region _))),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → actFiber (γ j) (β (I + j)) = actFiber (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ upperHalf, β (u + m) = actFiber T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => actFiber (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

theorem controlled_approx_of_same_point : LocalFibreComparisonReduction := by
  intro _ hStep53 hDefinable _ g d e _ _ h S Γ b hS hH hb
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hS.loc b hb
  refine ⟨r / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e0⟩ := h2 _ hq (ball_subset_ball (by linarith) hw)
  obtain ⟨han, hAnalytic⟩ := h1 σ hσ
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < r / 2 := by simpa [dist_eq_norm] using hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  have hf : AnalyticOnNhd ℂ (fun t : ℂ => σ (b + t • (w - b))) (ball 0 2) :=
    han.comp (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl
  have hRectifiable : SubmoduleReindexing.IsAnalyticDisc ⟨0, 2, fun t => act5 γ (σ (b + t • (w - b))).1⟩ :=
    ⟨two_pos, ((hStep53 g).2.2 γ).1.comp (analyticOnNhd_fst hf) fun t ht => hH _ (hAnalytic _ (hl t ht)),
      fun t ht => hH _ (hS.exists_stabilize_of_monotone γ hγ _ (hAnalytic _ (hl t ht)))⟩
  have := hDefinable g _ hRectifiable 1 (by simp)
  simp only [sub_zero, norm_one, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  refine ⟨actFiber γ (σ b), hS.exists_stabilize_of_monotone γ hγ _ (hAnalytic b (mem_ball_self hr)), ?_⟩
  have e1 : q = actFiber γ (σ w) := e0
  rw [e1]
  norm_num at this
  exact this

end Siegel2.uniformHeightOrSubspace
