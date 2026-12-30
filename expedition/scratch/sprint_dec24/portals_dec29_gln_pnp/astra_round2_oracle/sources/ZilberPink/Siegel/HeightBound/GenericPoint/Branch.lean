import ZilberPink.Siegel.HeightBound.GenericPoint.Monodromy
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
variable {g : ℕ}

theorem analyticOnNhd_ray {d : Type} [Fintype d] (r : ℝ) (y : d → ℂ) (D : Set ℂ) : AnalyticOnNhd ℂ (ray r y) D := by
  refine analyticOnNhd_pi_iff.2 ?_
  rintro (_ | i)
  · exact analyticOnNhd_const.mul (analyticOnNhd_const.mul analyticOnNhd_id).cexp
  · exact analyticOnNhd_const

theorem ray_add_natCast {d : Type} (r : ℝ) (y : d → ℂ) (u : ℂ) (m : ℕ) : ray r y (u + m) = ray r y u := by
  funext i
  rcases i with _ | i
  · change (r : ℂ) * ex (u + m) = r * ex u
    unfold ex
    rw [mul_add, Complex.exp_add, mul_comm _ (m : ℂ), Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · rfl

theorem fibreAction_mul (j2 : AxSchanuelOnArc.J2) {e : Type} (γ δ : Sp g) (q : Fib g e) (hq : q.1 ∈ HS g) :
    actF (γ * δ) q = actF γ (actF δ q) := Prod.ext (((j2 g).2.2.2 δ _ hq).2.2.2 γ) rfl

theorem actF_inv_actF₂ (j2 : AxSchanuelOnArc.J2) {e : Type} (γ : Sp g) (q : Fib g e) (hq : q.1 ∈ HS g) : actF γ⁻¹ (actF γ q) = q := by
  rw [← fibreAction_mul j2 _ _ _ hq, inv_mul_cancel]
  exact Prod.ext ((j2 g).2.2.1 _ hq) rfl

theorem add_natCast_mem_halfPlane (u : ℂ) (hu : u ∈ UpperHalfPlaneSet₃) (m : ℕ) : u + m ∈ UpperHalfPlaneSet₃ := by simpa [UpperHalfPlaneSet₃] using hu
theorem I_mem_Hc₂ : I ∈ UpperHalfPlaneSet₃ := by simp [UpperHalfPlaneSet₃]

theorem analyticOnNhd_branch_fst {e : Type} [Fintype e] {β : ℂ → Fib g e} {D : Set ℂ} (h : AnalyticOnNhd ℂ β D) :
    AnalyticOnNhd ℂ (fun u => (β u).1) D := fun u hu => analyticAt_fst.comp (h u hu)

theorem br : BranchPeriodicityOfParts := by
  classical
  intro j2 j3 c2e uniq g d e _ _ h S Γ X r y hS hH hO hne
  have hact : ∀ β, Branch S r y β → ∀ γ ∈ Γ, Branch S r y fun u => actF γ (β u) := fun β hβ γ hγ =>
    ⟨(((j3 g).2.2 γ).1.comp (analyticOnNhd_branch_fst hβ.1) fun u hu => hH _ (hβ.2 u hu)).prod
      fun u hu => analyticAt_snd.comp (hβ.1 u hu), fun u hu => hS.stable γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', Branch S r y β → Branch S r y β' → ∀ u ∈ UpperHalfPlaneSet₃, β u = β' u → Set.EqOn β β' UpperHalfPlaneSet₃ :=
    fun β β' h1 h2 => uniq g _ e h S Γ hS ℂ UpperHalfPlaneSet₃ (ray r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (analyticOnNhd_ray r y UpperHalfPlaneSet₃).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I I_mem_Hc₂ e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := c2e g _ e h S Γ hS _ (analyticOnNhd_ray r y UpperHalfPlaneSet₃) hne u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, hall⟩ := hO (ray r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, actF γ (β (I + j)) ∈ T := fun j =>
    hall _ (by rw [← ray_add_natCast r y I j]; exact hβ.2 _ (add_natCast_mem_halfPlane _ I_mem_Hc₂ j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, actF (γ j) (β (I + j)) = actF (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ UpperHalfPlaneSet₃, β (u + m) = actF ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => add_natCast_mem_halfPlane u hu m,
      fun u hu => by rw [← ray_add_natCast r y u m]; exact hβ.2 _ (add_natCast_mem_halfPlane u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (add_natCast_mem_halfPlane _ I_mem_Hc₂ j) ?_
    rw [fibreAction_mul j2 _ _ _ (hH _ (hβ.2 _ (add_natCast_mem_halfPlane _ I_mem_Hc₂ j))), e0, actF_inv_actF₂ j2 _ _ (hH _ (hβ.2 _ (add_natCast_mem_halfPlane _ I_mem_Hc₂ _))),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → actF (γ j) (β (I + j)) = actF (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ UpperHalfPlaneSet₃, β (u + m) = actF T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => actF (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

theorem near : NearbyOfParts := by
  intro _ j3 ha2 _ g d e _ _ h S Γ b hS hH hb
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hS.loc b hb
  refine ⟨r / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e0⟩ := h2 _ hq (ball_subset_ball (by linarith) hw)
  obtain ⟨han, hin⟩ := h1 σ hσ
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < r / 2 := by simpa [dist_eq_norm] using hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  have hf : AnalyticOnNhd ℂ (fun t : ℂ => σ (b + t • (w - b))) (ball 0 2) :=
    han.comp (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl
  have hok : El.ok ⟨0, 2, fun t => actV γ (σ (b + t • (w - b))).1⟩ :=
    ⟨two_pos, ((j3 g).2.2 γ).1.comp (analyticOnNhd_branch_fst hf) fun t ht => hH _ (hin _ (hl t ht)),
      fun t ht => hH _ (hS.stable γ hγ _ (hin _ (hl t ht)))⟩
  have := ha2 g _ hok 1 (by simp)
  simp only [sub_zero, norm_one, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  refine ⟨actF γ (σ b), hS.stable γ hγ _ (hin b (mem_ball_self hr)), ?_⟩
  have e1 : q = actF γ (σ w) := e0
  rw [e1]
  norm_num at this
  exact this

end SiegelZilberPink.SiegelHeightBound
