import Mathlib
import ZilberPink.Modular.ModularTorusCounting.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusCount.DescUses

noncomputable section

open Filter Topology ZilberPinkModular.F ZilberPinkModular.MixedModularTorusCount

theorem im_sum_rat' {ι : Type} [Fintype ι] (q : ι → ℚ) (w : ι → ℂ) :
    (∑ j, ((q j : ℚ) : ℂ) * w j).im = ∑ j, ((q j : ℚ) : ℝ) * (w j).im := by
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_im]

theorem log_sq_le_four_div_sq_mul_rpow {t η : ℝ} (ht : 1 ≤ t) (hη : 0 < η) : Real.log t ^ 2 ≤ 4 / η ^ 2 * t ^ η := by
  have ht0 : 0 ≤ t := by linarith
  have h0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 := Real.log_le_rpow_div ht0 (half_pos hη)
  calc Real.log t ^ 2 ≤ (t ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 / η ^ 2 * (t ^ (η / 2)) ^ 2 := by field_simp; ring
    _ = 4 / η ^ 2 * t ^ η := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]
        congr 1
        push_cast
        ring

theorem eval_bind₁'' {σ τ : Type} (a : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (φ : MvPolynomial σ ℂ) :
    MvPolynomial.eval a (MvPolynomial.bind₁ f φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (f i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

theorem totalDegree_bind₁_le' {σ τ : Type} (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (φ : MvPolynomial σ ℂ) :
    (MvPolynomial.bind₁ f φ).totalDegree ≤ φ.totalDegree := by
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hd)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  calc d i * (f i).totalDegree ≤ d i * 1 := Nat.mul_le_mul_left _ (hf i)
    _ = d i := mul_one _

theorem vars_aff_le' {E : Type} [DecidableEq E] (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).vars ⊆ {e} := by
  intro v hv
  have h1 := MvPolynomial.vars_mul _ _ hv
  rw [Finset.mem_union, MvPolynomial.vars_C] at h1
  rcases h1 with h1 | h1
  · have h2 := MvPolynomial.vars_sub_subset _ h1
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h2
    exact h2
  · simp at h1

theorem deg_aff_le' {E : Type} (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])

theorem analyticAt_linearMap_comp_curve {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Φ : E →ₗ[ℂ] F) {u : ℂ → E} {w : ℂ} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => Φ (u s)) w := by
  have h := (LinearMap.toContinuousLinearMap Φ).analyticAt (u w)
  have h2 := h.comp hu
  simpa [Function.comp_def] using h2

theorem analyticAt_fst_coord_comp_curve {Nt ℓ : ℕ} (j : Fin Nt) {u : ℂ → X Nt ℓ} {w : ℂ} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => (u s).1 j) w := by
  have := analyticAt_linearMap_comp_curve ((LinearMap.proj j).comp (LinearMap.fst ℂ (Fin Nt → ℂ) (Fin ℓ → ℂ))) hu
  simpa using this

section frame

variable {M : Model} {T : ℕ → ℝ} {S : Seq M.K 0} {g : Chc M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {Fr : Frm M}

theorem mem_frame_pull_iff {S' : Seq Fr.Nt Fr.ℓ} {m : ℕ} {x : X M.K 0} :
    x ∈ Fr.pull S S' m ↔ x ∈ S m ∧ Fr.emb m x ∈ S' m := by
  unfold Frm.pull
  exact Finset.mem_filter

theorem mem_frame_image_iff {m : ℕ} {y : X Fr.Nt Fr.ℓ} : y ∈ Fr.ModelFrameCoordinatePoints S m ↔ ∃ x ∈ S m, Fr.emb m x = y := by
  unfold Frm.ModelFrameCoordinatePoints
  exact Finset.mem_image

theorem card_frame_image_eq (hF : Fr.Spec T S g Λ Pm) (m : ℕ) : (Fr.ModelFrameCoordinatePoints S m).card = (S m).card := by
  classical
  unfold Frm.ModelFrameCoordinatePoints
  convert Finset.card_image_of_injOn (hF.inj m)

theorem card_le_card_frame_pull {S' : Seq Fr.Nt Fr.ℓ} (hS' : IsSubsequenceOfSets S' (Fr.ModelFrameCoordinatePoints S)) (m : ℕ) :
    (S' m).card ≤ (Fr.pull S S' m).card := by
  classical
  calc (S' m).card ≤ ((Fr.pull S S' m).image (Fr.emb m)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_frame_image_iff.mp (hS' m hy)
        exact Finset.mem_image_of_mem _ (mem_frame_pull_iff.mpr ⟨hx, hy⟩)
    _ ≤ _ := Finset.card_image_le

theorem cZ_eq_add_mul_emb_fst (hF : Fr.Spec T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (e : M.ι) :
    cZ (g m x) e = (Fr.g0 m e : ℂ) + ((T m : ℝ) : ℂ) * (Fr.emb m x).1 (Fr.eg e) := by
  rw [← hF.g_at m x hx]
  exact hF.g_aff m _ e

theorem emb_snd_eq_sum_mul (hF : Fr.Spec T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (i : Fin Fr.ℓ) :
    (Fr.emb m x).2 i = ∑ j, ((Fr.Mp i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.E_eq m (Fr.emb m x), hF.z_at m x hx]

theorem mem_loc_iff_abs_sum_im_sub_le {n : ℕ} {T : ℕ → ℝ} {S : Seq n 0} {μ : Fin n → ℚ} :
    μ ∈ ZilberPinkModular.GL.Loc T S ↔ ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in Hy, ∃ c : ℝ, ∀ x ∈ S m,
      |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η := Iff.rfl

end frame

theorem G3p_holds : ZilberPinkModular.MixedModularTorusCount.G3p := by
  intro M T S g Λ Pm Fr hT hF
  refine ⟨fun hB => ?_, fun k J0e => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (mem_frame_pull_iff.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [card_frame_image_eq hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_frame_image_iff.mp hy
    intro i
    refine ⟨g m x (J0e i) - Fr.g0 m (J0e i), ?_⟩
    have h1 := cZ_eq_add_mul_emb_fst hF hx (J0e i)
    have h2 : cZ (g m x) (J0e i) = ((g m x (J0e i) : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast card_le_card_frame_pull hS' m

theorem G3w_holds : ZilberPinkModular.MixedModularTorusCount.G3w := by
  intro M T S g Λ Pm Fr hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • Fr.Mp i, hF.Mp_indep κ hκ, ?_⟩
  rw [mem_loc_iff_abs_sum_im_sub_le]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, hxS'⟩ := mem_frame_pull_iff.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (Fr.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • Fr.Mp i) j : ℚ) : ℂ) * x.1 j := by
    simp only [emb_snd_eq_sum_mul hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ hxS'
  rw [e1, im_sum_rat'] at h3
  exact h3.trans (log_sq_le_four_div_sq_mul_rpow (hT.2 m) hη)

theorem L3u_holds : ZilberPinkModular.MixedModularTorusCount.L3u := by
  intro M T S g Λ Pm Fr hT hF hl1 hl S' hS' hclust
  set i0 : Fin Fr.ℓ := ⟨0, hl⟩ with hi0
  have hne : (Pi.single i0 (1 : ℚ) : Fin Fr.ℓ → ℚ) ≠ 0 := fun h => by
    simpa using congrFun h i0
  have hs : (∑ i, (Pi.single i0 (1 : ℚ) : Fin Fr.ℓ → ℚ) i • Fr.Mp i) = Fr.Mp i0 := by
    simp [Pi.single_apply]
  have hv := hF.Mp_indep _ hne
  rw [hs] at hv
  refine ⟨Fr.Mp i0, hv, ?_⟩
  obtain ⟨C0, hC0⟩ := hF.h_bound hl1
  rw [mem_loc_iff_abs_sum_im_sub_le]
  intro η hη
  refine ⟨2, ?_⟩
  filter_upwards [hC0, hF.h_const, hclust C0] with m hb hc hcl
  obtain ⟨t0, ht0⟩ := hcl
  rcases (S' m).eq_empty_or_nonempty with he | ⟨x0', hx0'⟩
  · refine ⟨0, fun x hx => ?_⟩
    simp [mem_frame_pull_iff, he] at hx
  refine ⟨(x0'.2 i0).im, fun x hx => ?_⟩
  obtain ⟨hxS, hy⟩ := mem_frame_pull_iff.mp hx
  have e0 : ∑ j, ((Fr.Mp i0 j : ℚ) : ℝ) * (x.1 j).im = ((Fr.emb m x).2 i0).im := by
    rw [emb_snd_eq_sum_mul hF hxS, im_sum_rat']
  rw [e0]
  have hh : Fr.h m (Fr.emb m x) = Fr.h m x0' := hc _ (hS' m hy) _ (hS' m hx0')
  have hb' := hb (Fr.emb m x) x0'
  rw [hh, sub_self, norm_zero, add_zero] at hb'
  have ht1 := ht0 _ hy
  have ht2 := ht0 _ hx0'
  have hT1 : 1 ≤ T m := hT.2 m
  have hParameterPos : 0 < T m := by linarith
  have hd : ‖(Fr.emb m x).1 - x0'.1‖ ≤ 2 * T m ^ (-C0) := by
    calc ‖(Fr.emb m x).1 - x0'.1‖ = ‖((Fr.emb m x).1 - t0) - (x0'.1 - t0)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖(Fr.emb m x).1 - t0‖ + ‖x0'.1 - t0‖ := norm_sub_le _ _
      _ ≤ 2 * T m ^ (-C0) := by linarith
  have hprod : T m ^ C0 * (2 * T m ^ (-C0)) = 2 := by
    rw [mul_left_comm, ← Real.rpow_add hParameterPos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hE : ‖(Fr.emb m x).2 - x0'.2‖ ≤ 2 :=
    hb'.trans ((mul_le_mul_of_nonneg_left hd (Real.rpow_pos_of_pos hParameterPos C0).le).trans hprod.le)
  have hi : |((Fr.emb m x).2 i0).im - (x0'.2 i0).im| ≤ 2 := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm ((Fr.emb m x).2 - x0'.2) i0).trans hE)
  have h1 := Real.one_le_rpow hT1 hη.le
  linarith

theorem L2u_holds : ZilberPinkModular.MixedModularTorusCount.L2u := by
  intro M T S g Λ Pm Fr hT hF k J0e hJ S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, hG0, hGd, hGz⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial M.ι ℂ := fun i =>
    (MvPolynomial.X (J0e i) - MvPolynomial.C ((Fr.g0 m (J0e i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : M.ι → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (J0e i) - ((Fr.g0 m (J0e i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
    intro a i
    simp only [σ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hcan : ∀ (u y : ℂ), (u + ((T m : ℝ) : ℂ) * y - u) * ((T m : ℝ) : ℂ)⁻¹ = y := by
    intro u y
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ hTm, one_mul]
  refine ⟨MvPolynomial.bind₁ σ G, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hG0
    apply MvPolynomial.funext
    intro b
    have h1 := congrArg (MvPolynomial.eval (Function.extend J0e
      (fun i => ((Fr.g0 m (J0e i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [eval_bind₁'', map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, hJ.extend_apply, hcan]
  · intro v hv
    have h1 := MvPolynomial.vars_bind₁ σ G hv
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := vars_aff_le' (J0e i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (totalDegree_bind₁_le' σ (fun i => deg_aff_le' _ _ _) G).trans hGd
  · intro x hx
    obtain ⟨hxS, hxS'⟩ := mem_frame_pull_iff.mp hx
    rw [eval_bind₁'', ← hGz _ hxS']
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, cZ_eq_add_mul_emb_fst hF hxS, hcan]

theorem G4_holds : ZilberPinkModular.MixedModularTorusCount.G4 := by
  intro M T S g Λ Pm Fr hF
  obtain ⟨C, hz⟩ := hF.zeta_aff
  filter_upwards [hF.encode, hz] with m henc hzm
  obtain ⟨ζ0, Lz, hζ, -⟩ := hzm
  intro x hx y hy hy0 hev hnc hH
  have hx' : Fr.emb m x ∈ Fr.ModelFrameCoordinatePoints S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (Fr.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  refine ⟨fun s => Fr.gOf m (y s), fun s => Fr.zeta m (y s), ?_, ?_, ?_, hnc, ?_, hH⟩
  · refine AnalyticAt.pi fun e => ?_
    have e1 : (fun s => Fr.gOf m (y s) e) = fun s =>
        (Fr.g0 m e : ℂ) + ((T m : ℝ) : ℂ) * (y s).1 (Fr.eg e) :=
      funext fun s => hF.g_aff m _ e
    rw [e1]
    exact analyticAt_const.add (analyticAt_const.mul (analyticAt_fst_coord_comp_curve _ hy))
  · have e1 : (fun s => Fr.zeta m (y s)) = fun s => ζ0 + Lz (y s) :=
      funext fun s => hζ (y s)
    rw [e1]
    exact analyticAt_const.add (analyticAt_linearMap_comp_curve Lz hy)
  · show Fr.zeta m (y 0) = x.1
    rw [hy0, hF.z_at m x hx]
  · filter_upwards [ht.eventually (henc _ hx'), hev] with s h1 h2
    exact h1 h2.1 h2.2

end

end ZilberPinkModular.MixedModularTorusCount.DescUses
