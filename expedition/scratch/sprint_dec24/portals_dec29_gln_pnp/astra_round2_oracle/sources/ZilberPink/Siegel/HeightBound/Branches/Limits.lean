import ZilberPink.Siegel.HeightBound.Branches.Basic
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.R
open Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym upperTriangleCoords HS Tot Fib IsCov UpperHalfPlaneSet₃ actF actV SiegelComplexStructureOfCoords)
open SiegelZilberPink.ScaleAuxiliaryFunction (IC AZ IntegralClosureRat K0 val intPolyEval Model HasPolyHouseBound PS)
variable {g M m n : ℕ}

theorem rec_of (l2 : L2) (ml : ThetaNullSizeBound) {𝒯 : Finset (Finset (LevelCharacteristic g M))} (lv : Lvl g M 𝒯) {T : Finset (LevelCharacteristic g M)} (hT : T ∈ 𝒯)
    (hc : T.card = 4 ^ g) {c₀ : LevelCharacteristic g M} {β : ℂ → SymmetricCoordinateSpace g} {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ᶠ t : ℝ in atTop, sym (β (t * I)) ∈ siegel g ∧ thetaNull₂ M (sym (β (t * I))) c₀ ≠ 0 ∧
      (∀ c, ‖ratio M c₀ (sym (β (t * I))) c‖ ≤ B) ∧ ∃ x : ℂ, ‖x‖ ≤ B ∧ x * ∏ c ∈ T, ratio M c₀ (sym (β (t * I))) c = 1) :
    Rec β := by
  obtain ⟨c, C, -, H⟩ := ml g M 𝒯 lv
  have hp : 1 ≤ B ^ 4 ^ g * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hB
  refine ⟨C * (1 + Real.log (B ^ 4 ^ g * B)), (h.mono fun t ⟨h1, h2, h3, x, h4, h5⟩ => ?_).frequently⟩
  obtain ⟨γ, -, -, e⟩ := H _ h1 T hT _ (Real.log_nonneg hp) (by
    generalize sym (β (t * I)) = τ at *
    have a1 : ‖thetaNull₂ M τ‖ ≤ B * ‖thetaNull₂ M τ c₀‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => by
      have := h3 c
      rwa [ratio, norm_div, div_le_iff₀ (norm_pos_iff.2 h2)] at this
    have a2 : ‖thetaNull₂ M τ c₀‖ ^ 4 ^ g ≤ B * ‖chi M T τ‖ := by
      simp only [ratio, Finset.prod_div_distrib, Finset.prod_const, hc] at h5
      rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ h2)] at h5
      rw [← norm_pow, ← h5, norm_mul]; exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_mul_le_iff₀ (by positivity), mul_assoc]
    refine (pow_le_pow_left₀ (norm_nonneg _) a1 _).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left a2 (by positivity))
  refine ⟨γ, fun i j => ?_⟩
  rw [SiegelComplexStructureOfCoords, actV, sym_coord_of_isSymm (ThetaGaloisAction.complexStructure_act_int l2 γ h1).1.1]; exact e i j
theorem lim_ratio (tha : ThetaRationalCharAnalytic) {𝒯 : Finset (Finset (LevelCharacteristic g M))} {c' : ℝ} (Bs : Base g M c' 𝒯) {c₀ : LevelCharacteristic g M}
    {β : ℂ → SymmetricCoordinateSpace g} {b : SymmetricCoordinateSpace g} (hb : Lim β b) {x : ℝ → LevelCharacteristic g M → ℂ} {a : LevelCharacteristic g M → ℂ}
    (hx : ∀ c, Tendsto (fun t => x t c) atTop (𝓝 (a c)))
    (h : ∀ᶠ t : ℝ in atTop, thetaNull₂ M (sym (β (t * I))) c₀ ≠ 0 ∧ ∀ c, x t c = ratio M c₀ (sym (β (t * I))) c) :
    thetaNull₂ M (sym b) c₀ ≠ 0 ∧ ∀ c, thetaNull₂ M (sym b) c = thetaNull₂ M (sym b) c₀ * a c := by
  have h1 : ∀ c, thetaNull₂ M (sym b) c = thetaNull₂ M (sym b) c₀ * a c := fun c =>
    tendsto_nhds_unique_of_eventuallyEq (th_lim tha hb _) ((th_lim tha hb _).mul (hx c)) (h.mono fun t ht => by
      change thetaNull₂ M _ c = thetaNull₂ M _ c₀ * x t c
      rw [ht.2, ratio, mul_div_cancel₀ _ ht.1])
  refine ⟨fun h0 => ?_, h1⟩
  obtain ⟨T, hT, e⟩ := Bs.chi _ hb.1
  obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [Bs.card T hT]; positivity)
  exact Finset.prod_ne_zero_iff.1 e i hi (by rw [h1, h0, zero_mul])
theorem sep_one (l2 : L2) {𝒯 : Finset (Finset (LevelCharacteristic g M))} {c' : ℝ} (Bs : Base g M c' 𝒯) {τ τ' : Pt g}
    (h : τ ∈ siegel g) (h' : τ' ∈ siegel g) (e : Par (thetaNull₂ M τ) (thetaNull₂ M τ')) :
    ∃ κ ∈ stab g M, Cong (2 * M) κ.1 1 ∧ τ' = act κ.1 τ := by
  obtain ⟨γ, hγ, e⟩ := Bs.sep _ h _ h' e
  rcases Bs.cong γ hγ with c | c
  · exact ⟨γ, hγ, c, e⟩
  let ε : Sp g := ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩
  have q : toQ ε.1 = -1 := by ext i j; simp [ε, toQ, one_apply]
  have a : ∀ x, rationalSiegelAction (toQ ε.1) x = x := fun x => by rw [q]; exact ((l2 g).2.2.1 x).2
  refine ⟨γ * ε, mul_mem hγ (Subgroup.subset_closure fun x _ => ⟨1, one_ne_zero, by rw [(l2 g).1, a, one_smul]⟩),
    ThetaGaloisAction.cg_iff.2 ?_, ?_⟩
  · rw [Submonoid.coe_mul, map_mul, ThetaGaloisAction.cg_iff.1 c, ← map_mul]; simp [ε]
  · rw [e, (l2 g).1, (l2 g).1, Submonoid.coe_mul, ThetaGaloisAction.toQ_mul,
      (((l2 g).2.2.2 _ ((l2 g).2.1 ε).1).2 τ h).2.2 _ ((l2 g).2.1 γ).1, a]

theorem lim (l2 : L2) (H : SiegelNullsSystem) (tha : ThetaRationalCharAnalytic) (ml : ThetaNullSizeBound) (pu : PeriodicAlgebraicAsymptotic) (br : BranchCoordinates) : LimitsAtCusp := by
  intro g M m n lv L _ _ _ I c₀ t τ τ' S X Z T ξ ev N Y J 𝒮 Γ ρ r y k β per R D C P i ⟨s, hs, hz⟩
  have hξ : ∀ i, ξ i ∈ IntegralClosureRat T := fun i => mem_ratIntegralClosure_of_natCast_mul_mem D.mod.pos (D.mod.hs i).1
  choose a ha using fun j => exists_tendsto_of_integralOnRay pu ((br g M m n lv L I c₀ T ξ Y J 𝒮 Γ ρ r y _ D.mod.basis hξ C (P.br i)).1 j)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (tendsto_zero_of_asymptoticExpAtImInfty_pos hz hs)
  have pt : ∀ᶠ x : ℝ in atTop, IsThetaPointOfPair I c₀ (t1 (β i (x * Complex.I))) (t2 (β i (x * Complex.I))) (β i (x * Complex.I)).2 ∧
      IsOfThetaNullType I X (β i (x * Complex.I)).2 t := (axis.eventually ev_Hc).mono fun x hx => by
    obtain ⟨a1, φ, -, a2⟩ := C.pts _ ((P.br i).2 _ hx)
    exact ⟨a1, (funext a2 : (β i (x * Complex.I)).2 = _) ▸ is_val φ hξ D.ty⟩
  obtain ⟨h16, ⟨𝒯, lvl, hq⟩, -⟩ := lv
  have ⟨hM, h4, _, c', _, _, _, _, _, _, Bs⟩ := lvl
  have r1 : ∀ b, Lim (fun u => prV false (β i u).1) b → _ := fun b hb =>
    lim_ratio tha Bs hb (fun c => ha (I.u c)) (pt.mono fun x hx => ⟨hx.1.2.2.1, fun c => (hx.1.2.2.2.2.2 c).1⟩)
  rcases t with ⟨T₀, c₁⟩ | ⟨Z₀, o, c₁⟩
  · refine ⟨fun _ => ?_, by simp⟩
    have bd : ∀ᶠ x : ℝ in atTop, ∀ j, ‖(β i (x * Complex.I)).2 j‖ ≤ ‖a‖ + 1 :=
      (((tendsto_pi_nhds.2 ha).norm).eventually_le_const (lt_add_one ‖a‖)).mono fun x hx j =>
        (norm_le_pi_norm _ j).trans hx
    have hB : 1 ≤ ‖a‖ + 1 := le_add_of_nonneg_left (norm_nonneg _)
    obtain ⟨b, hb⟩ := P.lim i false (P.esc i false (rec_of l2 ml lvl ((hq _).2 D.ty.1) D.ty.1.1 hB
      ((pt.and bd).mono fun x ⟨⟨⟨p1, _, p2, _, _, p3⟩, q⟩, w⟩ => ⟨p1, p2, fun c => (p3 c).1 ▸ w _, _, w _,
        (congrArg _ (Finset.prod_congr rfl fun c _ => (p3 c).1.symm)).trans q.2.1⟩)))
    obtain ⟨b', hb'⟩ := P.lim i true (P.esc i true (rec_of l2 ml lvl ((hq _).2 D.ty.1) D.ty.1.1 hB
      ((pt.and bd).mono fun x ⟨⟨⟨_, p1, _, p2, _, p3⟩, q⟩, w⟩ => ⟨p1, p2, fun c => (p3 c).2 ▸ w _, _, w _,
        (congrArg _ (Finset.prod_congr rfl fun c _ => (p3 c).2.symm)).trans q.2.2.1⟩)))
    obtain ⟨e1, e2⟩ := r1 b hb
    obtain ⟨f1, f2⟩ := lim_ratio tha Bs hb' (fun c => ha (I.u' c))
      (pt.mono fun x hx => ⟨hx.1.2.2.2.1, fun c => (hx.1.2.2.2.2.2 c).2⟩)
    have e3 : ∀ c, a (I.u c) = a (I.u' c) := fun c => by
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).sub (ha (I.u' c))) ((ha I.z).mul (ha (I.ρ c)))
        (pt.mono fun x hx => hx.2.2.2.2.2 c)
      rwa [z0, zero_mul, sub_eq_zero] at this
    obtain ⟨κ, k1, k2, k3⟩ := sep_one l2 Bs hb.1 hb'.1 ⟨_, div_ne_zero f1 e1, funext fun c => by
      rw [Pi.smul_apply, smul_eq_mul, e2 c, f2 c, e3, ← mul_assoc, div_mul_cancel₀ _ e1]⟩
    refine ⟨κ, k1, ThetaGaloisAction.MatrixCongruentMod.of_dvd k2 (Nat.mul_dvd_mul_left 2 h16), b, e1, hb, ?_⟩
    rwa [actV, ← k3, coord_sym]
  · refine ⟨by simp, fun _ h1 => ?_⟩
    obtain ⟨b, hb⟩ := P.lim i false h1
    obtain ⟨-, o1, -, -, -, -, -, -, b₀, hb₀⟩ := D.ty
    obtain ⟨S₁, nz⟩ := system_thetaNulls_and_nullNonzeroInEachClass H one_pos hb.1
    obtain ⟨w, hw⟩ := nz b₀
    obtain ⟨c, b₁, k, e, hc⟩ := exists_levelCharacteristic_add_four_smul hM h4 (b₀ + (2 * ((1 : ℕ) : ℤ)) • w)
    obtain ⟨j, hj⟩ := system_add_four_smul_eq_mul S₁ b₁ k
    have e0 : a (I.u c) = 0 := by
      by_cases hZ : c ∈ Z₀
      · exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds
          (pt.mono fun x hx => hx.2.2.2.2.2.2.1 c hZ)
      have h0 := (hb₀ c fun x => ⟨w x - 2 * k x, by
        have := congrFun e x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one] at this
        linear_combination hc x - M * this⟩).resolve_left hZ
      have := tendsto_nhds_unique_of_eventuallyEq ((ha (I.u c)).pow (o c₁)) (((ha I.z).pow (o c)).mul (ha (I.ρ c)))
        (pt.mono fun x hx => (hx.2.2.2.2.2.2.2.1 c hZ).1)
      rwa [z0, zero_pow h0.ne', zero_mul, pow_eq_zero_iff o1.ne'] at this
    rw [uC_smul_eq_thetaNull hM one_pos hc, (r1 b hb).2 c, e0, mul_zero, mul_zero, ← e] at hj
    exact hw (by simpa using hj)

end SiegelZilberPink.SiegelHeightBound.R
