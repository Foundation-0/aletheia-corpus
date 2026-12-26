/- Reading edition
Transports frame sheets along vertical and horizontal segments inside a punctured disk
around an isolated critical point to show that sheets in the same local monodromy cycle
lie in one connected component.
-/

import P.GeometricBounds.F.FrameSheetAndMonodromyDeformation

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2.RootMonodromy.WordMonodromy

open FrameMonodromyDeformation

variable {k d : ℕ}

private theorem perm_apply_inv_self {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x := by simp

private theorem continuous_complex_mk_left (τ : ℝ) : Continuous fun y : ℝ => (⟨y, τ⟩ : ℂ) := by
  have : (fun y : ℝ => (⟨y, τ⟩ : ℂ)) = fun y : ℝ => ((y : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp
  rw [this]
  exact Complex.continuous_ofReal.add continuous_const

private theorem continuous_complex_mk_right (y : ℝ) : Continuous fun τ : ℝ => (⟨y, τ⟩ : ℂ) := by
  have : (fun τ : ℝ => (⟨y, τ⟩ : ℂ)) = fun τ : ℝ => ((y : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I := by
    funext τ; apply Complex.ext <;> simp
  rw [this]
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private theorem complex_mk_mem_ball_of_coord_bounds {β : ℂ} {r ε s y τ : ℝ} (hr : 0 ≤ r) (hSqSum3 : ε ^ 2 + s ^ 2 < r ^ 2)
    (hy : |y - β.re| ≤ ε) (hτ : |τ - β.im| ≤ s) : (⟨y, τ⟩ : ℂ) ∈ ball β r := by
  apply mem_ball_of_re_im_sq_lt hr
  have h1 : (y - β.re) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h2 : (τ - β.im) ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
  show (y - β.re) ^ 2 + (τ - β.im) ^ 2 < r ^ 2
  linarith

private theorem exists_im_margin_in_ball {β : ℂ} {r x t : ℝ} (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) :
    ∃ s, |t - β.im| < s ∧ (x - β.re) ^ 2 + s ^ 2 < r ^ 2 := by
  have h : (x - β.re) ^ 2 + (t - β.im) ^ 2 < r ^ 2 := re_im_sq_lt_of_mem_ball hT
  have h' : |t - β.im| < √(r ^ 2 - (x - β.re) ^ 2) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; linarith
  obtain ⟨s, hs1, hsLt⟩ := exists_between h'
  refine ⟨s, hs1, ?_⟩
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hs1.le
  have := (Real.lt_sqrt hs0).mp hsLt
  linarith

private theorem rel_of_sameCycle {α : Type*} {R : α → α → Prop} (hR : Equivalence R) (σ : Equiv.Perm α)
    (hStep17 : ∀ i, R i (σ i)) {i i' : α} (h : σ.SameCycle i i') : R i i' := by
  obtain ⟨n, rfl⟩ := h
  induction n using Int.induction_on with
  | zero => simpa using hR.refl i
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact hR.trans ih (hStep17 _)
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have := hStep17 (σ⁻¹ ((σ ^ (-(n : ℤ))) i))
    rw [perm_apply_inv_self] at this
    exact hR.trans ih (hR.symm this)

private theorem mem_curve_punctured_ball {u : WeightedPlaneAndMonicCoefficients k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → IsSeparableAt u x t)
    (hBallRect : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {T y : ℂ} (hT : T ∈ ball β r)
    (hNonzero : T ≠ β) (hy : (u.F T).IsRoot y) : (T, y) ∈ u.separableRootLocus (ball β r \ {β}) := by
  refine ⟨⟨hT, hNonzero⟩, ?_, hy⟩
  obtain ⟨hReMem2, hImMem⟩ := hBallRect T hT
  have := hreg T.re (Ioo_subset_Icc_self hReMem2) T.im (by
    by_cases hx : T.re = β.re
    · exact Or.inr ⟨Ioo_subset_Icc_self hImMem, fun hi => hNonzero (Complex.ext hx hi)⟩
    · exact Or.inl hx)
  simpa [IsSeparableAt] using this

private theorem connectedComponentIn_vertical_segment (S : Frame k d) {u : WeightedPlaneAndMonicCoefficients k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → IsSeparableAt u x t)
    (hBallRect : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {y τ₁ τ₂ : ℝ} (hy : y ≠ β.re)
    (hτ : τ₁ ≤ τ₂) (hUniformBound14 : ∀ τ ∈ Icc τ₁ τ₂, (⟨y, τ⟩ : ℂ) ∈ ball β r) (i : Fin k) :
    connectedComponentIn (u.separableRootLocus (ball β r \ {β})) (⟨y, τ₁⟩, S.Y i (u, y, τ₁)) =
      connectedComponentIn (u.separableRootLocus (ball β r \ {β})) (⟨y, τ₂⟩, S.Y i (u, y, τ₂)) := by
  have hyMem : y ∈ Icc a b := Ioo_subset_Icc_self (hBallRect _ (hUniformBound14 τ₁ ⟨le_rfl, hτ⟩)).1
  have hl : ∀ t, IsSeparableAt u y t := fun t => hreg y hyMem t (Or.inl hy)
  apply connectedComponentIn_eq
  have hP : IsPreconnected ((fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂) :=
    isPreconnected_Icc.image _ (continuous_complex_mk_right y).continuousOn
  have hc : ContinuousOn (fun T : ℂ => S.Y i (u, T.re, T.im)) ((fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂) := by
    rintro _ ⟨τ, -, rfl⟩
    exact (frame_sheet_continuousAt S u (T := ⟨y, τ⟩) hl i).continuousWithinAt
  have hm : ∀ T ∈ (fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂,
      (T, S.Y i (u, T.re, T.im)) ∈ u.separableRootLocus (ball β r \ {β}) := by
    rintro _ ⟨τ, hτ', rfl⟩
    exact mem_curve_punctured_ball hreg hBallRect (hUniformBound14 τ hτ') (fun he => hy (congrArg Complex.re he)) (is_root_frame_y_of_regular_line S u hl i)
  exact graph_mem_connectedComponentIn hP hc hm ⟨τ₁, ⟨le_rfl, hτ⟩, rfl⟩ ⟨τ₂, ⟨hτ, le_rfl⟩, rfl⟩

private theorem connectedComponentIn_horizontal_seg (S : Frame k d) {u : WeightedPlaneAndMonicCoefficients k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → IsSeparableAt u x t)
    (hBallRect : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x₁ x₂ τ : ℝ} (hadm : IsSeparableRectangle u x₁ x₂ τ)
    (hτ : τ ≠ β.im) (hUniformBound14 : ∀ y ∈ Icc x₁ x₂, (⟨y, τ⟩ : ℂ) ∈ ball β r) (i : Fin k) :
    connectedComponentIn (u.separableRootLocus (ball β r \ {β})) (⟨x₁, τ⟩, S.Y i (u, x₁, τ)) =
      connectedComponentIn (u.separableRootLocus (ball β r \ {β})) (⟨x₂, τ⟩, S.Y (S.M u x₁ x₂ τ i) (u, x₂, τ)) := by
  obtain ⟨η, hη, hEtaProp, h₁, h₂⟩ := S.cross u x₁ x₂ τ i hadm
  apply connectedComponentIn_eq
  have hP : IsPreconnected ((fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂) :=
    isPreconnected_Icc.image _ (continuous_complex_mk_left τ).continuousOn
  have hc : ContinuousOn (fun T : ℂ => η T.re) ((fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂) :=
    hη.comp Complex.continuous_re.continuousOn (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  have hm : ∀ T ∈ (fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂,
      (T, η T.re) ∈ u.separableRootLocus (ball β r \ {β}) := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_curve_punctured_ball hreg hBallRect (hUniformBound14 y hy) (fun he => hτ (congrArg Complex.im he)) (hEtaProp y hy)
  have key : ((⟨x₂, τ⟩ : ℂ), η x₂) ∈ connectedComponentIn (u.separableRootLocus (ball β r \ {β})) (⟨x₁, τ⟩, η x₁) :=
    graph_mem_connectedComponentIn hP hc hm ⟨x₁, ⟨le_rfl, hadm.1⟩, rfl⟩ ⟨x₂, ⟨hadm.1, le_rfl⟩, rfl⟩
  rw [h₁, h₂] at key
  exact key

theorem mem_connectedComponentIn_left_cycle (hC : FrameMonodromyProps) (S : Frame k d)
    (u : WeightedPlaneAndMonicCoefficients k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (hReMem2 : β.re ∈ Ioo a b)
    (hImMem : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → IsSeparableAt u x t)
    (hBallRect : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x t : ℝ} (hx : x < β.re)
    (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) {j j' : Fin k}
    (hj : ((S.M u a b h)⁻¹ * S.M u a b h').SameCycle j j') :
    (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.separableRootLocus (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t)) := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hT)).le
  obtain ⟨s, hsAbs, hSqSum3⟩ := exists_im_margin_in_ball hT
  have hs : 0 < s := (abs_nonneg _).trans_lt hsAbs
  have ht := abs_lt.mp hsAbs
  set x₂ := 2 * β.re - x with hx₂
  have hmem : ∀ y ∈ Icc x x₂, ∀ τ ∈ Icc (β.im - s) (β.im + s), (⟨y, τ⟩ : ℂ) ∈ ball β r :=
    fun y hy τ hτ => complex_mk_mem_ball_of_coord_bounds (ε := β.re - x) (s := s) hr (by nlinarith)
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hb1 := hBallRect _ (hmem x ⟨le_rfl, by linarith⟩ (β.im - s) ⟨le_rfl, by linarith⟩)
  have hb2 := hBallRect _ (hmem x₂ ⟨by linarith, le_rfl⟩ (β.im + s) ⟨by linarith, le_rfl⟩)
  obtain ⟨hadm₁, hM₁⟩ := monodromy_eq_lower_of_lt_im hC S u hk hReMem2 hImMem hreg (x₁ := x) (x₂ := x₂) (t := β.im - s)
    hb1.1.1.le hx (by linarith) hb2.1.2.le hb1.2.1.le (by linarith)
  obtain ⟨hadm₂, hM₂⟩ := monodromy_eq_upper_of_gt_im hC S u hk hReMem2 hImMem hreg (x₁ := x) (x₂ := x₂) (t := β.im + s)
    hb1.1.1.le hx (by linarith) hb2.1.2.le (by linarith) hb2.2.2.le
  have hNonzero5 : x ≠ β.re := hx.ne
  have hx2Ne : x₂ ≠ β.re := by linarith
  have step : ∀ i, connectedComponentIn (u.separableRootLocus (ball β r \ {β})) (⟨x, t⟩, S.Y i (u, x, t)) =
      connectedComponentIn (u.separableRootLocus (ball β r \ {β}))
        (⟨x, t⟩, S.Y (((S.M u a b h')⁻¹ * S.M u a b h) i) (u, x, t)) := by
    intro i
    have e1 := connectedComponentIn_vertical_segment S hreg hBallRect hNonzero5 (τ₁ := β.im - s) (τ₂ := t) (by linarith)
      (fun τ hτ => hmem x ⟨le_rfl, by linarith⟩ τ ⟨hτ.1, by linarith [hτ.2]⟩) i
    have e2 := connectedComponentIn_horizontal_seg S hreg hBallRect hadm₁ (by linarith)
      (fun y hy => hmem y hy _ ⟨le_rfl, by linarith⟩) i
    rw [hM₁] at e2
    have hVerticalFull := connectedComponentIn_vertical_segment S hreg hBallRect hx2Ne (τ₁ := β.im - s) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x₂ ⟨by linarith, le_rfl⟩ τ hτ) (S.M u a b h i)
    have hHorizontal := connectedComponentIn_horizontal_seg S hreg hBallRect hadm₂ (by linarith)
      (fun y hy => hmem y hy _ ⟨by linarith, le_rfl⟩) ((S.M u a b h')⁻¹ (S.M u a b h i))
    rw [hM₂, perm_apply_inv_self] at hHorizontal
    have hVertical3 := connectedComponentIn_vertical_segment S hreg hBallRect hNonzero5 (τ₁ := t) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x ⟨le_rfl, by linarith⟩ τ ⟨by linarith [hτ.1], hτ.2⟩)
      ((S.M u a b h')⁻¹ (S.M u a b h i))
    rw [← e1, e2, hVerticalFull, ← hHorizontal, ← hVertical3]
    rfl
  have hj' : ((S.M u a b h')⁻¹ * S.M u a b h).SameCycle j j' := by
    rw [← Equiv.Perm.sameCycle_inv, mul_inv_rev, inv_inv]; exact hj
  have hR := rel_of_sameCycle (R := fun i i' => connectedComponentIn (u.separableRootLocus (ball β r \ {β}))
      (⟨x, t⟩, S.Y i (u, x, t)) = connectedComponentIn (u.separableRootLocus (ball β r \ {β})) (⟨x, t⟩, S.Y i' (u, x, t)))
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ _ step hj'
  have hl : ∀ τ, IsSeparableAt u x τ := fun τ => hreg x (Ioo_subset_Icc_self hb1.1) τ (Or.inl hNonzero5)
  rw [hR]
  exact mem_connectedComponentIn (mem_curve_punctured_ball hreg hBallRect hT (fun he => hNonzero5 (congrArg Complex.re he))
    (is_root_frame_y_of_regular_line S u hl j'))

theorem mem_connectedComponentIn_right_cycle (hC : FrameMonodromyProps) (S : Frame k d)
    (u : WeightedPlaneAndMonicCoefficients k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (hReMem2 : β.re ∈ Ioo a b)
    (hImMem : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → IsSeparableAt u x t)
    (hBallRect : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x t : ℝ} (hx : β.re < x)
    (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) {j j' : Fin k}
    (hj : (S.M u a b h' * (S.M u a b h)⁻¹).SameCycle j j') :
    (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.separableRootLocus (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t)) := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hT)).le
  obtain ⟨s, hsAbs, hSqSum3⟩ := exists_im_margin_in_ball hT
  have hs : 0 < s := (abs_nonneg _).trans_lt hsAbs
  have ht := abs_lt.mp hsAbs
  set x₁ := 2 * β.re - x with hx₁
  have hmem : ∀ y ∈ Icc x₁ x, ∀ τ ∈ Icc (β.im - s) (β.im + s), (⟨y, τ⟩ : ℂ) ∈ ball β r :=
    fun y hy τ hτ => complex_mk_mem_ball_of_coord_bounds (ε := x - β.re) (s := s) hr (by nlinarith)
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hb1 := hBallRect _ (hmem x₁ ⟨le_rfl, by linarith⟩ (β.im - s) ⟨le_rfl, by linarith⟩)
  have hb2 := hBallRect _ (hmem x ⟨by linarith, le_rfl⟩ (β.im + s) ⟨by linarith, le_rfl⟩)
  obtain ⟨hadm₁, hM₁⟩ := monodromy_eq_lower_of_lt_im hC S u hk hReMem2 hImMem hreg (x₁ := x₁) (x₂ := x) (t := β.im - s)
    hb1.1.1.le (by linarith) hx hb2.1.2.le hb1.2.1.le (by linarith)
  obtain ⟨hadm₂, hM₂⟩ := monodromy_eq_upper_of_gt_im hC S u hk hReMem2 hImMem hreg (x₁ := x₁) (x₂ := x) (t := β.im + s)
    hb1.1.1.le (by linarith) hx hb2.1.2.le (by linarith) hb2.2.2.le
  have hNonzero5 : x ≠ β.re := hx.ne'
  have hxLeftNe : x₁ ≠ β.re := by linarith
  have step : ∀ i, connectedComponentIn (u.separableRootLocus (ball β r \ {β})) (⟨x, t⟩, S.Y i (u, x, t)) =
      connectedComponentIn (u.separableRootLocus (ball β r \ {β}))
        (⟨x, t⟩, S.Y ((S.M u a b h' * (S.M u a b h)⁻¹) i) (u, x, t)) := by
    intro i
    have e1 := connectedComponentIn_vertical_segment S hreg hBallRect hNonzero5 (τ₁ := β.im - s) (τ₂ := t) (by linarith)
      (fun τ hτ => hmem x ⟨by linarith, le_rfl⟩ τ ⟨hτ.1, by linarith [hτ.2]⟩) i
    have e2 := connectedComponentIn_horizontal_seg S hreg hBallRect hadm₁ (by linarith)
      (fun y hy => hmem y hy _ ⟨le_rfl, by linarith⟩) ((S.M u a b h)⁻¹ i)
    rw [hM₁, perm_apply_inv_self] at e2
    have hVerticalFull := connectedComponentIn_vertical_segment S hreg hBallRect hxLeftNe (τ₁ := β.im - s) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x₁ ⟨le_rfl, by linarith⟩ τ hτ) ((S.M u a b h)⁻¹ i)
    have hHorizontal := connectedComponentIn_horizontal_seg S hreg hBallRect hadm₂ (by linarith)
      (fun y hy => hmem y hy _ ⟨by linarith, le_rfl⟩) ((S.M u a b h)⁻¹ i)
    rw [hM₂] at hHorizontal
    have hVertical3 := connectedComponentIn_vertical_segment S hreg hBallRect hNonzero5 (τ₁ := t) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x ⟨by linarith, le_rfl⟩ τ ⟨by linarith [hτ.1], hτ.2⟩)
      (S.M u a b h' ((S.M u a b h)⁻¹ i))
    rw [← e1, ← e2, hVerticalFull, hHorizontal, ← hVertical3]
    rfl
  have hR := rel_of_sameCycle (R := fun i i' => connectedComponentIn (u.separableRootLocus (ball β r \ {β}))
      (⟨x, t⟩, S.Y i (u, x, t)) = connectedComponentIn (u.separableRootLocus (ball β r \ {β})) (⟨x, t⟩, S.Y i' (u, x, t)))
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ _ step hj
  have hl : ∀ τ, IsSeparableAt u x τ := fun τ => hreg x (Ioo_subset_Icc_self hb2.1) τ (Or.inl hNonzero5)
  rw [hR]
  exact mem_connectedComponentIn (mem_curve_punctured_ball hreg hBallRect hT (fun he => hNonzero5 (congrArg Complex.re he))
    (is_root_frame_y_of_regular_line S u hl j'))

end ArithmeticCore.MilnorWood2.RootMonodromy.WordMonodromy
