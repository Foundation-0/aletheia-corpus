/- Reading edition
Identifies connected components over a small punctured disc with cycles of the permutation
comparing horizontal frame transport above and below the isolated point.
-/

import P.GeometricBounds.M.MonodromyStepInterface
import P.GeometricBounds.C.CurveRootBranchUniqueness
import P.GeometricBounds.F.FrameSheetAndMonodromyDeformation
import P.GeometricBounds.P.PuncturedDiskLocalMonodromyCycles
import P.GeometricBounds.C.ConnectedComponentsQuotientCount

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2.RootMonodromy

open FrameMonodromyDeformation CurveRootBranchUniqueness

variable {k d : ℕ}

private def HasLocalCycleLabel (S : Frame k d) (u : WeightedPlaneAndMonicCoefficients k d) (a b h h' r : ℝ) (β : ℂ) (z : ℂ × ℂ)
    (q : Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w) : Prop :=
  ∃ ε > 0, ball z.1 ε ⊆ ball β r \ {β} ∧ ∃ g : ℂ → ℂ, ContinuousOn g (ball z.1 ε) ∧ g z.1 = z.2 ∧
    (∀ T ∈ ball z.1 ε, (u.F T).IsRoot (g T)) ∧
    (∀ T ∈ ball z.1 ε, β.re < T.re → ∃ j, g T = S.Y j (u, T.re, T.im) ∧ Quot.mk _ j = q) ∧
    (∀ T ∈ ball z.1 ε, T.re < β.re →
      ∃ i, g T = S.Y i (u, T.re, T.im) ∧ Quot.mk _ (S.M u a b h i) = q)

private theorem component_count_eq_frame_cycle_count (hP : RootCoveringProps) (hC : FrameMonodromyProps) (S : Frame k d)
    (u : WeightedPlaneAndMonicCoefficients k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (hReMem2 : β.re ∈ Ioo a b)
    (hImMem : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → IsSeparableAt u x t) (hr : 0 < r)
    (hBallRect : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') :
    Nat.card (ConnectedComponents (u.separableRootLocus (ball β r \ {β}))) =
      Nat.card (Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w) := by
  classical
  set E := u.separableRootLocus (ball β r \ {β}) with hE
  set Q := Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w with hQ
  have hMemE : ∀ z, z ∈ E ↔ z.1 ∈ ball β r \ {β} ∧ (u.F z.1).Separable ∧ (u.F z.1).IsRoot z.2 :=
    fun z => Iff.rfl
  have hReIcc : ∀ T ∈ ball β r, T.re ∈ Icc a b := fun T hT => Ioo_subset_Icc_self (hBallRect T hT).1
  have hRootProp : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ t, IsSeparableAt u T.re t :=
    fun T hT hNonzero t => hreg _ (hReIcc T hT) t (Or.inl hNonzero)
  have hsep : ∀ T ∈ ball β r \ {β}, (u.F T).Separable := by
    rintro T ⟨hT, hTNeBeta⟩
    have hReOrIm : T.re ≠ β.re ∨ T.im ∈ Icc h h' \ {β.im} := by
      by_cases hBallSide : T.re = β.re
      · exact Or.inr ⟨Ioo_subset_Icc_self (hBallRect T hT).2, fun hImEq => hTNeBeta (Complex.ext hBallSide hImEq)⟩
      · exact Or.inl hBallSide
    simpa [IsSeparableAt] using hreg _ (hReIcc T hT) T.im hReOrIm
  have hNotBeta : ∀ T : ℂ, T.re ≠ β.re → T ∉ ({β} : Set ℂ) := fun T hNonzero hT => hNonzero (by rw [mem_singleton_iff.mp hT])
  have hIsRoot : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j, (u.F T).IsRoot (S.Y j (u, T.re, T.im)) :=
    fun T hT hNonzero j => by simpa using is_root_frame_y_of_regular_line S u (hRootProp T hT hNonzero) (t := T.im) j
  have hMemE3 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j, (T, S.Y j (u, T.re, T.im)) ∈ E :=
    fun T hT hNonzero j => (hMemE _).2 ⟨⟨hT, hNotBeta T hNonzero⟩, hsep T ⟨hT, hNotBeta T hNonzero⟩, hIsRoot T hT hNonzero j⟩
  have hRootUnique2 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ y, (u.F T).IsRoot y →
      ∃ j, S.Y j (u, T.re, T.im) = y :=
    fun T hT hNonzero y hy => exists_frame_sheet_eq_root S u (hRootProp T hT hNonzero) (by simpa using hy)
  have hinj : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j j',
      S.Y j (u, T.re, T.im) = S.Y j' (u, T.re, T.im) → j = j' :=
    fun T hT hNonzero j j' hYEq => frame_sheet_injective S u (hRootProp T hT hNonzero) hYEq
  have hSubsetAux3 : ∀ (P : Set ℂ), P ⊆ ball β r → (∀ T ∈ P, T.re ≠ β.re) → ∀ j,
      ContinuousOn (fun T : ℂ => S.Y j (u, T.re, T.im)) P :=
    fun P hP' hNonzero j T hT => (frame_sheet_continuousAt S u (hRootProp T (hP' hT) (hNonzero T hT)) j).continuousWithinAt
  have hReDistLe : ∀ T T' : ℂ, |T'.re - T.re| ≤ dist T' T := fun T T' => by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hsq : ∀ (c : ℂ) (x t ε : ℝ), 0 < ε → |x - c.re| < ε → t = c.im → (⟨x, t⟩ : ℂ) ∈ ball c ε := by
    intro c x t ε hε hx ht
    apply mem_ball_of_re_im_sq_lt hε.le
    simp only [ht, sub_self]
    nlinarith [abs_nonneg (x - c.re), sq_abs (x - c.re)]
  have hHorizontalCont : ∀ c : ℝ, Continuous (fun x : ℝ => (⟨x, c⟩ : ℂ)) := fun c => by
    have : (fun x : ℝ => (⟨x, c⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have hRightOpen : ∀ T ∈ ball β r, β.re < T.re →
      ∃ ε > 0, ball T ε ⊆ ball β r \ {β} ∧ ∀ T' ∈ ball T ε, β.re < T'.re := by
    intro T hT hlt
    refine ⟨min (T.re - β.re) (r - dist T β), lt_min (by linarith) (by linarith [mem_ball.mp hT]), ?_⟩
    have hBallSide : ∀ T' ∈ ball T (min (T.re - β.re) (r - dist T β)), β.re < T'.re := by
      intro T' hT'
      have h1 := hReDistLe T T'
      have h2 := (mem_ball.mp hT').trans_le (min_le_left _ _)
      have := (abs_sub_lt_iff.mp (h1.trans_lt h2)).2
      linarith
    refine ⟨fun T' hT' => ⟨?_, hNotBeta T' (hBallSide T' hT').ne'⟩, hBallSide⟩
    have h2 := (mem_ball.mp hT').trans_le (min_le_right _ _)
    exact mem_ball.mpr (by linarith [dist_triangle T' T β])
  have hLeftOpen : ∀ T ∈ ball β r, T.re < β.re →
      ∃ ε > 0, ball T ε ⊆ ball β r \ {β} ∧ ∀ T' ∈ ball T ε, T'.re < β.re := by
    intro T hT hlt
    refine ⟨min (β.re - T.re) (r - dist T β), lt_min (by linarith) (by linarith [mem_ball.mp hT]), ?_⟩
    have hBallSide : ∀ T' ∈ ball T (min (β.re - T.re) (r - dist T β)), T'.re < β.re := by
      intro T' hT'
      have h1 := hReDistLe T T'
      have h2 := (mem_ball.mp hT').trans_le (min_le_left _ _)
      have := (abs_sub_lt_iff.mp (h1.trans_lt h2)).1
      linarith
    refine ⟨fun T' hT' => ⟨?_, hNotBeta T' (hBallSide T' hT').ne⟩, hBallSide⟩
    have h2 := (mem_ball.mp hT').trans_le (min_le_right _ _)
    exact mem_ball.mpr (by linarith [dist_triangle T' T β])
  have hRightLabel : ∀ T ∈ ball β r, β.re < T.re → ∀ j,
      HasLocalCycleLabel S u a b h h' r β (T, S.Y j (u, T.re, T.im)) (Quot.mk _ j) := by
    intro T hT hlt j
    obtain ⟨ε, hε, hB, hR⟩ := hRightOpen T hT hlt
    refine ⟨ε, hε, hB, fun T' => S.Y j (u, T'.re, T'.im),
      hSubsetAux3 _ (fun T' hT' => (hB hT').1) (fun T' hT' => (hR T' hT').ne') j, rfl,
      fun T' hT' => hIsRoot T' (hB hT').1 (hR T' hT').ne' j, fun T' _ _ => ⟨j, rfl, rfl⟩,
      fun T' hT' hlt' => absurd (hR T' hT') (not_lt.mpr hlt'.le)⟩
  have hLeftLabel : ∀ T ∈ ball β r, T.re < β.re → ∀ i,
      HasLocalCycleLabel S u a b h h' r β (T, S.Y i (u, T.re, T.im)) (Quot.mk _ (S.M u a b h i)) := by
    intro T hT hlt i
    obtain ⟨ε, hε, hB, hL⟩ := hLeftOpen T hT hlt
    refine ⟨ε, hε, hB, fun T' => S.Y i (u, T'.re, T'.im),
      hSubsetAux3 _ (fun T' hT' => (hB hT').1) (fun T' hT' => (hL T' hT').ne) i, rfl,
      fun T' hT' => hIsRoot T' (hB hT').1 (hL T' hT').ne i,
      fun T' hT' hlt' => absurd (hL T' hT') (not_lt.mpr hlt'.le), fun T' _ _ => ⟨i, rfl, rfl⟩⟩
  have hball : ∀ T ∈ ball β r \ {β}, ∃ ε > 0, ball T ε ⊆ ball β r \ {β} := fun T hT =>
    Metric.isOpen_iff.mp (isOpen_ball.sdiff isClosed_singleton) T hT
  have hExistsLabel : ∀ z ∈ E, ∃ q, HasLocalCycleLabel S u a b h h' r β z q := by
    intro z hz
    obtain ⟨⟨hzBall, hzNeBeta⟩, hzs, hzr⟩ := (hMemE z).1 hz
    rcases lt_trichotomy z.1.re β.re with hl | heq | hg
    · obtain ⟨i, hi⟩ := hRootUnique2 z.1 hzBall hl.ne z.2 hzr
      have := hLeftLabel z.1 hzBall hl i
      rw [hi] at this
      exact ⟨_, this⟩
    swap
    · obtain ⟨j, hj⟩ := hRootUnique2 z.1 hzBall hg.ne' z.2 hzr
      have := hRightLabel z.1 hzBall hg j
      rw [hj] at this
      exact ⟨_, this⟩
    obtain ⟨g, ε₀, hε₀, hgCont4, hgUnique, hgr, -⟩ := exists_unique_local_root_branch_on_ball hP hk u hzs hzr
    obtain ⟨ε₁, hε₁, hB₁⟩ := hball z.1 ⟨hzBall, hzNeBeta⟩
    set ε := min ε₀ ε₁ with hEpsDef
    have hε : 0 < ε := lt_min hε₀ hε₁
    have hBallSub : ball z.1 ε ⊆ ball β r \ {β} := (ball_subset_ball (min_le_right _ _)).trans hB₁
    have hBallSub4 : ball z.1 ε ⊆ ball z.1 ε₀ := ball_subset_ball (min_le_left _ _)
    have hgCont2 : ContinuousOn g (ball z.1 ε) := hgCont4.mono hBallSub4
    have hgRoot : ∀ T ∈ ball z.1 ε, (u.F T).IsRoot (g T) := fun T hT => hgr T (hBallSub4 hT)
    have hBallSep : ∀ T ∈ ball z.1 ε, (u.F T).Separable := fun T hT => hsep T (hBallSub hT)
    set rightPoint : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩ with hTR
    set leftPoint : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩ with hLeftDef
    have hRightMem : rightPoint ∈ ball z.1 ε := hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
    have hTLMem : leftPoint ∈ ball z.1 ε := hsq _ _ _ _ hε
      (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith) rfl
    have hTRRight : β.re < rightPoint.re := by simp only [hTR]; linarith
    have hTLLeft : leftPoint.re < β.re := by simp only [hLeftDef]; linarith
    set rightHalfBall := ball z.1 ε ∩ {T : ℂ | β.re < T.re}
    set leftHalfBall := ball z.1 ε ∩ {T : ℂ | T.re < β.re}
    have hRightPreconnected : IsPreconnected rightHalfBall := ((convex_ball _ _).inter (convex_halfSpace_re_gt β.re)).isPreconnected
    have hLeftPreconnected : IsPreconnected leftHalfBall := ((convex_ball _ _).inter (convex_halfSpace_re_lt β.re)).isPreconnected
    obtain ⟨j, hj⟩ := hRootUnique2 rightPoint (hBallSub hRightMem).1 hTRRight.ne' (g rightPoint) (hgRoot rightPoint hRightMem)
    obtain ⟨i, hi⟩ := hRootUnique2 leftPoint (hBallSub hTLMem).1 hTLLeft.ne (g leftPoint) (hgRoot leftPoint hTLMem)
    have hgEqOn : EqOn g (fun T : ℂ => S.Y j (u, T.re, T.im)) rightHalfBall :=
      eqOn_root_branch_of_preconnected hP hk u hRightPreconnected (fun T hT => hBallSep T hT.1) (hgCont2.mono inter_subset_left)
        (hSubsetAux3 _ (fun T hT => (hBallSub hT.1).1) (fun T hT => hT.2.ne') j) (fun T hT => hgRoot T hT.1)
        (fun T hT => hIsRoot T (hBallSub hT.1).1 hT.2.ne' j) ⟨hRightMem, hTRRight⟩ hj.symm
    have hgEqOnI : EqOn g (fun T : ℂ => S.Y i (u, T.re, T.im)) leftHalfBall :=
      eqOn_root_branch_of_preconnected hP hk u hLeftPreconnected (fun T hT => hBallSep T hT.1) (hgCont2.mono inter_subset_left)
        (hSubsetAux3 _ (fun T hT => (hBallSub hT.1).1) (fun T hT => hT.2.ne) i) (fun T hT => hgRoot T hT.1)
        (fun T hT => hIsRoot T (hBallSub hT.1).1 hT.2.ne i) ⟨hTLMem, hTLLeft⟩ hi.symm
    have hImNe : z.1.im ≠ β.im := fun h' => hzNeBeta (mem_singleton_iff.mpr (Complex.ext heq h'))
    have hPathProp : ∀ (η : ℝ → ℂ), ContinuousOn η (Icc leftPoint.re rightPoint.re) →
        (∀ x ∈ Icc leftPoint.re rightPoint.re, (u.F ⟨x, z.1.im⟩).IsRoot (η x)) → η leftPoint.re = g leftPoint → η rightPoint.re = g rightPoint := by
      intro η hEtaCont2 hEtaRoot2 hη₁
      set segment2 := (fun x : ℝ => (⟨x, z.1.im⟩ : ℂ)) '' Icc leftPoint.re rightPoint.re
      have hHs : segment2 ⊆ ball z.1 ε := by
        rintro _ ⟨x, hx, rfl⟩
        refine hsq _ _ _ _ hε (abs_sub_lt_iff.mpr ⟨?_, ?_⟩) rfl
        · have := hx.2; simp only [hTR] at this; linarith
        · have := hx.1; simp only [hLeftDef] at this; linarith
      have hPreconn5 : IsPreconnected segment2 := isPreconnected_Icc.image _ (hHorizontalCont _).continuousOn
      have hEqOnBall := eqOn_root_branch_of_preconnected hP hk u hPreconn5 (fun T hT => hBallSep T (hHs hT))
        (hgCont2.mono hHs) (g₂ := fun T => η T.re)
        (hEtaCont2.comp Complex.continuous_re.continuousOn (by rintro _ ⟨x, hx, rfl⟩; exact hx))
        (fun T hT => hgRoot T (hHs hT)) (by rintro _ ⟨x, hx, rfl⟩; exact hEtaRoot2 x hx)
        (T₀ := leftPoint) ⟨leftPoint.re, left_mem_Icc.mpr (by simp only [hLeftDef, hTR]; linarith), rfl⟩ hη₁.symm
      exact (hEqOnBall ⟨rightPoint.re, right_mem_Icc.mpr (by simp only [hLeftDef, hTR]; linarith), rfl⟩).symm
    have hTRBall := (hBallSub hRightMem).1
    have hTLBall := (hBallSub hTLMem).1
    have hq : (Quot.mk _ j : Q) = Quot.mk _ (S.M u a b h i) := by
      rcases lt_or_gt_of_ne hImNe with hlo | hhi
      · obtain ⟨hAdmissible80, hM⟩ := monodromy_eq_lower_of_lt_im hC S u hk hReMem2 hImMem hreg (x₁ := leftPoint.re) (x₂ := rightPoint.re)
          (t := z.1.im) (hBallRect leftPoint hTLBall).1.1.le hTLLeft hTRRight (hBallRect rightPoint hTRBall).1.2.le
          (hBallRect z.1 hzBall).2.1.le hlo
        obtain ⟨η, hEtaCont2, hEtaRoot2, hη₁, hη₂⟩ := S.cross u leftPoint.re rightPoint.re z.1.im i hAdmissible80
        have e1 : η rightPoint.re = g rightPoint := hPathProp η hEtaCont2 hEtaRoot2 (by rw [hη₁]; exact (hgEqOnI ⟨hTLMem, hTLLeft⟩).symm)
        have e2 : S.Y j (u, rightPoint.re, rightPoint.im) = S.Y (S.M u leftPoint.re rightPoint.re z.1.im i) (u, rightPoint.re, rightPoint.im) :=
          (hgEqOn ⟨hRightMem, hTRRight⟩).symm.trans (e1.symm.trans hη₂)
        rw [hinj rightPoint hTRBall hTRRight.ne' _ _ e2, hM]
      · obtain ⟨hAdmissible80, hM⟩ := monodromy_eq_upper_of_gt_im hC S u hk hReMem2 hImMem hreg (x₁ := leftPoint.re) (x₂ := rightPoint.re)
          (t := z.1.im) (hBallRect leftPoint hTLBall).1.1.le hTLLeft hTRRight (hBallRect rightPoint hTRBall).1.2.le
          hhi (hBallRect z.1 hzBall).2.2.le
        obtain ⟨η, hEtaCont2, hEtaRoot2, hη₁, hη₂⟩ := S.cross u leftPoint.re rightPoint.re z.1.im i hAdmissible80
        have e1 : η rightPoint.re = g rightPoint := hPathProp η hEtaCont2 hEtaRoot2 (by rw [hη₁]; exact (hgEqOnI ⟨hTLMem, hTLLeft⟩).symm)
        have e2 : S.Y j (u, rightPoint.re, rightPoint.im) = S.Y (S.M u leftPoint.re rightPoint.re z.1.im i) (u, rightPoint.re, rightPoint.im) :=
          (hgEqOn ⟨hRightMem, hTRRight⟩).symm.trans (e1.symm.trans hη₂)
        rw [hinj rightPoint hTRBall hTRRight.ne' _ _ e2, hM]
        exact (Quot.sound (by simp)).symm
    refine ⟨Quot.mk _ j, ε, hε, hBallSub, g, hgCont2, hgUnique, hgRoot, fun T hT hlt => ⟨j, hgEqOn ⟨hT, hlt⟩, rfl⟩,
      fun T hT hlt => ⟨i, hgEqOnI ⟨hT, hlt⟩, hq.symm⟩⟩
  have hLabelUnique : ∀ z ∈ E, ∀ q₁ q₂, HasLocalCycleLabel S u a b h h' r β z q₁ → HasLocalCycleLabel S u a b h h' r β z q₂ →
      q₁ = q₂ := by
    intro z hz q₁ q₂ ⟨ε₁, hε₁, hB₁, g₁, hc₁, hz₁, hr₁, hR₁, hL₁⟩ ⟨ε₂, hε₂, hB₂, g₂, hc₂, hz₂, hr₂, hR₂, hL₂⟩
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hs₁ : ball z.1 ε ⊆ ball z.1 ε₁ := ball_subset_ball (min_le_left _ _)
    have hs₂ : ball z.1 ε ⊆ ball z.1 ε₂ := ball_subset_ball (min_le_right _ _)
    have hEqOnBall : EqOn g₁ g₂ (ball z.1 ε) :=
      eqOn_root_branch_of_preconnected hP hk u (convex_ball _ _).isPreconnected
        (fun T hT => hsep T (hB₁ (hs₁ hT))) (hc₁.mono hs₁) (hc₂.mono hs₂) (fun T hT => hr₁ T (hs₁ hT))
        (fun T hT => hr₂ T (hs₂ hT)) (mem_ball_self hε) (hz₁.trans hz₂.symm)
    by_cases hReEq : β.re ≤ z.1.re
    · set T : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε :=
        hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
      have hTLeft : β.re < T.re := by show β.re < z.1.re + ε / 2; linarith
      obtain ⟨j₁, e₁, rfl⟩ := hR₁ T (hs₁ hT) hTLeft
      obtain ⟨j₂, e₂, rfl⟩ := hR₂ T (hs₂ hT) hTLeft
      rw [hinj T (hB₁ (hs₁ hT)).1 hTLeft.ne' j₁ j₂ (e₁.symm.trans ((hEqOnBall hT).trans e₂))]
    · rw [not_le] at hReEq
      set T : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε := hsq _ _ _ _ hε
        (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
            linarith) rfl
      have hTLeft : T.re < β.re := by show z.1.re - ε / 2 < β.re; linarith
      obtain ⟨i₁, e₁, rfl⟩ := hL₁ T (hs₁ hT) hTLeft
      obtain ⟨i₂, e₂, rfl⟩ := hL₂ T (hs₂ hT) hTLeft
      rw [hinj T (hB₁ (hs₁ hT)).1 hTLeft.ne i₁ i₂ (e₁.symm.trans ((hEqOnBall hT).trans e₂))]
  have hLabelProp : ∀ z ∈ E, ∀ q, HasLocalCycleLabel S u a b h h' r β z q →
      ∀ᶠ z' in 𝓝 z, z' ∈ E → HasLocalCycleLabel S u a b h h' r β z' q := by
    intro z hz q ⟨ε, hε, hB, g, hc, hgUnique, hr', hR, hL⟩
    obtain ⟨-, hzs, hzr⟩ := (hMemE z).1 hz
    obtain ⟨g₀, ε₀, hε₀, hc₀, hz₀, hr₀, hgSpec⟩ := exists_unique_local_root_branch_on_ball hP hk u hzs hzr
    set δ := min ε ε₀
    have hδ : 0 < δ := lt_min hε hε₀
    have hs : ball z.1 δ ⊆ ball z.1 ε := ball_subset_ball (min_le_left _ _)
    have hs₀ : ball z.1 δ ⊆ ball z.1 ε₀ := ball_subset_ball (min_le_right _ _)
    have hEqOnBall : EqOn g g₀ (ball z.1 δ) :=
      eqOn_root_branch_of_preconnected hP hk u (convex_ball _ _).isPreconnected
        (fun T hT => hsep T (hB (hs hT))) (hc.mono hs) (hc₀.mono hs₀) (fun T hT => hr' T (hs hT))
        (fun T hT => hr₀ T (hs₀ hT)) (mem_ball_self hδ) (hgUnique.trans hz₀.symm)
    have h1 : ∀ᶠ z' in 𝓝 z, z'.1 ∈ ball z.1 δ :=
      (continuous_fst.tendsto z).eventually (ball_mem_nhds z.1 hδ)
    filter_upwards [h1, hgSpec] with z' hzPrimeBall hRootUnique hzPrimeMem3
    have hzPrimeEq2 : z'.2 = g z'.1 := (hRootUnique ((hMemE z').1 hzPrimeMem3).2.2).trans (hEqOnBall hzPrimeBall).symm
    have hd : dist z'.1 z.1 < ε := (mem_ball.mp hzPrimeBall).trans_le (min_le_left _ _)
    have hsub : ball z'.1 (ε - dist z'.1 z.1) ⊆ ball z.1 ε := ball_subset_ball' (by linarith)
    exact ⟨ε - dist z'.1 z.1, by linarith, hsub.trans hB, g, hc.mono hsub, hzPrimeEq2.symm,
      fun T hT => hr' T (hsub hT), fun T hT => hR T (hsub hT), fun T hT => hL T (hsub hT)⟩
  have : Nonempty Q := ⟨Quot.mk _ ⟨0, hk⟩⟩
  let c : ℂ × ℂ → Q := fun z => Classical.epsilon (HasLocalCycleLabel S u a b h h' r β z)
  have hcLabel : ∀ z ∈ E, HasLocalCycleLabel S u a b h h' r β z (c z) := fun z hz =>
    Classical.epsilon_spec (hExistsLabel z hz)
  have hcEq : ∀ z ∈ E, ∀ q, HasLocalCycleLabel S u a b h h' r β z q → c z = q := fun z hz q hq =>
    hLabelUnique z hz _ _ (hcLabel z hz) hq
  have hloc : ∀ z ∈ E, ∀ᶠ z' in 𝓝[E] z, c z' = c z := by
    intro z hz
    filter_upwards [nhdsWithin_le_nhds (hLabelProp z hz _ (hcLabel z hz)), self_mem_nhdsWithin]
      with w hw hValE2
    exact hcEq w hValE2 _ (hw hValE2)
  set p : ℂ := ⟨β.re + r / 2, β.im⟩ with hp
  have hpMem : p ∈ ball β r := hsq _ _ _ _ hr (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
  have hpre : β.re < p.re := by show β.re < β.re + r / 2; linarith
  let base : Fin k → ℂ × ℂ := fun j => (p, S.Y j (u, p.re, p.im))
  have hbase : ∀ j, base j ∈ E := fun j => hMemE3 p hpMem hpre.ne' j
  have hcBase : ∀ j, c (base j) = Quot.mk _ j := fun j => hcEq _ (hbase j) _ (hRightLabel p hpMem hpre j)
  have hPermProp : ∀ i j, (S.M u a b h' * (S.M u a b h)⁻¹) i = j →
      base j ∈ connectedComponentIn E (base i) := fun i j hij =>
    WordMonodromy.mem_connectedComponentIn_right_cycle hC S u hk hReMem2 hImMem hreg hBallRect hpre hpMem ⟨1, by simpa using hij⟩
  have hTrans : ∀ {x y w : ℂ × ℂ}, y ∈ connectedComponentIn E x → w ∈ connectedComponentIn E y →
      w ∈ connectedComponentIn E x := fun h1 h2 => by rwa [connectedComponentIn_eq h1]
  have hRightComponent : ∀ T ∈ ball β r, β.re < T.re → ∀ j,
      base j ∈ connectedComponentIn E (T, S.Y j (u, T.re, T.im)) := by
    intro T hT hlt j
    have hPreconn5 : IsPreconnected (ball β r ∩ {T : ℂ | β.re < T.re}) :=
      ((convex_ball _ _).inter (convex_halfSpace_re_gt β.re)).isPreconnected
    exact graph_mem_connectedComponentIn hPreconn5
      (hSubsetAux3 _ (fun T hT => hT.1) (fun T hT => hT.2.ne') j)
      (fun T hT => hMemE3 T hT.1 hT.2.ne' j) ⟨hT, hlt⟩ ⟨hpMem, hpre⟩
  have hLeftComponent : ∀ T ∈ ball β r, T.re < β.re → ∀ i,
      base (S.M u a b h i) ∈ connectedComponentIn E (T, S.Y i (u, T.re, T.im)) := by
    intro T hT hlt i
    set lowerLeft : ℂ := ⟨β.re - r / 2, β.im - r / 2⟩ with hpL
    set lowerRight : ℂ := ⟨β.re + r / 2, β.im - r / 2⟩ with hCornerDef
    have hSqSum : (r / 2) ^ 2 + (r / 2) ^ 2 < r ^ 2 := by nlinarith
    have hpLBall : lowerLeft ∈ ball β r := mem_ball_of_re_im_sq_lt hr.le (by simp only [hpL]; ring_nf; ring_nf at hSqSum; linarith)
    have hpRBall : lowerRight ∈ ball β r := mem_ball_of_re_im_sq_lt hr.le (by simp only [hCornerDef]; ring_nf; ring_nf at hSqSum; linarith)
    have hpLLeft : lowerLeft.re < β.re := by show β.re - r / 2 < β.re; linarith
    have hpRRight : β.re < lowerRight.re := by show β.re < β.re + r / 2; linarith
    have h1 : (lowerLeft, S.Y i (u, lowerLeft.re, lowerLeft.im)) ∈ connectedComponentIn E (T, S.Y i (u, T.re, T.im)) := by
      have hPreconn5 : IsPreconnected (ball β r ∩ {T : ℂ | T.re < β.re}) :=
        ((convex_ball _ _).inter (convex_halfSpace_re_lt β.re)).isPreconnected
      exact graph_mem_connectedComponentIn hPreconn5
        (hSubsetAux3 _ (fun T hT => hT.1) (fun T hT => hT.2.ne) i)
        (fun T hT => hMemE3 T hT.1 hT.2.ne i) ⟨hT, hlt⟩ ⟨hpLBall, hpLLeft⟩
    obtain ⟨hAdmissible80, hM⟩ := monodromy_eq_lower_of_lt_im hC S u hk hReMem2 hImMem hreg (x₁ := lowerLeft.re) (x₂ := lowerRight.re)
      (t := β.im - r / 2) (hBallRect lowerLeft hpLBall).1.1.le hpLLeft hpRRight (hBallRect lowerRight hpRBall).1.2.le
      (hBallRect lowerLeft hpLBall).2.1.le (by linarith)
    obtain ⟨η, hEtaCont2, hEtaRoot2, hη₁, hη₂⟩ := S.cross u lowerLeft.re lowerRight.re (β.im - r / 2) i hAdmissible80
    set segment2 := (fun x : ℝ => (⟨x, β.im - r / 2⟩ : ℂ)) '' Icc lowerLeft.re lowerRight.re
    have hHs : ∀ T ∈ segment2, T ∈ ball β r \ {β} := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨mem_ball_of_re_im_sq_lt hr.le ?_, fun hxProp => ?_⟩
      · have hx1 := hx.1; have hx2 := hx.2
        simp only [hpL, hCornerDef] at hx1 hx2
        have : (x - β.re) ^ 2 ≤ (r / 2) ^ 2 := by nlinarith
        show (x - β.re) ^ 2 + (β.im - r / 2 - β.im) ^ 2 < r ^ 2
        nlinarith
      · have := congrArg Complex.im (mem_singleton_iff.mp hxProp)
        simp at this; linarith
    have h2 : (lowerRight, η lowerRight.re) ∈ connectedComponentIn E (lowerLeft, η lowerLeft.re) :=
      graph_mem_connectedComponentIn (f := fun T => η T.re)
        (isPreconnected_Icc.image _ (hHorizontalCont _).continuousOn)
        (hEtaCont2.comp Complex.continuous_re.continuousOn (by rintro _ ⟨x, hx, rfl⟩; exact hx))
        (by rintro _ ⟨x, hx, rfl⟩; exact (hMemE _).2 ⟨hHs _ ⟨x, hx, rfl⟩, hsep _ (hHs _ ⟨x, hx, rfl⟩), hEtaRoot2 x hx⟩)
        ⟨lowerLeft.re, left_mem_Icc.mpr (by linarith), rfl⟩ ⟨lowerRight.re, right_mem_Icc.mpr (by linarith), rfl⟩
    rw [hη₁, hη₂, hM] at h2
    exact hTrans h1 (hTrans h2 (hRightComponent lowerRight hpRBall hpRRight _))
  have hcover : ∀ z ∈ E, ∃ j, base j ∈ connectedComponentIn E z := by
    intro z hz
    obtain ⟨q, ε, hε, hB, g, hgCont4, hgUnique, hgr, hR, hL⟩ := hExistsLabel z hz
    have hGraphMem : ∀ T ∈ ball z.1 ε, (T, g T) ∈ connectedComponentIn E z := by
      intro T hT
      have := graph_mem_connectedComponentIn (convex_ball z.1 ε).isPreconnected hgCont4
        (fun T hT => (hMemE _).2 ⟨hB hT, hsep T (hB hT), hgr T hT⟩) (mem_ball_self hε) hT
      rwa [hgUnique] at this
    by_cases hReEq : β.re ≤ z.1.re
    · set T : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε :=
        hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
      have hTLeft : β.re < T.re := by show β.re < z.1.re + ε / 2; linarith
      obtain ⟨j, hj, -⟩ := hR T hT hTLeft
      have := hGraphMem T hT
      rw [hj] at this
      exact ⟨j, hTrans this (hRightComponent T (hB hT).1 hTLeft j)⟩
    · rw [not_le] at hReEq
      set T : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε := hsq _ _ _ _ hε
        (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
            linarith) rfl
      have hTLeft : T.re < β.re := by show z.1.re - ε / 2 < β.re; linarith
      obtain ⟨i, hi, -⟩ := hL T hT hTLeft
      have := hGraphMem T hT
      rw [hi] at this
      exact ⟨_, hTrans this (hLeftComponent T (hB hT).1 hTLeft i)⟩
  exact ConnectedComponentsQuotient.card_connectedComponents_eq_card_quot c hloc base hbase hcBase hPermProp hcover

private theorem eventually_ball_in_rectangle {a b h h' : ℝ} {β : ℂ} (hReMem2 : β.re ∈ Ioo a b)
    (hImMem : β.im ∈ Ioo h h') :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h' := by
  have h₀ : 0 < min (min (β.re - a) (b - β.re)) (min (β.im - h) (h' - β.im)) := by
    simp only [lt_min_iff, sub_pos]; exact ⟨⟨hReMem2.1, hReMem2.2⟩, hImMem.1, hImMem.2⟩
  filter_upwards [Ioo_mem_nhdsGT h₀] with r ⟨hr, hr₀⟩
  refine ⟨hr, fun T hT => ?_⟩
  have hd : dist T β < r := mem_ball.mp hT
  have h1 : |T.re - β.re| ≤ dist T β := by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have h2 : |T.im - β.im| ≤ dist T β := by
    rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hm := lt_min_iff.mp hr₀
  have hm1 := lt_min_iff.mp hm.1
  have hMinLt := lt_min_iff.mp hm.2
  obtain ⟨hSub1Lt, h1b⟩ := abs_sub_lt_iff.mp (h1.trans_lt hd)
  obtain ⟨hSub2Lt, h2b⟩ := abs_sub_lt_iff.mp (h2.trans_lt hd)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem frame_local_cycles_of_transport_laws : LocalCycleStep := by
  intro hP hC k d S u a b h h' β hk hReMem2 hImMem hreg
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ball_in_rectangle hReMem2 hImMem] with r ⟨hr, hBallRect⟩
    exact component_count_eq_frame_cycle_count hP hC S u hk hReMem2 hImMem hreg hr hBallRect
  · filter_upwards [eventually_ball_in_rectangle hReMem2 hImMem] with r ⟨hr, hBallRect⟩
    intro x t j j' hT hx hj
    split_ifs at hj with hlt
    · exact WordMonodromy.mem_connectedComponentIn_left_cycle hC S u hk hReMem2 hImMem hreg hBallRect hlt hT hj
    · exact WordMonodromy.mem_connectedComponentIn_right_cycle hC S u hk hReMem2 hImMem hreg hBallRect
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx)) hT hj

end ArithmeticCore.MilnorWood2.RootMonodromy
