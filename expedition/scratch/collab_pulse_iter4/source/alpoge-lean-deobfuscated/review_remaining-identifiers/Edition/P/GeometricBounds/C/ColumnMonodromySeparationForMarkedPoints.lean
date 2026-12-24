/- Reading edition
Shows that marked points whose sheets end up in the same real-part column near a base
model must coincide. It uses root separation, a uniform strip margin and continuity of
point evaluations.
-/

import P.GeometricBounds.M.MarkedMonodromyProofDependencies
import P.GeometricBounds.F.FiniteNonSeparableCurveLocus
import P.GeometricBounds.R.RootClusterTrackingInBoxes

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy ArithmeticCore.MilnorWood2.RootMonodromy Complex RootClusters

variable {k d n : ℕ}


private lemma exists_pos_le_abs_sub_of_finite {E : Set ℝ} (hE : E.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ E, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hE.sdiff (t := {c})).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs hSetMem => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, hSetMem⟩

private lemma orderedProduct_insert_of_lt {D : ℕ} {P : Finset (Fin D)} {i : Fin D} (hP : ∀ j ∈ P, j < i) :
    subsetWord (insert i P) = subsetWord P * gen i := by
  have key : ∀ l : List (Fin D), l.Pairwise (· < ·) → i ∈ l →
      l.filter (· ∈ insert i P) = l.filter (· ∈ P) ++ [i] := by
    intro l hl hi
    induction l with
    | nil => simp at hi
    | cons a l ih =>
      rw [List.pairwise_cons] at hl
      rcases List.mem_cons.1 hi with rfl | hi'
      · have h1 : l.filter (· ∈ insert i P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [Finset.mem_insert, decide_eq_true_eq, not_or]
          exact ⟨this.ne', fun h => absurd (hP x h) (not_lt.2 this.le)⟩
        have h2 : l.filter (· ∈ P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [decide_eq_true_eq]
          exact fun h => absurd (hP x h) (not_lt.2 this.le)
        have h3 : i ∉ P := fun h => lt_irrefl _ (hP i h)
        rw [List.filter_cons, List.filter_cons, h1, h2]
        simp [h3]
      · have hai : a ≠ i := (hl.1 i hi').ne
        rw [List.filter_cons, List.filter_cons, ih hl.2 hi']
        by_cases ha : a ∈ P <;> simp [ha, hai]
  simp only [subsetWord, wordProduct2]
  rw [key _ (List.pairwise_lt_finRange D) (List.mem_finRange i)]
  simp

private lemma sheet_near_iff_of_permuted_index (hW : wordActionLaws) (hIndexJ : MarkedBranchTransportProperties) (hP : RootCoveringProps) (Q : MarkedBranchData k d n)
    (u : AdmissibleParameters2 k (d + 2) n) {β₀ : ℂ} {r ρ : ℝ} {P : ℂ → Prop} (hr : 0 < r)
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z')
    (hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) →
      (u.1.1.F T).Separable)
    (hRootsNear : ∀ T ∈ ball β₀ r, ∀ Y, (u.1.1.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ)
    (hBallOfStrip : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) →
      Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4))
    (p : Fin (d + n + 2)) (hp : Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4)) (j : Fin k) {z : ℂ} (hz : P z) :
    dist (Q.S.Y (edgeSwap (Q.ε' u p) j) (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ ↔
      dist (Q.S.Y j (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ := by
  classical
  have hk : 0 < k := Q.pos
  have hTorusProp := ((hIndexJ k d n Q).2 u).2.2
  have hWInst := hW (d + n) (Fin k) (Q.ε' u)
  have hReDist : ∀ {T : ℂ} {s : ℝ}, T ∈ ball β₀ s → -s < T.re - β₀.re ∧ T.re - β₀.re < s := by
    intro T s h
    rw [mem_ball, Complex.dist_eq] at h
    exact abs_lt.1 (lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (T - β₀)) h)
  have hImBound2 : ∀ {T : ℂ} {s : ℝ}, T ∈ ball β₀ s → -s < T.im - β₀.im ∧ T.im - β₀.im < s := by
    intro T s h
    rw [mem_ball, Complex.dist_eq] at h
    exact abs_lt.1 (lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (T - β₀)) h)
  have hMassOne2 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, IsSeparableAt u.1.1 x τ) →
      Q.S.M u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) = 1 := by
    intro x hAx hxB hxl
    have hadm : IsSeparableRectangle u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) := by
      refine ⟨hAx, fun τ => ⟨?_, hxl τ⟩, fun x' hx' => ?_⟩
      · refine hreg _ ⟨le_rfl, by simp only; linarith⟩ fun hm => ?_
        have := (hReDist hm).1
        simp only at this
        linarith
      · refine hreg _ ⟨hx'.1, le_trans hx'.2 hxB⟩ fun hm => ?_
        have := (hImBound2 hm).1
        simp only at this
        linarith
    have key : ∀ S : Finset (Fin (d + n + 2)), (∀ q ∈ S, (Q.R'.y (Q.all u) q).re ∈
        Ioo (β₀.re - r / 2) x ∧ (Q.R'.y (Q.all u) q).im < β₀.im - r / 2) → subsetWord S = 1 := by
      intro S hS
      have : S = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
        obtain ⟨h1, h2⟩ := hS q hq
        have hb := hBallOfStrip q ⟨h1.1.le, by linarith [h1.2]⟩
        have := (hImBound2 hb).1
        linarith
      subst this
      simp [subsetWord, wordProduct2]
    ext v
    rw [hTorusProp _ _ _ v hadm, key _ fun q hq => by simpa using hq, (hWInst v).2.1]
    rfl
  have hfin : {T | ¬(u.1.1.F T).Separable}.Finite := ((hP k (d + 2) hk).2.2 u.1.1).2.1
  set badSet : Set ℂ := {T | ¬(u.1.1.F T).Separable} ∪ range (Q.R'.y (Q.all u)) with hYAux6
  have hBadFinite : badSet.Finite := hfin.union (finite_range _)
  set c := (Q.R'.y (Q.all u) p).re with hc
  set e := (Q.R'.y (Q.all u) p).im with he
  obtain ⟨δ, hδ, hReSep⟩ := exists_pos_le_abs_sub_of_finite (hBadFinite.image Complex.re) c
  obtain ⟨η, hη, hImSep⟩ := exists_pos_le_abs_sub_of_finite (hBadFinite.image Complex.im) e
  set δ' := min (δ / 2) (r / 8) with hDeltaPos
  set η' := min (η / 2) (r / 8) with hHalf
  have hDeltaPos2 : 0 < δ' := lt_min (by linarith) (by linarith)
  have hEtaPos : 0 < η' := lt_min (by linarith) (by linarith)
  have hDeltaLeHalf : δ' ≤ δ / 2 := min_le_left _ _
  have hDeltaLeR : δ' ≤ r / 8 := min_le_right _ _
  have hEtaLeHalf : η' ≤ η / 2 := min_le_left _ _
  have hEtaLeR : η' ≤ r / 8 := min_le_right _ _
  have hReDistP := hReDist hp
  have hImP := hImBound2 hp
  have hReEq5 : ∀ T ∈ badSet, |T.re - c| < δ → T.re = c := by
    intro T hT hlt
    by_contra hNonzero
    have := hReSep _ ⟨T, hT, rfl⟩ hNonzero
    linarith
  have hImSnap : ∀ T ∈ badSet, |T.im - e| < η → T.im = e := by
    intro T hT hlt
    by_contra hNonzero
    have := hImSep _ ⟨T, hT, rfl⟩ hNonzero
    linarith
  have hNearGood : ∀ x, x ≠ c → |x - c| < δ → ∀ τ, IsSeparableAt u.1.1 x τ := by
    intro x hxc hxNear τ
    by_contra hT
    exact hxc (hReEq5 ⟨x, τ⟩ (Or.inl hT) hxNear)
  have hadm : ∀ h, h ≠ e → |h - e| < η → IsSeparableRectangle u.1.1 (c - δ') (c + δ') h := by
    intro h hHE hBound
    refine ⟨by linarith, fun τ => ⟨hNearGood _ (by linarith) ?_ τ, hNearGood _ (by linarith) ?_ τ⟩, fun x _ => ?_⟩
    · rw [show c - δ' - c = -δ' by ring, abs_neg, abs_of_pos hDeltaPos2]; linarith
    · rw [show c + δ' - c = δ' by ring, abs_of_pos hDeltaPos2]; linarith
    · by_contra hT
      exact hHE (hImSnap ⟨x, h⟩ (Or.inl hT) hBound)
  have hAdmissible : IsSeparableRectangle u.1.1 (c - δ') (c + δ') (e - η') :=
    hadm _ (by linarith) (by rw [show e - η' - e = -η' by ring, abs_neg, abs_of_pos hEtaPos]; linarith)
  have hA1 : IsSeparableRectangle u.1.1 (c - δ') (c + δ') (e + η') :=
    hadm _ (by linarith) (by rw [show e + η' - e = η' by ring, abs_of_pos hEtaPos]; linarith)
  have hinj : Function.Injective (Q.R'.y (Q.all u)) := fun q q' h =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [h])
  have hcol : ∀ q, (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') → (Q.R'.y (Q.all u) q).re = c :=
    fun q hq => hReEq5 _ (Or.inr ⟨q, rfl⟩) (abs_sub_lt_iff.2 ⟨by linarith [hq.2], by linarith [hq.1]⟩)
  have hsplit : ∀ S₁ S₀ : Finset (Fin (d + n + 2)),
      (∀ q, q ∈ S₁ ↔ (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') ∧ (Q.R'.y (Q.all u) q).im < e + η') →
      (∀ q, q ∈ S₀ ↔ (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') ∧ (Q.R'.y (Q.all u) q).im < e - η') →
      subsetWord S₁ = subsetWord S₀ * gen p := by
    intro S₁ S₀ h1 h0
    have hlt : ∀ q ∈ S₀, q < p := by
      intro q hq
      obtain ⟨hReEq16, hImLt4⟩ := (h0 q).1 hq
      apply (Q.R'.sorted (Q.all u)).lt_iff_lt.1
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hcol q hReEq16, by simp only; linarith⟩)
    have hSEq : S₁ = insert p S₀ := by
      ext q
      rw [Finset.mem_insert, h1, h0]
      constructor
      · rintro ⟨hReEq16, hImLt4⟩
        by_cases hImEq10 : (Q.R'.y (Q.all u) q).im = e
        · exact Or.inl (hinj (Complex.ext (hcol q hReEq16) hImEq10))
        · refine Or.inr ⟨hReEq16, ?_⟩
          by_contra hControl4
          have h3 := hImSep _ ⟨_, Or.inr ⟨q, rfl⟩, rfl⟩ hImEq10
          have h4 : |(Q.R'.y (Q.all u) q).im - e| < η := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
          linarith
      · rintro (rfl | ⟨hReEq16, hImLt4⟩)
        · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
        · exact ⟨hReEq16, by linarith⟩
    rw [hSEq, orderedProduct_insert_of_lt hlt]
  have hM : ∀ v, Q.S.M u.1.1 (c - δ') (c + δ') (e + η') v =
      edgeSwap (Q.ε' u p) (Q.S.M u.1.1 (c - δ') (c + δ') (e - η') v) := by
    intro v
    rw [hTorusProp _ _ _ v hA1, hTorusProp _ _ _ v hAdmissible, hsplit _ _ (fun q => ?_) (fun q => ?_),
      (((hWInst v).2.2.2.2 _).1 _).1, ((hWInst _).2.2.2.1 p).1]
    · simp
    · simp
  have hx : β₀.re - r / 2 ≤ c - δ' := by linarith
  have hx' : c + δ' ≤ β₀.re + r / 2 := by linarith
  have e1 := monodromy_sheet_near_iff Q.S u.1.1 hr hsep hreg hRootsNear hMassOne2 hx hx' hA1
    ⟨by linarith, by linarith⟩ ((Q.S.M u.1.1 (c - δ') (c + δ') (e - η')).symm j) hz
  have e0 := monodromy_sheet_near_iff Q.S u.1.1 hr hsep hreg hRootsNear hMassOne2 hx hx' hAdmissible
    ⟨by linarith, by linarith⟩ ((Q.S.M u.1.1 (c - δ') (c + δ') (e - η')).symm j) hz
  rw [hM, Equiv.apply_symm_apply] at e1
  rw [Equiv.apply_symm_apply] at e0
  exact e1.trans e0.symm

private lemma strip_index_unique {a : ℕ → ℝ} (ha : StrictMono a) {x : ℝ} {s t : ℕ} (hs : x ∈ Ioo (a s) (a (s + 1)))
    (ht : x ∈ Ioo (a t) (a (t + 1))) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · have : a (s + 1) ≤ a t := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.2, ht.1]
  · exact h
  · have : a (t + 1) ≤ a s := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.1, ht.2]

private lemma exists_uniform_strip_margin {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (hReClose : ∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) :
    ∃ δ > 0, ∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1) := by
  have hEventuallyGap : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Finset.range L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1) := by
    refine (eventually_all_finset _).2 fun t ht => ?_
    have h := hReClose t (Finset.mem_range.1 ht)
    have hm : (0 : ℝ) < min ((β t).re - a t) (a (t + 1) - (β t).re) := lt_min (by linarith [h.1]) (by linarith [h.2])
    filter_upwards [Ioo_mem_nhdsGT hm] with δ hδ
    exact ⟨by linarith [hδ.2, min_le_left ((β t).re - a t) (a (t + 1) - (β t).re)],
      by linarith [hδ.2, min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)]⟩
  obtain ⟨δ, h1, h2⟩ := (hEventuallyGap.and self_mem_nhdsWithin).exists
  exact ⟨δ, h2, fun t ht => h1 t (Finset.mem_range.2 ht)⟩

private lemma abs_re_sub_le_dist (T β : ℂ) : |T.re - β.re| ≤ dist T β := by
  rw [Complex.dist_eq, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

private lemma abs_im_sub_le_dist (T β : ℂ) : |T.im - β.im| ≤ dist T β := by
  rw [Complex.dist_eq, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

private lemma orderedProduct_eq_one_of_empty {D : ℕ} (S : Finset (Fin D)) (h : S = ∅) : subsetWord S = 1 := by
  subst h
  simp [subsetWord, wordProduct2]

private lemma continuous_marked_point_eval (i : Fin n) :
    Continuous fun w : MarkedPlanePresentation k d n => (w.1.F (w.2 i).1).eval (w.2 i).2 := by
  simp only [CurveDiscriminantLocus.eval_f_eq2]
  fun_prop

private lemma eventually_points_eq_of_same_column (cell_decomposition_inputs_assembled : CellDecompositionInputs) (hIndexJ : MarkedBranchTransportProperties) (Q : MarkedBranchData k d n)
    {u₀ : MarkedPlanePresentation k (d + 2) n} {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (hSplit29 : IsExceptionalStripPartition u₀.1 L a β)
    (hBranch14 : ∀ i, ∃ t < L, (u₀.2 i).1 = β t) {δ : ℝ} (hδ : 0 < δ)
    (hMargin3 : ∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) {t : ℕ} (ht : t < L) :
    ∀ᶠ w in 𝓝 u₀, ∀ (u : AdmissibleParameters2 k (d + 2) n), u.1 = w → ∀ col i i',
      IsColumnAssignment (Q.R'.y (Q.all u)) L a col → col (Q.m u i) = t → col (Q.m u i') = t →
      ∀ v ∈ Q.ε' u (Q.m u i), ∀ g ∈ sub2 {p | col p = t}, walkEndpoint (Q.ε' u) v g ∈ Q.ε' u (Q.m u i') →
        u₀.2 i = u₀.2 i' := by
  have hk : 0 < k := Q.pos
  have hP : RootCoveringProps := cell_decomposition_inputs_assembled.hCellsAtInfinity
  have hW : wordActionLaws := cell_decomposition_inputs_assembled.monodromy_package_assembled.walkTrace
  set β₀ := β t with hβ₀
  set P : ℂ → Prop := fun z => (u₀.1.F β₀).IsRoot z with hPEq
  have hfin : {z | P z}.Finite :=
    Polynomial.finite_setOfPred_isRoot (((hP k (d + 2) hk).2.2 u₀.1).1 β₀).1.ne_zero
  obtain ⟨ρ, hρ, hsep⟩ := exists_pos_triple_le_dist_of_finite hfin
  have hroots := eventually_roots_near cell_decomposition_inputs_assembled.hCells hk u₀.1 β₀ hρ
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hroots
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := hroots
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  set r := min r₁ δ with hr
  have hr0 : 0 < r := lt_min hr₁ hδ
  have hrLeROne : r ≤ r₁ := min_le_left _ _
  have hrLeDelta : r ≤ δ := min_le_right _ _
  set ε₀ := min (min (r / 4) δ) ρ with hε₀
  have hEps0Pos : 0 < ε₀ := lt_min (lt_min (by linarith) hδ) hρ
  have hε₁ : ε₀ ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂ : ε₀ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hEpsLeRho : ε₀ ≤ ρ := min_le_right _ _
  have hPaNear : ∀ᶠ w : MarkedPlanePresentation k (d + 2) n in 𝓝 u₀, pa w.1 := (continuous_fst.tendsto u₀).eventually hpa
  have E2 : ∀ᶠ w : MarkedPlanePresentation k (d + 2) n in 𝓝 u₀, ∀ T : ℂ, T.re ∈ Icc (a t) (a (t + 1)) →
      T ∉ ball β₀ (r / 4) → (w.1.F T).Separable :=
    (continuous_fst.tendsto u₀).eventually (eventually_separable_off_ball hP hk hSplit29 t (by linarith))
  have hDistNear : ∀ᶠ w : MarkedPlanePresentation k (d + 2) n in 𝓝 u₀, ∀ i, dist (w.2 i) (u₀.2 i) < ε₀ :=
    eventually_all.2 fun i => ((((continuous_apply i).comp continuous_snd).tendsto u₀).eventually
      (ball_mem_nhds _ hEps0Pos)).mono fun w hw => mem_ball.1 hw
  have hRootNear : ∀ᶠ w : MarkedPlanePresentation k (d + 2) n in 𝓝 u₀, ∀ i, (w.1.F (w.2 i).1).IsRoot (w.2 i).2 →
      (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2 := by
    refine eventually_all.2 fun i => ?_
    by_cases h0 : (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2
    · exact Eventually.of_forall fun _ _ => h0
    · have hEvalNe : (u₀.1.F (u₀.2 i).1).eval (u₀.2 i).2 ≠ 0 := h0
      exact ((continuous_marked_point_eval (k := k) (d := d + 2) i).continuousAt.eventually_ne hEvalNe).mono
        fun w hw hr => absurd hr hw
  filter_upwards [hPaNear, E2, hDistNear, hRootNear] with w h1 h2 h3 h4
  intro u huw col i i' hcol hi hi' v hWitness g hg hd
  subst huw
  have hA : a t + δ < β₀.re ∧ β₀.re + δ < a (t + 1) := hMargin3 t ht
  have hfst : ∀ i₀, dist (u.1.2 i₀).1 (u₀.2 i₀).1 < ε₀ := fun i₀ => by
    have := h3 i₀
    rw [Prod.dist_eq] at this
    exact lt_of_le_of_lt (le_max_left _ _) this
  have hsnd : ∀ i₀, dist (u.1.2 i₀).2 (u₀.2 i₀).2 < ε₀ := fun i₀ => by
    have := h3 i₀
    rw [Prod.dist_eq] at this
    exact lt_of_le_of_lt (le_max_right _ _) this
  have hInInterval : ∀ i₀, (Q.R'.y (Q.all u) (Q.m u i₀)).re ∈ Ioo (a t) (a (t + 1)) →
      (u₀.2 i₀).1 = β₀ ∧ (u.1.2 i₀).1 ∈ ball β₀ (r / 4) := by
    intro i₀ hReClose
    obtain ⟨s, hs, hsSpec⟩ := hBranch14 i₀
    have hReSubLe := abs_re_sub_le_dist (u.1.2 i₀).1 (u₀.2 i₀).1
    have hds := hMargin3 s hs
    rw [hsSpec] at hReSubLe
    have hReMem2 : (u.1.2 i₀).1.re ∈ Ioo (a s) (a (s + 1)) := by
      have := hfst i₀
      rw [hsSpec] at this
      constructor <;> linarith [abs_lt.1 (lt_of_le_of_lt hReSubLe (lt_of_lt_of_le this hε₂))]
    rw [(Q.point u i₀).1] at hReClose
    have hst : s = t := strip_index_unique hSplit29.1 hReMem2 hReClose
    rw [hst] at hsSpec
    refine ⟨hsSpec, ?_⟩
    rw [mem_ball]
    have := hfst i₀
    rw [hsSpec] at this
    exact lt_of_lt_of_le this hε₁

  have hBallOfStrip : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Ioo (a t) (a (t + 1)) → Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4) := by
    intro p hReClose
    by_cases hj : p ∈ range (Q.j u)
    · obtain ⟨i₀, rfl⟩ := hj
      rw [Q.branch u i₀] at hReClose ⊢
      by_contra hb
      exact (Q.edges u.toRootMonodromyGood).2.1 i₀ (h2 _ (Ioo_subset_Icc_self hReClose) hb)
    · obtain ⟨i₀, rfl⟩ := (Q.cover u p).1 hj
      have := (hInInterval i₀ hReClose).2
      rwa [(Q.point u i₀).1]
  have hsq : ∀ x, x ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → x ∈ Ioo (a t) (a (t + 1)) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) →
      (u.1.1.F T).Separable := fun T hT hb => h2 T (Ioo_subset_Icc_self (hsq _ hT)) hb
  have hIccProp : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) →
      Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4) := fun p hp => hBallOfStrip p (hsq _ hp)
  have hRootsNear : ∀ T ∈ ball β₀ r, ∀ Y, (u.1.1.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ :=
    fun T hT Y hY => hpab h1 (hball T (ball_subset_ball hrLeROne hT)) Y hY
  have hMassOne2 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, IsSeparableAt u.1.1 x τ) →
      Q.S.M u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) = 1 := by
    intro x hx1 hx2 hxl
    have hadm : IsSeparableRectangle u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) := by
      refine ⟨hx1, fun τ => ⟨?_, hxl τ⟩, fun x' hx' => ?_⟩
      · refine hreg _ ⟨le_rfl, by linarith⟩ fun hb => ?_
        have := abs_re_sub_le_dist ⟨β₀.re - r / 2, τ⟩ β₀
        rw [mem_ball] at hb
        simp only [sub_sub_cancel_left, abs_neg] at this
        rw [abs_of_pos (by linarith)] at this
        linarith
      · refine hreg _ ⟨hx'.1, hx'.2.trans hx2⟩ fun hb => ?_
        have := abs_im_sub_le_dist ⟨x', β₀.im - r / 2⟩ β₀
        rw [mem_ball] at hb
        simp only [sub_sub_cancel_left, abs_neg] at this
        rw [abs_of_pos (by linarith)] at this
        linarith
    refine Equiv.ext fun v => ?_
    rw [((hIndexJ k d n Q).2 u).2.2 _ _ _ v hadm, orderedProduct_eq_one_of_empty _ (Finset.eq_empty_of_forall_notMem fun p hp => ?_)]
    · simpa using (hW (d + n) (Fin k) (Q.ε' u) v).2.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hb := hIccProp p ⟨hp.1.1.le, hp.1.2.le.trans hx2⟩
      have := abs_im_sub_le_dist (Q.R'.y (Q.all u) p) β₀
      rw [mem_ball] at hb
      linarith [(abs_lt.1 (lt_of_le_of_lt this hb)).1, hp.2]
  have hsub : ∀ g ∈ sub2 ({p | col p = t} : Finset (Fin (d + n + 2))), ∀ j z, P z →
      (dist (Q.S.Y (walkEndpoint (Q.ε' u) j g) (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ ↔
        dist (Q.S.Y j (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      intro j z hz
      rw [((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.1 p).1]
      refine sheet_near_iff_of_permuted_index hW hIndexJ hP Q u hr0 hsep hreg hRootsNear hIccProp p ?_ j hz
      have hcp : col p = t := by simpa using hp
      apply hBallOfStrip
      have := (hcol.2 p).2
      rwa [hcp] at this
    | one =>
      intro j z hz
      rw [(hW (d + n) (Fin k) (Q.ε' u) j).2.1]
    | mul x y _ _ hx hy =>
      intro j z hz
      rw [(((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.2 x).1 y).1, hy _ _ hz, hx _ _ hz]
    | inv x _ hx =>
      intro j z hz
      have e : walkEndpoint (Q.ε' u) (walkEndpoint (Q.ε' u) j x⁻¹) x = j := by
        rw [← (((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.2 x⁻¹).1 x).1, inv_mul_cancel,
          (hW (d + n) (Fin k) (Q.ε' u) j).2.1]
      have := hx (walkEndpoint (Q.ε' u) j x⁻¹) z hz
      rw [e] at this
      exact this.symm
  obtain ⟨-, pointVal, hNormLe, hInvEpsilonLower⟩ := (Q.point u i)
  obtain ⟨-, sqPt, hPointMem8, hPointEq6⟩ := (Q.point u i')
  have hReMemI : (Q.R'.y (Q.all u) (Q.m u i)).re ∈ Ioo (a t) (a (t + 1)) := by
    have := (hcol.2 (Q.m u i)).2
    rwa [hi] at this
  have hReMemPrime : (Q.R'.y (Q.all u) (Q.m u i')).re ∈ Ioo (a t) (a (t + 1)) := by
    have := (hcol.2 (Q.m u i')).2
    rwa [hi'] at this
  obtain ⟨hTi, hTiSpec⟩ := hInInterval i hReMemI
  obtain ⟨hTSpec, hbVal⟩ := hInInterval i' hReMemPrime
  have hv' : v = pointVal := by
    rw [hInvEpsilonLower] at hWitness
    simpa using hWitness
  have hd' : walkEndpoint (Q.ε' u) v g = sqPt := by
    rw [hPointEq6] at hd
    simpa using hd
  have hPi : P (u₀.2 i).2 := by
    have := h4 i (u.2.2.1 i).2.2
    rwa [hTi] at this
  have hPAt : P (u₀.2 i').2 := by
    have := h4 i' (u.2.2.1 i').2.2
    rwa [hTSpec] at this
  have r1 := limit_sheet_near_corner Q.S u.1.1 hk hr0 hP hsep hreg hRootsNear hMassOne2 hTiSpec hNormLe hPi
    ((hsnd i).trans_le hEpsLeRho)
  have r2 := limit_sheet_near_corner Q.S u.1.1 hk hr0 hP hsep hreg hRootsNear hMassOne2 hbVal hPointMem8 hPAt
    ((hsnd i').trans_le hEpsLeRho)
  have hSubProp := (hsub g hg pointVal _ hPi).2 r1
  rw [← hv', hd'] at hSubProp
  have hz : (u₀.2 i).2 = (u₀.2 i').2 := by
    by_contra hNonzero
    have h5 := hsep _ _ hPi hPAt hNonzero
    have hTriangle := dist_triangle_left (u₀.2 i).2 (u₀.2 i').2 (Q.S.Y sqPt (u.1.1, β₀.re - r / 2, β₀.im - r / 2))
    linarith
  exact Prod.ext (hTi.trans hTSpec.symm) hz

theorem column_point_separation_holds : SameOrbitMarkedEqualityStep := by
  intro cell_decomposition_inputs_assembled _ hIndexJ _ k d n Q u₀ L a β hData
  obtain ⟨hSplit29, hBranch14⟩ := hData
  obtain ⟨δ, hδ, hMargin3⟩ := exists_uniform_strip_margin hSplit29.2.1
  refine ⟨_, (eventually_all_finset (Finset.range L)).2 fun t ht =>
    eventually_points_eq_of_same_column cell_decomposition_inputs_assembled hIndexJ Q hSplit29 hBranch14 hδ hMargin3 (Finset.mem_range.1 ht), ?_⟩
  intro u hu col t i i' hcol hi hi' v hWitness g hg hd
  have ht : t < L := hi ▸ (hcol.2 (Q.m u i)).1
  exact hu t (Finset.mem_range.2 ht) u rfl col i i' hcol hi hi' v hWitness g hg hd

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
