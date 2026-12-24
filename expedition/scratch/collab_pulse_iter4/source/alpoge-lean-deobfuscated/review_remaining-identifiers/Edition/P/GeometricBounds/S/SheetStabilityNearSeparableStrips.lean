/- Reading edition
Shows that separability over a vertical strip persists for nearby curves and that regular
strips have trivial monodromy. Combining these, right-limit sheets near a base point are
eventually uniquely determined.
-/

import P.GeometricBounds.M.MarkedMonodromyProofDependencies

noncomputable section

open Set Filter Topology Polynomial

namespace ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
open RootMonodromy

variable {k D : ℕ}

private lemma curve_eval_eq (u : WeightedPlaneAndMonicCoefficients k D) (T Y : ℂ) : (u.F T).eval Y =
    Y ^ k - T ^ (k + 1) + ∑ p : BelowDiagonalPairs k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
  simp [WeightedPlaneAndMonicCoefficients.F, eval_finsetSum]

private lemma continuous_eval_family : Continuous fun w : WeightedPlaneAndMonicCoefficients k D × ℂ × ℂ => (w.1.F w.2.1).eval w.2.2 := by
  simp only [curve_eval_eq]
  fun_prop

private lemma eventually_separable_on_strip (hp : RootCoveringProps) (hk : 0 < k) (u₀ : WeightedPlaneAndMonicCoefficients k D) (x δ : ℝ)
    (h : ∀ T : ℂ, |T.re - x| ≤ δ → (u₀.F T).Separable) :
    ∀ᶠ u in 𝓝 u₀, ∀ T : ℂ, |T.re - x| ≤ δ → (u.F T).Separable := by
  obtain ⟨-, hopen, hu⟩ := hp k D hk
  obtain ⟨-, -, ⟨ρ, hρ⟩, -⟩ := hu u₀
  have hK : IsCompact ({T : ℂ | |T.re - x| ≤ δ} ∩ Metric.closedBall 0 ρ) :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le (by fun_prop) continuous_const).inter Metric.isClosed_closedBall)
      (Metric.isBounded_closedBall.subset inter_subset_right)
  have hEventForall := hK.eventually_forall_of_forall_eventually (x₀ := u₀)
    (P := fun (u : WeightedPlaneAndMonicCoefficients k D) (T : ℂ) => (u.F T).Separable) fun T hT => hopen.mem_nhds (h T hT.1)
  filter_upwards [hρ, hEventForall] with u h1 h2 T hT
  by_cases hT' : ρ < ‖T‖
  · exact h1 T hT'
  · exact h2 T ⟨hT, by simpa using not_lt.1 hT'⟩

private lemma monodromy_eq_one_of_regular_strip (hc : FrameMonodromyProps) (hk : 0 < k) (S : Frame k D) (u : WeightedPlaneAndMonicCoefficients k D) (a b h : ℝ)
    (hadm : IsSeparableRectangle u a b h) (hreg : ∀ x ∈ Icc a b, ∀ t, IsSeparableAt u x t) : S.M u a b h = 1 := by
  obtain ⟨h₀, hLow, hle⟩ := ((S.low u).and (eventually_le_atBot h)).exists
  have hAdmExt : IsSeparableRectangle u a b h₀ := ⟨hadm.1, hadm.2.1, fun x hx => hreg x hx h₀⟩
  rw [(hc k D S u a b h₀ hk hAdmExt).2.1 h hle fun x hx t _ => hreg x hx t]
  exact hLow a b hAdmExt

private lemma exists_separable_strip_nbhd {u₀ : WeightedPlaneAndMonicCoefficients k D} {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ}
    (hAdmissible73 : IsExceptionalStripPartition u₀ L a β) {t : ℕ} (ht : t < L) (hsep : (u₀.F (β t)).Separable) :
    ∃ δ > 0, ∀ T : ℂ, |T.re - (β t).re| ≤ δ → (u₀.F T).Separable := by
  obtain ⟨hmono, hSchemePeriod, hPeriodAux⟩ := hAdmissible73
  obtain ⟨h1, h2⟩ := hSchemePeriod t ht
  refine ⟨min ((β t).re - a t) (a (t + 1) - (β t).re) / 2,
    half_pos (lt_min (by linarith) (by linarith)), fun T hT => ?_⟩
  by_contra hns
  obtain ⟨t', ht', rfl⟩ := hPeriodAux T (Or.inl hns)
  have hT := abs_le.1 hT
  have hm1 := min_le_left ((β t).re - a t) (a (t + 1) - (β t).re)
  have hMinLeRight := min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)
  obtain ⟨hFirstBound, h2'⟩ := hSchemePeriod t' ht'
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · have : a (t' + 1) ≤ a t := hmono.monotone (by omega)
    linarith
  · exact hns hsep
  · have : a (t + 1) ≤ a t' := hmono.monotone (by omega)
    linarith

private lemma eventually_limit_sheet_unique (hWitness : RightLimitSheetStability) (hc : FrameMonodromyProps) (hk : 0 < k) (S : Frame k D)
    (u₀ : WeightedPlaneAndMonicCoefficients k D) (z₀ : ℂ × ℂ) (hz₀ : z₀ ∈ u₀.separableRootLocus univ) (δ : ℝ) (hδ : 0 < δ)
    (hreg : ∀ᶠ u in 𝓝 u₀, ∀ T : ℂ, |T.re - z₀.1.re| ≤ δ → (u.F T).Separable) :
    ∃ v₀, ∀ᶠ w in 𝓝 (u₀, z₀), w.2 ∈ w.1.separableRootLocus univ → ∀ v, IsRightLimitSheet S w.1 w.2 v → v = v₀ := by
  obtain ⟨⟨v₀, hv₀, -⟩, hEventually⟩ := hWitness k D S u₀ hk z₀ hz₀
  obtain ⟨b, hb, hbIoo⟩ :=
    ((hEventually v₀ hv₀).and (Ioo_mem_nhdsGT (by linarith : z₀.1.re < z₀.1.re + δ))).exists
  refine ⟨v₀, ?_⟩
  have hI : Ioo (z₀.1.re - δ) b ∈ 𝓝 z₀.1.re := isOpen_Ioo.mem_nhds ⟨by linarith, hbIoo.1⟩
  have hReIoo : ∀ᶠ w : WeightedPlaneAndMonicCoefficients k D × ℂ × ℂ in 𝓝 (u₀, z₀), w.2.1.re ∈ Ioo (z₀.1.re - δ) b :=
    ((Complex.continuous_re.comp (continuous_fst.comp continuous_snd)).tendsto (u₀, z₀)).eventually hI
  filter_upwards [hb, hReIoo, (continuous_fst.tendsto (u₀, z₀)).eventually hreg] with w hw hW10 hRegular21 hwc v hvx
  obtain ⟨b', ⟨hadm, hM⟩, hb'⟩ := ((hw hwc v hvx).and (Ioo_mem_nhdsGT hW10.2)).exists
  have hMEqOne : S.M w.1 b' b w.2.1.im = 1 := monodromy_eq_one_of_regular_strip hc hk S w.1 b' b _ hadm fun x hx t => hRegular21 ⟨x, t⟩ (by
    show |x - z₀.1.re| ≤ δ
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hb'.1, hW10.1, hbIoo.2])
  rw [hMEqOne] at hM
  simpa using hM

theorem sheet_stability_holds : SimplePointLabelEqualityStep := by
  intro hInputs hCurveInput3 k d n Q u₀ L a β hAdmissible73
  have hk := Q.pos
  have hSepEq : ∀ i i', ∀ᶠ x in 𝓝 u₀, (u₀.1.F (u₀.2 i).1).Separable → u₀.2 i = u₀.2 i' →
      x.2 i ∈ x.1.separableRootLocus univ → x.2 i' ∈ x.1.separableRootLocus univ → ∀ v v', IsRightLimitSheet Q.S x.1 (x.2 i) v →
        IsRightLimitSheet Q.S x.1 (x.2 i') v' → v = v' := by
    intro i i'
    by_cases hs : (u₀.1.F (u₀.2 i).1).Separable
    swap
    · exact Eventually.of_forall fun _ h => absurd h hs
    by_cases he : u₀.2 i = u₀.2 i'
    swap
    · exact Eventually.of_forall fun _ _ h => absurd h he
    have hci : Continuous fun x : MarkedPlanePresentation k (d + 2) n => (x.1, x.2 i) := by fun_prop
    have hContPair : Continuous fun x : MarkedPlanePresentation k (d + 2) n => (x.1, x.2 i') := by fun_prop
    by_cases hr : (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2
    · obtain ⟨t, ht, hβ⟩ := hAdmissible73.2 i
      obtain ⟨δ, hδ, hDelta⟩ := exists_separable_strip_nbhd hAdmissible73.1 ht (hβ ▸ hs)
      rw [← hβ] at hDelta
      obtain ⟨v₀, hv₀⟩ := eventually_limit_sheet_unique hCurveInput3 hInputs.hInfinityStep hk Q.S u₀.1 (u₀.2 i)
        ⟨mem_univ _, hs, hr⟩ δ hδ (eventually_separable_on_strip hInputs.hCellsAtInfinity hk u₀.1 _ δ hDelta)
      have hTendsPair : Tendsto (fun x : MarkedPlanePresentation k (d + 2) n => (x.1, x.2 i')) (𝓝 u₀) (𝓝 (u₀.1, u₀.2 i)) := by
        rw [he]
        exact hContPair.tendsto u₀
      filter_upwards [(hci.tendsto u₀).eventually hv₀, hTendsPair.eventually hv₀] with x hx hx' _ _ hc hc' v v' hWitness hv'
      rw [hx hc v hWitness, hx' hc' v' hv']
    · have hcont : Continuous fun x : MarkedPlanePresentation k (d + 2) n => (x.1.F (x.2 i).1).eval (x.2 i).2 :=
        continuous_eval_family.comp hci
      filter_upwards [(isOpen_ne_fun hcont continuous_const).mem_nhds hr] with x hx _ _ hc
      exact absurd hc.2.2 hx
  obtain ⟨O, hO, hOSpec⟩ := (eventually_all.2 fun i => eventually_all.2 fun i' => hSepEq i i').exists_mem
  refine ⟨O, hO, fun u hu i i' hs he => ?_⟩
  obtain ⟨v, hWitness, hε⟩ := (Q.point u i).2
  obtain ⟨v', hv', hε'⟩ := (Q.point u i').2
  rw [hε, hε', hOSpec u.1 hu i i' hs he (u.2.2.1 i) (u.2.2.1 i') v v' hWitness hv']

end ArithmeticCore.MilnorWood2.StepBounds.PairedEmbedding
