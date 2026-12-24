/- Reading edition
Counts connected components over punctured discs by proving that disjoint parametrized
root images form a relatively open cover by connected sets.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2.RootMonodromy

private theorem component_count_of_disjoint_charts {ι : Type} [Fintype ι] (S : Set (ℂ × ℂ)) (D : ι → Set ℂ)
    (g : ι → ℂ → ℂ × ℂ) (hD : ∀ i, IsConnected (D i)) (hg : ∀ i, ContinuousOn (g i) (D i))
    (hmaps : ∀ i, MapsTo (g i) (D i) S) (hsurj : ∀ z ∈ S, ∃ i, z ∈ g i '' D i)
    (hdisj : ∀ i j, ∀ z ∈ g i '' D i, z ∈ g j '' D j → i = j)
    (hopen : ∀ i, ∀ z ∈ g i '' D i, ∃ M ∈ 𝓝 z, S ∩ M ⊆ g i '' D i) :
    Nat.card (ConnectedComponents S) = Fintype.card ι := by
  classical
  set A : ι → Set S := fun i => Subtype.val ⁻¹' (g i '' D i) with hA
  have hImageEq : ∀ i, Subtype.val '' A i = g i '' D i := fun i => by
    rw [hA, Subtype.image_preimage_coe]
    exact inter_eq_right.2 ((hmaps i).image_subset)
  have hPreconnected : ∀ i, IsPreconnected (A i) := fun i => by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, hImageEq]
    exact (hD i).isPreconnected.image _ (hg i)
  have hAopen : ∀ i, IsOpen (A i) := fun i => by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨M, hM, hMSub⟩ := hopen i z hz
    rw [mem_nhds_subtype]
    exact ⟨M, hM, fun w hw => hMSub ⟨w.2, hw⟩⟩
  have hcover : ∀ z : S, ∃ i, z ∈ A i := fun z => hsurj z z.2
  have hClosed : ∀ i, IsClosed (A i) := fun i => by
    have hcompl : (A i)ᶜ = ⋃ j ∈ ({i}ᶜ : Set ι), A j := by
      ext z
      simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop]
      constructor
      · intro hz
        obtain ⟨j, hj⟩ := hcover z
        exact ⟨j, fun h => hz (h ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hz
        exact hji (hdisj j i z hj hz)
    rw [← isOpen_compl_iff, hcompl]
    exact isOpen_biUnion fun j _ => hAopen j
  have hNonzero : ∀ i, (A i).Nonempty := fun i => by
    obtain ⟨s, hs⟩ := (hD i).nonempty
    exact ⟨⟨g i s, hmaps i hs⟩, mem_image_of_mem _ hs⟩
  choose a ha using hNonzero
  let φ : ι → ConnectedComponents S := fun i => ConnectedComponents.mk (a i)
  have hbij : Function.Bijective φ := by
    constructor
    · intro i j hij
      have hcc := ConnectedComponents.coe_eq_coe.1 hij
      have h1 : a j ∈ connectedComponent (a i) := hcc ▸ mem_connectedComponent
      exact hdisj i j _ ((IsClopen.connectedComponent_subset ⟨hClosed i, hAopen i⟩ (ha i)) h1) (ha j)
    · intro c
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨i, hi⟩ := hcover z
      exact ⟨i, ConnectedComponents.coe_eq_coe.2
        (connectedComponent_eq ((hPreconnected i).subset_connectedComponent (ha i) hi))⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card]

private theorem root_projection_locally_injective (hP : RootCoveringProps) {k d : ℕ} (hk : 0 < k) (u : WeightedPlaneAndMonicCoefficients k d) {z : ℂ × ℂ}
    (hsep : (u.F z.1).Separable) (hRoot5 : (u.F z.1).IsRoot z.2) :
    ∃ M ∈ 𝓝 z, ∀ w ∈ M, ∀ w' ∈ M, w.1 = w'.1 → (u.F w.1).IsRoot w.2 → (u.F w'.1).IsRoot w'.2 → w = w' := by
  obtain ⟨hcov, -, -⟩ := hP k d hk
  let E := {z : (WeightedPlaneAndMonicCoefficients k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2}
  let z0 : E := ⟨((u, z.1), z.2), hRoot5⟩
  obtain ⟨e, he, hfe⟩ := hcov.isLocalHomeomorphOn z0 hsep
  obtain ⟨V, hV, hImage⟩ := isOpen_induced_iff.1 e.open_source
  let ι : ℂ × ℂ → (WeightedPlaneAndMonicCoefficients k d × ℂ) × ℂ := fun w => ((u, w.1), w.2)
  have hι : Continuous ι := by fun_prop
  have hzMem : ι z ∈ V := by
    have : z0 ∈ Subtype.val ⁻¹' V := hImage ▸ he
    exact this
  refine ⟨ι ⁻¹' V, hι.continuousAt.preimage_mem_nhds (hV.mem_nhds hzMem), ?_⟩
  intro w hw w' hw' h1 hr hr'
  have hw0 : (⟨ι w, hr⟩ : E) ∈ e.source := by rw [← hImage]; exact hw
  have hSource : (⟨ι w', hr'⟩ : E) ∈ e.source := by rw [← hImage]; exact hw'
  have heq := e.injOn hw0 hSource (by rw [← hfe]; simp [ι, h1])
  exact Prod.ext h1 (congrArg (fun x : E => x.1.2) heq)

private theorem isConnected_punctured_root_disc {e : ℕ} {ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) : IsConnected (puncturedRootDisc e ρ) := by
  have hDiscEq : puncturedRootDisc e ρ = Complex.exp '' {z : ℂ | z.re < Real.log ρ / e} := by
    ext s
    constructor
    · rintro ⟨hs, hsLog⟩
      refine ⟨Complex.log s, ?_, Complex.exp_log hs⟩
      have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs
      show (Complex.log s).re < _
      rw [Complex.log_re]
      rw [lt_div_iff₀ (by exact_mod_cast he), mul_comm, ← Real.log_pow]
      exact Real.log_lt_log (pow_pos hpos e) hsLog
    · rintro ⟨z, hz, rfl⟩
      refine ⟨Complex.exp_ne_zero z, ?_⟩
      rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.lt_log_iff_exp_lt hρ]
      have := (lt_div_iff₀ (by exact_mod_cast he : (0 : ℝ) < e)).1 hz
      linarith
  rw [hDiscEq]
  exact ((convex_halfSpace_re_lt _).isConnected ⟨((Real.log ρ / e - 1 : ℝ) : ℂ), by simp⟩).image _
    Complex.continuous_exp.continuousOn

private theorem isOpen_punctured_root_disc (e : ℕ) (ρ : ℝ) : IsOpen (puncturedRootDisc e ρ) := by
  show IsOpen ({s : ℂ | s ≠ 0} ∩ {s : ℂ | ‖s‖ ^ e < ρ})
  exact isOpen_ne.inter (isOpen_lt (by fun_prop) continuous_const)

private theorem nhds_le_map_add_pow (b : ℂ) {e : ℕ} {s : ℂ} (he : 0 < e) (hs : s ≠ 0) :
    𝓝 (b + s ^ e) ≤ map (fun t => b + t ^ e) (𝓝 s) := by
  have h := (hasStrictDerivAt_pow e s).const_add b
  exact (h.map_nhds_eq (mul_ne_zero (Nat.cast_ne_zero.2 he.ne') (pow_ne_zero _ hs))).ge

private theorem add_pow_mem_punctured_ball (b : ℂ) {e : ℕ} {ρ : ℝ} {s : ℂ} (hs : s ∈ puncturedRootDisc e ρ) : b + s ^ e ∈ ball b ρ \ {b} := by
  refine ⟨?_, fun h => pow_ne_zero e hs.1 ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_pow]
    exact hs.2
  · simpa using h

private theorem component_count_of_root_charts (hP : RootCoveringProps) {k d : ℕ} (hk : 0 < k) (u : WeightedPlaneAndMonicCoefficients k d) (b : ℂ) {ρ : ℝ}
    {ι : Type} [Fintype ι] (e : ι → ℕ) (Y : ι → ℂ → ℂ) (he : ∀ i, 0 < e i) (hρ : 0 < ρ)
    (hsep : ∀ T ∈ ball b ρ \ {b}, (u.F T).Separable) (hY : ∀ i, ContinuousOn (Y i) (puncturedRootDisc (e i) ρ))
    (hRoot5 : ∀ i, ∀ s ∈ puncturedRootDisc (e i) ρ, (u.F (b + s ^ e i)).IsRoot (Y i s))
    (hsurj : ∀ T ∈ ball b ρ \ {b}, ∀ y, (u.F T).IsRoot y →
      ∃ i, ∃ s ∈ puncturedRootDisc (e i) ρ, b + s ^ e i = T ∧ Y i s = y)
    (hinj : ∀ i j, ∀ s ∈ puncturedRootDisc (e i) ρ, ∀ t ∈ puncturedRootDisc (e j) ρ, b + s ^ e i = b + t ^ e j → Y i s = Y j t →
      i = j) :
    Nat.card (ConnectedComponents (u.separableRootLocus (ball b ρ \ {b}))) = Fintype.card ι := by
  have hT : ∀ i, ∀ s ∈ puncturedRootDisc (e i) ρ, b + s ^ e i ∈ ball b ρ \ {b} := fun i s hs => add_pow_mem_punctured_ball b hs
  let g : ι → ℂ → ℂ × ℂ := fun i s => (b + s ^ e i, Y i s)
  have hmaps : ∀ i, MapsTo (g i) (puncturedRootDisc (e i) ρ) (u.separableRootLocus (ball b ρ \ {b})) := fun i s hs =>
    ⟨hT i s hs, hsep _ (hT i s hs), hRoot5 i s hs⟩
  refine component_count_of_disjoint_charts _ (fun i => puncturedRootDisc (e i) ρ) g
    (fun i => isConnected_punctured_root_disc (he i) hρ)
    (fun i => (continuousOn_const.add (continuous_pow _).continuousOn).prodMk (hY i)) hmaps ?_ ?_ ?_
  · rintro ⟨T, y⟩ ⟨hMemBall9, -, hy⟩
    obtain ⟨i, s, hs, rfl, rfl⟩ := hsurj T hMemBall9 y hy
    exact ⟨i, s, hs, rfl⟩
  · rintro i j z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    exact (hinj j i t ht s hs (congrArg Prod.fst hst) (congrArg Prod.snd hst)).symm
  · rintro i z ⟨s, hs, rfl⟩
    obtain ⟨-, hMapMem9, hMapCond2⟩ := hmaps i hs
    obtain ⟨M0, hM0Mem, hMEstimate4⟩ := root_projection_locally_injective hP hk u hMapMem9 hMapCond2
    have hgCont : ContinuousAt (g i) s :=
      ((continuousOn_const.add (continuous_pow _).continuousOn).prodMk (hY i)).continuousAt
        ((isOpen_punctured_root_disc _ _).mem_nhds hs)
    have hW : puncturedRootDisc (e i) ρ ∩ g i ⁻¹' M0 ∈ 𝓝 s :=
      inter_mem ((isOpen_punctured_root_disc _ _).mem_nhds hs) (hgCont.preimage_mem_nhds hM0Mem)
    have hNhdsImage : (fun t => b + t ^ e i) '' (puncturedRootDisc (e i) ρ ∩ g i ⁻¹' M0) ∈ 𝓝 (b + s ^ e i) :=
      nhds_le_map_add_pow b (he i) hs.1 (image_mem_map hW)
    refine ⟨M0 ∩ Prod.fst ⁻¹' ((fun t => b + t ^ e i) '' (puncturedRootDisc (e i) ρ ∩ g i ⁻¹' M0)),
      inter_mem hM0Mem (continuous_fst.continuousAt.preimage_mem_nhds hNhdsImage), ?_⟩
    rintro w ⟨⟨-, -, hw⟩, hwPre, ⟨t, ⟨ht, htPre⟩, hwt⟩⟩
    refine ⟨t, ht, (hMEstimate4 _ htPre w hwPre hwt (hmaps i ht).2.2 hw)⟩

theorem branch_count_of_local_parametrizations : BoundaryPropagationStep := by
  intro hL hP k d u X _ C f l β e σ r hk hC hE hf hbij b
  have hr : 0 < r := hE.1
  obtain ⟨hmonic, hfin, -, -, -⟩ := (hP k d hk).2.2 u
  have hFiberMem : ∀ x T, x ∈ C.Ω → C.p x 0 = T → x ∈ C.stableLead (fun _ => T) := fun x T hx hT =>
    ⟨hx, funext fun j => by rw [Fin.fin_one_eq_zero j]; exact hT⟩
  have hRootIff : ∀ T y, (u.F T).IsRoot y ↔ y ∈ (u.F T).rootSet ℂ := fun T y => by
    simp [mem_rootSet, (hmonic T).1.ne_zero, IsRoot.def]
  have hBadFinite : ({T | ¬(u.F T).Separable} ∪ {T | ¬BijOn f (C.stableLead fun _ => T) ((u.F T).rootSet ℂ)}).Finite :=
    hfin.union (Filter.eventually_cofinite.1 hbij)
  have hDiscSubsing : ({c | MvPolynomial.eval (fun _ => c) C.Δ = 0} ∩ ball b r).Subsingleton := by
    rintro c ⟨hc, hcb⟩ c' ⟨hc', hcBall⟩
    by_contra hNonzero
    have h2 := (hE.2.1 c hc).2 c' hc' (fun h => hNonzero h.symm)
    rw [mem_ball, dist_eq_norm] at hcb hcBall
    have h3 : ‖c' - c‖ ≤ ‖c' - b‖ + ‖c - b‖ := by
      rw [show c' - c = (c' - b) - (c - b) by ring]
      exact norm_sub_le _ _
    linarith
  set K := (({T | ¬(u.F T).Separable} ∪ {T | ¬BijOn f (C.stableLead fun _ => T) ((u.F T).rootSet ℂ)}) ∪
    ({c | MvPolynomial.eval (fun _ => c) C.Δ = 0} ∩ ball b r)) \ {b}
  have hKf : K.Finite := Set.Finite.subset (hBadFinite.union hDiscSubsing.finite) sdiff_subset
  obtain ⟨ε, hε, hBallDisj⟩ := Metric.isOpen_iff.1 hKf.isClosed.isOpen_compl b (fun h => h.2 rfl)
  have hMinPos : 0 < min ε r := lt_min hε hr
  have hGood : ∀ T ∈ ball b (min ε r) \ {b}, (u.F T).Separable ∧
      BijOn f (C.stableLead fun _ => T) ((u.F T).rootSet ℂ) ∧ MvPolynomial.eval (fun _ => T) C.Δ ≠ 0 := by
    rintro T ⟨hMemBall9, hTNe⟩
    have hTK : T ∉ K := hBallDisj (ball_subset_ball (min_le_left _ _) hMemBall9)
    have hMemBall8 : T ∈ ball b r := ball_subset_ball (min_le_right _ _) hMemBall9
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      exact hTK ⟨Or.inl (Or.inl h), hTNe⟩
    · by_contra h
      exact hTK ⟨Or.inl (Or.inr h), hTNe⟩
    · intro h
      exact hTK ⟨Or.inr ⟨h, hMemBall8⟩, hTNe⟩
  unfold WeightedPlaneAndMonicCoefficients.HasLocalBranchCount
  split_ifs with hb
  · filter_upwards [Ioo_mem_nhdsGT hMinPos] with r' hr'
    have hrLt : r' < r := lt_of_lt_of_le hr'.2 (min_le_right _ _)
    have hsub : ∀ T ∈ ball b r' \ {b}, T ∈ ball b (min ε r) \ {b} := fun T hT =>
      ⟨ball_subset_ball hr'.2.le hT.1, hT.2⟩
    have hdisc : ∀ i : Fin l, puncturedRootDisc (e i) r' ⊆ puncturedRootDisc (e i) r := fun i s hs => ⟨hs.1, hs.2.trans hrLt⟩
    have hDiscMap : ∀ i : Fin l, β i = some b → ∀ s ∈ puncturedRootDisc (e i) r,
        σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = b + s ^ e i := fun i hi s hs => by
      have h := (hE.2.2.1 i).2.2.2 s hs
      rw [hi] at h
      exact h
    rw [← Fintype.card_subtype]
    refine component_count_of_root_charts hP hk u b (ι := {i // β i = some b}) (fun i => e i.1)
      (fun i s => f (σ i.1 s)) (fun i => (hE.2.2.1 i.1).1) hr'.1 (fun T hT => (hGood T (hsub T hT)).1)
      ?_ ?_ ?_ ?_
    · intro i
      exact hf.comp ((hE.2.2.1 i.1).2.2.1.mono (hdisc i.1))
        (fun s hs => ((hE.2.2.1 i.1).2.2.2 s (hdisc i.1 hs)).1)
    · rintro ⟨i, hi⟩ s hs
      obtain ⟨hx, hpx⟩ := hDiscMap i hi s (hdisc i hs)
      exact (hRootIff _ _).2 ((hGood _ (hsub _ (add_pow_mem_punctured_ball b hs))).2.1.mapsTo (hFiberMem _ _ hx hpx))
    · intro T hT y hy
      obtain ⟨x, hx, rfl⟩ := (hGood T (hsub T hT)).2.1.surjOn ((hRootIff _ _).1 hy)
      have hpx : C.p x 0 = T := by rw [show C.p x = fun _ => T from hx.2]
      have hMemBall8 : ‖T - b‖ < r := by rw [← dist_eq_norm]; exact lt_trans hT.1 hrLt
      obtain ⟨⟨i, s⟩, ⟨hs, hσ⟩, -⟩ := hE.2.2.2 x hx.1 (Or.inr ⟨b, hb, by rw [hpx]; exact hMemBall8⟩)
      have hpi := ((hE.2.2.1 i).2.2.2 s hs).2
      rw [hσ, hpx] at hpi
      have hβ : β i = some b := by
        cases hSome4 : β i with
        | none =>
          exfalso
          rw [hSome4] at hpi
          simp only [puiseuxCoord, Option.elim] at hpi
          have hsn : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
          have h1 : r⁻¹ < ‖T‖ := by
            rw [hpi, norm_inv, norm_pow]
            exact (inv_lt_inv₀ hr hsn).2 hs.2
          have h2 := (hE.2.1 b hb).1
          have h3 : ‖T‖ ≤ ‖b‖ + ‖T - b‖ := by
            calc ‖T‖ = ‖b + (T - b)‖ := by rw [add_sub_cancel]
              _ ≤ _ := norm_add_le _ _
          linarith
        | some b' =>
          by_contra hNonzero
          have hbNe : b' ≠ b := fun h => hNonzero (h ▸ rfl)
          have h2 := (hE.2.1 b hb).2 b' ((hE.2.2.1 i).2.1 b' hSome4) hbNe
          rw [hSome4] at hpi
          simp only [puiseuxCoord, Option.elim] at hpi
          have h3 : ‖T - b'‖ < r := by
            rw [hpi, add_sub_cancel_left, norm_pow]
            exact hs.2
          have h4 : ‖b' - b‖ ≤ ‖T - b‖ + ‖T - b'‖ := by
            rw [show b' - b = (T - b) - (T - b') by ring]
            exact norm_sub_le _ _
          linarith
      rw [hβ] at hpi
      simp only [puiseuxCoord, Option.elim] at hpi
      refine ⟨⟨i, hβ⟩, s, ⟨hs.1, ?_⟩, hpi.symm, by simp [hσ]⟩
      have h := hT.1
      rw [mem_ball, dist_eq_norm, hpi, add_sub_cancel_left, norm_pow] at h
      exact h
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ s hs t ht hst hJoinProperty
      obtain ⟨hx, hpx⟩ := hDiscMap i hi s (hdisc i hs)
      obtain ⟨hx', hpEq2⟩ := hDiscMap j hj t (hdisc j ht)
      have hT := add_pow_mem_punctured_ball b hs
      have hxx := (hGood _ (hsub _ hT)).2.1.injOn (hFiberMem _ _ hx hpx) (hFiberMem _ _ hx' (hpEq2.trans hst.symm)) hJoinProperty
      have hMemBall8 : ‖C.p (σ i s) 0 - b‖ < r := by
        rw [hpx, add_sub_cancel_left, norm_pow]
        exact hs.2.trans hrLt
      obtain ⟨z, -, huniq⟩ := hE.2.2.2 (σ i s) hx (Or.inr ⟨b, hb, hMemBall8⟩)
      have h1 := huniq (i, s) ⟨hdisc i hs, rfl⟩
      have h2 := huniq (j, t) ⟨hdisc j ht, hxx.symm⟩
      exact Subtype.ext (congrArg Prod.fst (h2.trans h1.symm)).symm
  · obtain ⟨-, -, hFirstProp, -⟩ := hL.hAddition3 1 X C hC
    set O : Set (Fin 1 → ℂ) := (fun ξ => ξ 0) ⁻¹' ball b (min ε r)
    have hOOpen : IsOpen O := isOpen_ball.preimage (continuous_apply 0)
    have hOConvex : Convex ℝ O := (convex_ball b (min ε r)).is_linear_preimage
      (f := fun ξ : Fin 1 → ℂ => ξ 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have hDeltaNeZero4 : ∀ ξ ∈ O, MvPolynomial.eval ξ C.Δ ≠ 0 := by
      intro ξ hξ
      rw [show ξ = fun _ => ξ 0 from funext fun j => by rw [Fin.fin_one_eq_zero j]]
      by_cases h : ξ 0 = b
      · rw [h]
        exact hb
      · exact (hGood _ ⟨hξ, h⟩).2.2
    obtain ⟨τ, hτ, hTauEval2⟩ := hFirstProp O hOOpen hOConvex hDeltaNeZero4
    have hMidMem : b + ((min ε r / 2 : ℝ) : ℂ) ∈ ball b (min ε r) \ {b} := by
      refine ⟨?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      · rw [mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero] at h
        linarith
    have hWeightK : C.indexWeight = k := by
      have hcomp := (hGood _ hMidMem).2.1.comp (hTauEval2 _ (show (fun _ : Fin 1 => _) ∈ O from hMidMem.1))
      have h := Nat.card_congr (Set.BijOn.equiv _ hcomp)
      rw [Nat.card_univ, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card] at h
      rw [h, card_rootSet_eq_natDegree (hGood _ hMidMem).1 (IsAlgClosed.splits _), (hmonic _).2]
    filter_upwards [Ioo_mem_nhdsGT hMinPos] with r' hr'
    have hsub : ∀ T ∈ ball b r' \ {b}, T ∈ ball b (min ε r) \ {b} := fun T hT =>
      ⟨ball_subset_ball hr'.2.le hT.1, hT.2⟩
    have hDiscO : ∀ s ∈ puncturedRootDisc 1 r', (fun _ : Fin 1 => b + s ^ 1) ∈ O := fun s hs =>
      (hsub _ (add_pow_mem_punctured_ball b hs)).1
    refine (component_count_of_root_charts hP hk u b (fun _ => 1) (fun i s => f (τ i fun _ => b + s ^ 1))
      (fun _ => one_pos) hr'.1 (fun T hT => (hGood T (hsub T hT)).1) ?_ ?_ ?_ ?_).trans
      (by rw [Fintype.card_fin, hWeightK])
    · intro i
      exact hf.comp ((hτ i).2.1.comp (by fun_prop : Continuous fun s : ℂ => fun _ : Fin 1 => b + s ^ 1).continuousOn
        hDiscO) (fun s hs => ((hτ i).2.2 _ (hDiscO s hs)).1)
    · intro i s hs
      obtain ⟨hx, hpx⟩ := (hτ i).2.2 _ (hDiscO s hs)
      exact (hRootIff _ _).2 ((hGood _ (hsub _ (add_pow_mem_punctured_ball b hs))).2.1.mapsTo ⟨hx, hpx⟩)
    · intro T hT y hy
      obtain ⟨x, hx, rfl⟩ := (hGood T (hsub T hT)).2.1.surjOn ((hRootIff _ _).1 hy)
      obtain ⟨i, -, rfl⟩ := (hTauEval2 _ (show (fun _ : Fin 1 => T) ∈ O from (hsub T hT).1)).surjOn hx
      have hs : T - b ∈ puncturedRootDisc 1 r' := ⟨sub_ne_zero.2 hT.2, by rw [pow_one, ← dist_eq_norm]; exact hT.1⟩
      refine ⟨i, T - b, hs, by ring, ?_⟩
      show f (τ i fun _ => b + (T - b) ^ 1) = f (τ i fun _ => T)
      rw [pow_one, add_sub_cancel]
    · intro i j s hs t ht hst hJoinProperty
      have hξ := hDiscO s hs
      have hFunEq : (fun _ : Fin 1 => b + t ^ 1) = fun _ => b + s ^ 1 := funext fun _ => hst.symm
      change f (τ i fun _ => b + s ^ 1) = f (τ j fun _ => b + t ^ 1) at hJoinProperty
      rw [hFunEq] at hJoinProperty
      obtain ⟨hx, hpx⟩ := (hτ i).2.2 _ hξ
      obtain ⟨hx', hpEq2⟩ := (hτ j).2.2 _ hξ
      have hxx := (hGood _ (hsub _ (add_pow_mem_punctured_ball b hs))).2.1.injOn ⟨hx, hpx⟩ ⟨hx', hpEq2⟩ hJoinProperty
      exact (hTauEval2 _ hξ).injOn (mem_univ i) (mem_univ j) hxx

end ArithmeticCore.MilnorWood2.RootMonodromy
