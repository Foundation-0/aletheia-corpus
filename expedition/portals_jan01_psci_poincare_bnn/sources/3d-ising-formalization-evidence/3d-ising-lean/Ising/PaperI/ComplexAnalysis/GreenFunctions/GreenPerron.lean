import Ising.PaperI.ComplexAnalysis.GreenFunctions.GreenSubh

/-!
# Stage G4b: Perron's lemma on a Riemann surface (locked statement)

The upper envelope of a Perron family is harmonic (the core of the existence of "the positive
Dirichlet Green function", `manuscript/ising_obstructions_combined.tex` l.2433, l.2445).

Route (as implemented). Fix `x ∈ U` and an admissible disc `(x, r)`
(`combRS_greenPerron_admDisc`). Let `g` be the envelope. Choose `a_k ∈ 𝓕` with
`a_k(x) > g(x) - 1/(k+1)`, replace `a_k` by the running maximum `F_k`
(`combRS_greenPerron_runMax`) and then by its Poisson modification `V_k` on the disc. Read in the
chart at `x`, `V_k` is the Poisson integral of `F_k` on the circle, hence harmonic on the disc
(`combRS_poisson_harmonic`; no change of chart is needed); it increases in `k`
(`combRS_poissonMod_mono`), dominates `F_k` (`combRS_poissonMod_spec`) and lies below `g`.
Harnack's principle (`combRS_harnack_monotone`) gives a harmonic limit `V ≤ g` on the disc with
`V(x) = g(x)` (`combRS_greenPerron_limit`). For a point `y` of the disc choose `b_k ∈ 𝓕` with
`b_k(y) → g(y)` and run the same construction with the running maximum of `max (F_k, b_k)`: the
new limit `W ≥ V` is harmonic, `W ≤ g`, so `V - W ≤ 0` vanishes at `x`, hence on the whole disc
by the strong maximum principle (`combRS_greenPerron_eq_zero_of_le`, from
`combRS_harmonic_eventually_eq_of_isLocalMax` and connectedness of the disc); so
`g(y) ≤ W(y) = V(y)`, and `g = V` on the disc. Harmonicity at `x` follows
(`combRS_greenPerron_core`; the locked statement supplies `v ≤ poissonMod v` from
`combRS_poissonMod_spec`).
-/

open Filter Topology Metric
open scoped Manifold ContDiff

namespace Ising3D

noncomputable section

/-- A real number that exceeds `a - 1/(k+1)` for every `k` is at least `a`. -/
theorem combRS_greenPerron_le_of_approx {a b : ℝ} (h : ∀ k : ℕ, a - 1 / ((k : ℝ) + 1) < b) :
    a ≤ b := by
  have hlim : Tendsto (fun k : ℕ ↦ a - 1 / ((k : ℝ) + 1)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact le_of_tendsto' hlim fun k ↦ (h k).le

/-- **Running maximum.** In a family closed under pointwise maximum, every sequence of members
is dominated by an increasing sequence of members (`F k = max (f 0, …, f k)`). -/
theorem combRS_greenPerron_runMax {T : Type} {𝓕 : Set (T → ℝ)}
    (hmax : ∀ v ∈ 𝓕, ∀ w ∈ 𝓕, (fun q ↦ max (v q) (w q)) ∈ 𝓕)
    (f : ℕ → T → ℝ) (hf : ∀ k, f k ∈ 𝓕) :
    ∃ F : ℕ → T → ℝ, (∀ k, F k ∈ 𝓕) ∧ (∀ k y, F k y ≤ F (k + 1) y) ∧
      ∀ k y, f k y ≤ F k y := by
  let F : ℕ → T → ℝ := fun k ↦ Nat.rec (f 0) (fun k Fk y ↦ max (Fk y) (f (k + 1) y)) k
  refine ⟨F, fun k ↦ ?_, fun k y ↦ le_max_left _ _, fun k y ↦ ?_⟩
  · induction k with
    | zero => exact hf 0
    | succ k ih => exact hmax _ ih _ (hf (k + 1))
  · cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _

/-- **Strong maximum principle on a disc.** A function harmonic on `ball c r`, nonpositive there
and vanishing at one point of the ball, vanishes on the whole ball. -/
theorem combRS_greenPerron_eq_zero_of_le {h : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (hh : InnerProductSpace.HarmonicOnNhd h (ball c r)) (hle : ∀ z ∈ ball c r, h z ≤ 0)
    {z₁ : ℂ} (hz₁ : z₁ ∈ ball c r) (h0 : h z₁ = 0) : ∀ z ∈ ball c r, h z = 0 := by
  have key : ∀ z ∈ ball c r, h z = 0 → ∀ᶠ w in 𝓝 z, h w = 0 := by
    intro z hz hz0
    have hloc : IsLocalMax h z := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [hz0]
      exact hle w hw
    filter_upwards [combRS_harmonic_eventually_eq_of_isLocalMax (hh z hz) hloc] with w hw
    rw [hw, hz0]
  have hsub : ball c r ⊆ {z | ∀ᶠ w in 𝓝 z, h w = 0} := by
    refine (convex_ball c r).isPreconnected.subset_left_of_subset_union
      isOpen_setOfPred_eventually_nhds
      (hh.continuousOn.isOpen_inter_preimage isOpen_ball (isOpen_Iio (a := (0 : ℝ)))) ?_ ?_
      ⟨z₁, hz₁, key z₁ hz₁ h0⟩
    · rw [Set.disjoint_left]
      rintro z hz ⟨-, hz'⟩
      have hz0 : h z = 0 := hz.self_of_nhds
      simp only [Set.mem_preimage, Set.mem_Iio, hz0, lt_irrefl] at hz'
    · intro z hz
      rcases (hle z hz).lt_or_eq with hlt | heq
      · exact Or.inr ⟨hz, hlt⟩
      · exact Or.inl (key z hz heq)
  exact fun z hz ↦ (hsub hz).self_of_nhds

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S]

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- Every point of an open set `U` is the centre of an admissible disc for `U`. -/
theorem combRS_greenPerron_admDisc {U : Set S} (hU : IsOpen U) {x : S} (hx : x ∈ U) :
    ∃ r : ℝ, combRS_AdmDisc U x r := by
  set e := chartAt ℂ x
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
  have hmem : e x ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨e.map_source hxs, by simpa [Set.mem_preimage, e.left_inv hxs] using hx⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ hmem
  have hcl : closedBall (e x) (ε / 2) ⊆ ball (e x) ε := closedBall_subset_ball (half_lt_self hε)
  refine ⟨ε / 2, hx, half_pos hε, fun z hz ↦ (hball (hcl hz)).1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hball (hcl hz)).2

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- **Poisson modifications of an increasing sequence (Harnack's principle).** Let `f k` be an
increasing sequence in a family `𝓕` of continuous functions on `U`, closed under the Poisson
modification on the admissible disc `(x, r)`, bounded above at the points of `U`, and such that
every member lies below its Poisson modification on `U`. The Poisson modifications of `f k`,
read in the chart at `x`, increase on the disc to a harmonic function `V`, which dominates every
`f k` and is dominated by the upper envelope of `𝓕`. -/
theorem combRS_greenPerron_limit {U : Set S} {𝓕 : Set (S → ℝ)}
    (hsub : ∀ v ∈ 𝓕, combRS_SubharmonicOn v U) {x : S} {r : ℝ} (hd : combRS_AdmDisc U x r)
    (hmod : ∀ v ∈ 𝓕, combRS_poissonMod v x r ∈ 𝓕)
    (hup : ∀ v ∈ 𝓕, ∀ y ∈ U, v y ≤ combRS_poissonMod v x r y)
    (hbdd : ∀ q ∈ U, BddAbove ((fun v ↦ v q) '' 𝓕)) {f : ℕ → S → ℝ} (hf : ∀ k, f k ∈ 𝓕)
    (hmono : ∀ k y, f k y ≤ f (k + 1) y) :
    ∃ V : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd V (ball (chartAt ℂ x x) r) ∧
      ∀ z ∈ ball (chartAt ℂ x x) r,
        Tendsto (fun k ↦ combRS_poissonMod (f k) x r ((chartAt ℂ x).symm z)) atTop
          (𝓝 (V z)) ∧
        (∀ k, f k ((chartAt ℂ x).symm z) ≤ V z) ∧
        V z ≤ combRS_perronSup 𝓕 ((chartAt ℂ x).symm z) := by
  set e := chartAt ℂ x with he
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  have hr : 0 < r := hd.2.1
  have hU' : ∀ z ∈ ball (e x) r, e.symm z ∈ U := fun z hz ↦
    hd.2.2.2 ⟨z, ball_subset_closedBall hz, rfl⟩
  have htgt : ∀ z ∈ ball (e x) r, z ∈ e.target := fun z hz ↦ hd.2.2.1 (ball_subset_closedBall hz)
  set u : ℕ → ℂ → ℝ := fun k z ↦ combRS_poissonMod (f k) x r (e.symm z) with hu
  have hharm : ∀ k, InnerProductSpace.HarmonicOnNhd (u k) (ball (e x) r) := by
    intro k
    have hcont : ContinuousOn (f k ∘ e.symm) (sphere (e x) r) := by
      refine (hsub _ (hf k)).1.comp (e.continuousOn_symm.mono fun z hz ↦
        hd.2.2.1 (sphere_subset_closedBall hz)) fun z hz ↦
          hd.2.2.2 ⟨z, sphere_subset_closedBall hz, rfl⟩
    have hP := combRS_poisson_harmonic hr hcont
    intro z hz
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hP z hz)
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hwt := htgt w hw
    simp only [hu, combRS_poissonMod, ← he, e.right_inv hwt, e.map_target hwt, hw, and_self,
      ↓reduceIte]
  have hmono' : ∀ k, ∀ z ∈ ball (e x) r, u k z ≤ u (k + 1) z := fun k z hz ↦
    combRS_poissonMod_mono (hsub _ (hf k)) (hsub _ (hf (k + 1))) hd (fun y _ ↦ hmono k y) _
      (hU' z hz)
  have hle : ∀ k, ∀ z ∈ ball (e x) r, u k z ≤ combRS_perronSup 𝓕 (e.symm z) := fun k z hz ↦
    le_csSup (hbdd _ (hU' z hz)) ⟨_, hmod _ (hf k), rfl⟩
  have hC : ∀ k, u k (e x) ≤ combRS_perronSup 𝓕 x := fun k ↦ by
    have h1 := hle k (e x) (mem_ball_self hr)
    rwa [e.left_inv hxs] at h1
  obtain ⟨V, hV, hlim⟩ := combRS_harnack_monotone hharm hmono' ⟨_, hC⟩
  refine ⟨V, hV, fun z hz ↦ ⟨hlim z hz, fun k ↦ ?_,
    le_of_tendsto' (hlim z hz) fun k ↦ hle k z hz⟩⟩
  have hmon : Monotone fun k ↦ u k z := monotone_nat_of_le_succ fun k ↦ hmono' k z hz
  exact (hup _ (hf k) _ (hU' z hz)).trans (hmon.ge_of_tendsto (hlim z hz) k)

omit [T2Space S] [ConnectedSpace S] [IsManifold 𝓘(ℂ) ω S] in
/-- **Perron's lemma, core form.** Let `𝓕` be a nonempty family of continuous subharmonic
functions on the open set `U`, closed under pointwise maximum and under Poisson modification on
admissible discs, pointwise bounded above on `U`, and such that every member lies below each of
its Poisson modifications on `U`. Then the upper envelope of `𝓕` is harmonic on `U`. -/
theorem combRS_greenPerron_core {U : Set S} (hU : IsOpen U)
    {𝓕 : Set (S → ℝ)} (hne : 𝓕.Nonempty) (hsub : ∀ v ∈ 𝓕, combRS_SubharmonicOn v U)
    (hmax : ∀ v ∈ 𝓕, ∀ w ∈ 𝓕, (fun q ↦ max (v q) (w q)) ∈ 𝓕)
    (hmod : ∀ v ∈ 𝓕, ∀ q r, combRS_AdmDisc U q r → combRS_poissonMod v q r ∈ 𝓕)
    (hup : ∀ v ∈ 𝓕, ∀ q r, combRS_AdmDisc U q r → ∀ y ∈ U, v y ≤ combRS_poissonMod v q r y)
    (hbdd : ∀ q ∈ U, BddAbove ((fun v ↦ v q) '' 𝓕)) :
    ∀ q ∈ U, combRS_MHarmonicAt (combRS_perronSup 𝓕) q := by
  intro x hx
  obtain ⟨r, hd⟩ := combRS_greenPerron_admDisc hU hx
  have hr : 0 < r := hd.2.1
  set e := chartAt ℂ x with he
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  have hU' : ∀ z ∈ ball (e x) r, e.symm z ∈ U := fun z hz ↦
    hd.2.2.2 ⟨z, ball_subset_closedBall hz, rfl⟩
  have hx0 : e.symm (e x) = x := e.left_inv hxs
  have hc : e x ∈ ball (e x) r := mem_ball_self hr
  have hmod' : ∀ v ∈ 𝓕, combRS_poissonMod v x r ∈ 𝓕 := fun v hv ↦ hmod v hv x r hd
  have hup' : ∀ v ∈ 𝓕, ∀ y ∈ U, v y ≤ combRS_poissonMod v x r y := fun v hv ↦ hup v hv x r hd
  have happrox : ∀ y ∈ U, ∀ k : ℕ, ∃ v ∈ 𝓕,
      combRS_perronSup 𝓕 y - 1 / ((k : ℝ) + 1) < v y := by
    intro y _ k
    obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne.image fun v ↦ v y)
      (sub_lt_self (combRS_perronSup 𝓕 y) (Nat.one_div_pos_of_nat (n := k)))
    exact ⟨v, hv, hlt⟩
  choose a ha hax using happrox x hx
  obtain ⟨F, hF, hFmono, haF⟩ := combRS_greenPerron_runMax hmax a ha
  obtain ⟨V, hV, hVlim⟩ := combRS_greenPerron_limit hsub hd hmod' hup' hbdd hF hFmono
  have hVx : V (e x) = combRS_perronSup 𝓕 x := by
    obtain ⟨-, hlow, hup⟩ := hVlim _ hc
    rw [hx0] at hlow hup
    exact le_antisymm hup (combRS_greenPerron_le_of_approx fun k ↦
      (hax k).trans_le ((haF k x).trans (hlow k)))
  have hVeq : ∀ z ∈ ball (e x) r, V z = combRS_perronSup 𝓕 (e.symm z) := by
    intro z hz
    choose b hb hbz using happrox _ (hU' z hz)
    obtain ⟨G, hG, hGmono, hbG⟩ := combRS_greenPerron_runMax hmax
      (fun k y ↦ max (F k y) (b k y)) fun k ↦ hmax _ (hF k) _ (hb k)
    obtain ⟨W, hW, hWlim⟩ := combRS_greenPerron_limit hsub hd hmod' hup' hbdd hG hGmono
    have hVW : ∀ w ∈ ball (e x) r, V w ≤ W w := fun w hw ↦
      le_of_tendsto_of_tendsto' (hVlim w hw).1 (hWlim w hw).1 fun k ↦
        combRS_poissonMod_mono (hsub _ (hF k)) (hsub _ (hG k)) hd
          (fun y _ ↦ (le_max_left _ _).trans (hbG k y)) _ (hU' w hw)
    have hWx : W (e x) ≤ combRS_perronSup 𝓕 x := by
      have h1 := (hWlim _ hc).2.2
      rwa [hx0] at h1
    have h0 := combRS_greenPerron_eq_zero_of_le (hV.sub hW)
      (fun w hw ↦ sub_nonpos.2 (hVW w hw)) hc
      (le_antisymm (sub_nonpos.2 (hVW _ hc)) (by rw [Pi.sub_apply]; linarith)) z hz
    rw [Pi.sub_apply, sub_eq_zero] at h0
    refine le_antisymm (hVlim z hz).2.2 (combRS_greenPerron_le_of_approx fun k ↦ ?_)
    have h1 : b k (e.symm z) ≤ G k (e.symm z) := (le_max_right _ _).trans (hbG k _)
    have h2 := (hWlim z hz).2.1 k
    linarith [hbz k]
  have hev : (combRS_perronSup 𝓕 ∘ e.symm) =ᶠ[𝓝 (e x)] V := by
    filter_upwards [isOpen_ball.mem_nhds hc] with z hz
    exact (hVeq z hz).symm
  exact (InnerProductSpace.harmonicAt_congr_nhds hev).2 (hV _ hc)

/-- **Perron's lemma.** Let `𝓕` be a nonempty family of subharmonic functions on the open set
`U`, closed under pointwise maximum and under Poisson modification on admissible discs, and
pointwise bounded above on `U`. Then its upper envelope is harmonic on `U`. -/
theorem combRS_perron_mharmonic [NoncompactSpace S] {U : Set S} (hU : IsOpen U)
    {𝓕 : Set (S → ℝ)} (hne : 𝓕.Nonempty) (hsub : ∀ v ∈ 𝓕, combRS_SubharmonicOn v U)
    (hmax : ∀ v ∈ 𝓕, ∀ w ∈ 𝓕, (fun q ↦ max (v q) (w q)) ∈ 𝓕)
    (hmod : ∀ v ∈ 𝓕, ∀ q r, combRS_AdmDisc U q r → combRS_poissonMod v q r ∈ 𝓕)
    (hbdd : ∀ q ∈ U, BddAbove ((fun v ↦ v q) '' 𝓕)) :
    ∀ q ∈ U, combRS_MHarmonicAt (combRS_perronSup 𝓕) q := by
  exact combRS_greenPerron_core hU hne hsub hmax hmod
    (fun v hv _ _ hd ↦ (combRS_poissonMod_spec hU (hsub v hv) hd).2.1) hbdd

end

end Ising3D
