/- Reading edition
Forms the product of two exponential parameter data with coordinate projections, shows
admissibility and tower conditions pass to products and subfamilies, and assembles the
main reduction from the stated hypotheses.
-/

import P.AdditionalResults.T.TowerArgumentStatementInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.F.ParamProductReduction

noncomputable section

open Filter Topology

def paramProd {ℓ : ℕ} (π piRight2 : PointFamilyParameters ℓ) : PointFamilyParameters ℓ where
  r := π.r + piRight2.r
  p := π.p + piRight2.p
  lam := fun m => Fin.append (π.lam m) (piRight2.lam m)
  c := fun m => Fin.append (π.c m) (piRight2.c m)
  κ := Fin.append π.κ piRight2.κ
  neZero3 := fun m j => by
    induction j using Fin.addCases with
    | left i => simpa using π.neZero3 m i
    | right i => simpa using piRight2.neZero3 m i
  tendsto2 := by
    rw [tendsto_pi_nhds]
    intro j
    induction j using Fin.addCases with
    | left i => simpa using (tendsto_pi_nhds.1 π.tendsto2 i)
    | right i => simpa using (tendsto_pi_nhds.1 piRight2.tendsto2 i)

theorem paramProd_lam {ℓ : ℕ} (π piRight2 : PointFamilyParameters ℓ) (m : ℕ) :
    (paramProd π piRight2).lam m = Fin.append (π.lam m) (piRight2.lam m) := rfl

theorem paramProd_nu {ℓ : ℕ} (π piRight2 : PointFamilyParameters ℓ) (m : ℕ) (E : Fin ℓ → ℂ) :
    (paramProd π piRight2).nu2 m E = Fin.append (π.nu2 m E) (piRight2.nu2 m E) := by
  funext j
  induction j using Fin.addCases with
  | left i => simp [PointFamilyParameters.nu2, paramProd]
  | right i => simp [PointFamilyParameters.nu2, paramProd]

def projLeftLinear (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →ₗ[ℂ]
      ((Fin r1 → ℂ) × (Fin p1 → ℂ) × (Fin N → ℂ)) where
  toFun w := (fun i => w.1 (Fin.castAdd r2 i), fun j => w.2.1 (Fin.castAdd p2 j), w.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def projRightLinear (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →ₗ[ℂ]
      ((Fin r2 → ℂ) × (Fin p2 → ℂ) × (Fin N → ℂ)) where
  toFun w := (fun i => w.1 (Fin.natAdd r1 i), fun j => w.2.1 (Fin.natAdd p1 j), w.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def projFirst (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →L[ℂ]
      ((Fin r1 → ℂ) × (Fin p1 → ℂ) × (Fin N → ℂ)) :=
  ⟨projLeftLinear r1 r2 p1 p2 N, (projLeftLinear r1 r2 p1 p2 N).continuous_of_finiteDimensional⟩

def projSecond (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →L[ℂ]
      ((Fin r2 → ℂ) × (Fin p2 → ℂ) × (Fin N → ℂ)) :=
  ⟨projRightLinear r1 r2 p1 p2 N, (projRightLinear r1 r2 p1 p2 N).continuous_of_finiteDimensional⟩

theorem projLeftCLM_apply (r1 r2 p1 p2 N : ℕ) (w : (Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) :
    projFirst r1 r2 p1 p2 N w =
      (fun i => w.1 (Fin.castAdd r2 i), fun j => w.2.1 (Fin.castAdd p2 j), w.2.2) := rfl

theorem projRightCLM_apply (r1 r2 p1 p2 N : ℕ) (w : (Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) :
    projSecond r1 r2 p1 p2 N w =
      (fun i => w.1 (Fin.natAdd r1 i), fun j => w.2.1 (Fin.natAdd p1 j), w.2.2) := rfl

theorem projLeft_paramProd_arg {N ℓ : ℕ} (π piRight2 : PointFamilyParameters ℓ) (m : ℕ) (y : X N ℓ) :
    projFirst π.r piRight2.r π.p piRight2.p N ((paramProd π piRight2).arg m y) = π.arg m y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact Fin.append_left (π.lam m) (piRight2.lam m) i
  · funext i
    show (paramProd π piRight2).nu2 m y.2 (Fin.castAdd piRight2.p i) = π.nu2 m y.2 i
    rw [paramProd_nu]
    exact Fin.append_left _ _ i

theorem projRight_paramProd_arg {N ℓ : ℕ} (π piRight2 : PointFamilyParameters ℓ) (m : ℕ) (y : X N ℓ) :
    projSecond π.r piRight2.r π.p piRight2.p N ((paramProd π piRight2).arg m y) = piRight2.arg m y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact Fin.append_right (π.lam m) (piRight2.lam m) i
  · funext i
    show (paramProd π piRight2).nu2 m y.2 (Fin.natAdd π.p i) = piRight2.nu2 m y.2 i
    rw [paramProd_nu]
    exact Fin.append_right _ _ i

theorem admissible_paramProd {N ℓ : ℕ} (T : ℕ → ℝ) (S : SetSequence N ℓ) (π piRight2 : PointFamilyParameters ℓ) (h1 : IsAdmissibleExtension T π S)
    (h2 : IsAdmissibleExtension T piRight2 S) : IsAdmissibleExtension T (paramProd π piRight2) S := by
  intro C
  filter_upwards [h1 C, h2 C] with m hm1 hCovBound2 x hx
  have a := hm1 x hx
  have b := hCovBound2 x hx
  rw [paramProd_nu]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans a)).2 fun j => ?_
  induction j using Fin.addCases with
  | left i => rw [Fin.append_left]; exact (norm_le_pi_norm _ i).trans a
  | right i => rw [Fin.append_right]; exact (norm_le_pi_norm _ i).trans b

theorem generated_paramProd {N ℓ s : ℕ} (T : ℕ → ℝ) (S : SetSequence N ℓ) (π piRight2 : PointFamilyParameters ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (hT : IsAdmissibleEquationSystem T S s π A P) (hCompatible11 : IsAdmissibleExtension T piRight2 S) :
    IsAdmissibleEquationSystem T S s (paramProd π piRight2) A (fun j w => P j (projFirst π.r piRight2.r π.p piRight2.p N w)) := by
  obtain ⟨hsN, hA, hP⟩ := hT
  refine ⟨hsN, admissible_paramProd T S π piRight2 hA hCompatible11, fun j => ?_⟩
  obtain ⟨han, hPointAux, hnd, hon⟩ := hP j
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : AnalyticAt ℂ (P j) (projFirst π.r piRight2.r π.p piRight2.p N 0) := by rw [map_zero]; exact han
    exact h0.comp ((projFirst π.r piRight2.r π.p piRight2.p N).analyticAt 0)
  · have ht : Tendsto (projFirst π.r piRight2.r π.p piRight2.p N) (𝓝 0) (𝓝 0) := by
      simpa using (projFirst π.r piRight2.r π.p piRight2.p N).continuous.tendsto 0
    refine (ht.eventually hPointAux).mono fun w hw => ?_
    simp only [projLeftCLM_apply] at hw ⊢
    exact hw
  · intro h
    apply hnd
    refine h.mono fun u hu => ?_
    exact hu
  · refine hon.mono fun m hm x hx => ?_
    obtain ⟨h1, h2⟩ := hm x hx
    have hSwapEq := projLeft_paramProd_arg (N := N) π piRight2 m x
    refine ⟨by beta_reduce; rw [hSwapEq]; exact h1, ?_⟩
    have hd : DifferentiableAt ℂ (P j) (π.arg m x) := by
      by_contra hNodup
      exact h2 (by rw [fderiv_zero_of_not_differentiableAt hNodup]; rfl)
    have hg : HasFDerivAt (P j) (fderiv ℂ (P j) (π.arg m x))
        (projFirst π.r piRight2.r π.p piRight2.p N ((paramProd π piRight2).arg m x)) := hSwapEq ▸ hd.hasFDerivAt
    have hh := (hg.comp ((paramProd π piRight2).arg m x) (projFirst π.r piRight2.r π.p piRight2.p N).hasFDerivAt).fderiv
    intro h0
    apply h2
    have hEqAtBasis := congrArg (fun L => L ((0, 0, A.symm (basisVec2 N j)) : (paramProd π piRight2).W N)) hh
    exact hEqAtBasis.symm.trans h0

theorem base_mono {N ℓ : ℕ} {T : ℕ → ℝ} {S S' : SetSequence N ℓ} (h : Base T S) (hs : boundedSubdatumEmbedding S' S) :
    Base T S' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, eventuallyOn_of_subfamily h hs⟩

theorem generated_mono3 {N ℓ s : ℕ} {T : ℕ → ℝ} {S S' : SetSequence N ℓ} {π : PointFamilyParameters ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    (h : IsAdmissibleEquationSystem T S s π A P) (hs : boundedSubdatumEmbedding S' S) : IsAdmissibleEquationSystem T S' s π A P := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, fun C => eventuallyOn_of_subfamily (h2 C) hs,
    fun j => ⟨(h3 j).1, (h3 j).2.1, (h3 j).2.2.1, eventuallyOn_of_subfamily (h3 j).2.2.2 hs⟩⟩

theorem continuous_arg {N ℓ : ℕ} (π : PointFamilyParameters ℓ) (m : ℕ) :
    Continuous fun y : X N ℓ => π.arg m y := by
  have hMapContinuous : Continuous fun E : Fin ℓ → ℂ => π.nu2 m E := by
    refine continuous_pi fun j => ?_
    simp only [PointFamilyParameters.nu2, hIdem4]
    fun_prop
  exact continuous_const.prodMk ((hMapContinuous.comp continuous_snd).prodMk continuous_fst)

theorem eventually_eventually_arg {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T PointCountHypotheses atTop) (S : SetSequence N ℓ) (π : PointFamilyParameters ℓ)
    (Q : π.W N → Prop) (hB : Base T S) (hA : IsAdmissibleExtension T π S) (hQ : ∀ᶠ w in 𝓝 (0 : π.W N), Q w) :
    On2 S (fun m x => ∀ᶠ y in 𝓝 x, Q (π.arg m y)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨η, hη, hEtaBound⟩ := hB
  have h1 : ∀ᶠ m in PointCountHypotheses, ‖π.lam m‖ < ε := by
    simpa [dist_zero_right] using Metric.tendsto_nhds.1 π.tendsto2 ε hε
  have h2 : ∀ᶠ m in PointCountHypotheses, T m ^ (-η) < ε :=
    (tendsto_order.1 ((tendsto_rpow_neg_atTop hη).comp hT)).2 ε hε
  have h3 : ∀ᶠ m in PointCountHypotheses, T m ^ (-(1 : ℝ)) < ε :=
    (tendsto_order.1 ((tendsto_rpow_neg_atTop one_pos).comp hT)).2 ε hε
  filter_upwards [h1, h2, h3, hEtaBound, hA 1] with m hm1 hCovBound2 hThirdLt hEventualLe hALe15 x hx
  have hx0 : π.arg m x ∈ Metric.ball (0 : π.W N) ε := by
    rw [mem_ball_zero_iff]
    simp only [PointFamilyParameters.arg, Prod.norm_mk]
    exact max_lt hm1 (max_lt ((hALe15 x hx).trans_lt hThirdLt) ((hEventualLe x hx).trans_lt hCovBound2))
  exact Filter.mem_of_superset ((continuous_arg π m).continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds hx0)) fun y hy => hball _ hy

theorem change_support_weight_bound {Y : Type} [TopologicalSpace Y] (x : Y) (Z : Set Y) (d : ℕ) (g : Fin d → Y → ℂ)
    (F : Y → ℂ)
    (hPolyEq4 : ∀ᶠ y in 𝓝[Z] x, F y ^ d + ∑ i, g i y * F y ^ (i : ℕ) = 0)
    (hfr : ∃ᶠ y in 𝓝[Z] x, F y ≠ 0) (hF0 : F x = 0) (hFc : ContinuousAt F x)
    (hContinuous11 : ∀ i, ContinuousAt (g i) x) :
    ∃ i : Fin d, g i x = 0 ∧ ∃ᶠ y in 𝓝 x, g i y ≠ 0 := by
  classical
  let G : ℕ → Y → ℂ := fun i y => if h : i < d then g ⟨i, h⟩ y else 1
  have hGdOne : ∀ y, G d y = 1 := fun y => by simp [G]
  have hGContinuousAt : ∀ i, ContinuousAt (G i) x := by
    intro i
    by_cases h : i < d
    · simpa [G, h] using hContinuous11 ⟨i, h⟩
    · simpa [G, h] using (continuousAt_const : ContinuousAt (fun _ : Y => (1 : ℂ)) x)
  have hsum : ∀ y, F y ^ d + ∑ i, g i y * F y ^ (i : ℕ) =
      ∑ i ∈ Finset.range (d + 1), G i y * F y ^ i := by
    intro y
    rw [Finset.sum_range_succ, hGdOne, one_mul, add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [G, i.isLt]
  have hGdNotEventuallyZero : ¬ (G d =ᶠ[𝓝 x] fun _ => 0) := fun h => by
    have := h.self_of_nhds
    simp [hGdOne] at this
  have hex : ∃ i, ¬ (G i =ᶠ[𝓝 x] fun _ => 0) := ⟨d, hGdNotEventuallyZero⟩
  obtain ⟨e, he, hlt⟩ : ∃ e, ¬ (G e =ᶠ[𝓝 x] fun _ => 0) ∧ ∀ i < e, G i =ᶠ[𝓝 x] fun _ => 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.1 (Nat.find_min hex hi)⟩
  have hed : e ≤ d := by
    by_contra h
    exact hGdNotEventuallyZero (hlt d (not_le.1 h))
  let H : Y → ℂ := fun y => ∑ k ∈ Finset.range (d + 1 - e), G (e + k) y * F y ^ k
  have hHFrequentlyZero : ∃ᶠ y in 𝓝[Z] x, H y = 0 := by
    have hz : ∀ᶠ y in 𝓝[Z] x, ∀ i ∈ Finset.range e, G i y = 0 :=
      (Filter.eventually_all_finset _).2 fun i hi =>
        ((hlt i (Finset.mem_range.1 hi)).filter_mono nhdsWithin_le_nhds).mono fun y hy => hy
    refine hfr.mp ((hPolyEq4.and hz).mono fun y h12 hNonzero => ?_)
    obtain ⟨h1, h2⟩ := h12
    rw [hsum] at h1
    have hsplit : d + 1 = e + (d + 1 - e) := by omega
    rw [hsplit, Finset.sum_range_add,
      Finset.sum_eq_zero (fun i hi => by rw [h2 i hi, zero_mul]), zero_add] at h1
    have h3 : F y ^ e * H y = 0 := by
      rw [← h1]
      simp only [H, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hNonzero)
  have hHContinuousAt : ContinuousAt H x := by
    show Tendsto (fun y => ∑ k ∈ Finset.range (d + 1 - e), G (e + k) y * F y ^ k) (𝓝 x)
      (𝓝 (∑ k ∈ Finset.range (d + 1 - e), G (e + k) x * F x ^ k))
    exact tendsto_finsetSum _ fun k _ => (hGContinuousAt (e + k)).mul (hFc.pow k)
  have hHxEqGe : H x = G e x := by
    have h4 : d + 1 - e = (d - e) + 1 := by omega
    simp only [H]
    rw [h4, Finset.sum_range_succ']
    simp [hF0]
  have hGeZero : G e x = 0 := by
    by_contra hNonzero
    have hHEventuallyNeZero : ∀ᶠ y in 𝓝 x, H y ≠ 0 := hHContinuousAt.eventually_ne (by rw [hHxEqGe]; exact hNonzero)
    obtain ⟨y, hy1, hy2⟩ := (hHFrequentlyZero.and_eventually (hHEventuallyNeZero.filter_mono nhdsWithin_le_nhds)).exists
    exact hy2 hy1
  have hELtD : e < d := by
    rcases lt_or_eq_of_le hed with h | h
    · exact h
    · exfalso
      rw [h, hGdOne] at hGeZero
      exact one_ne_zero hGeZero
  have hG : G e = g ⟨e, hELtD⟩ := by
    funext y
    simp [G, hELtD]
  refine ⟨⟨e, hELtD⟩, ?_, ?_⟩
  · rw [← hG]; exact hGeZero
  · rw [← hG]
    exact Filter.not_eventually.1 he

theorem exists_large_subfamily_of_finite_cover {α : Type} (T : ℕ → ℝ) (hT : Tendsto T PointCountHypotheses atTop) (S : FinsetSequence α) (d : ℕ)
    (Q : ℕ → α → Fin d → Prop) (hS : EventuallyPowerLowerBound T S) (hQ : On2 S (fun m x => ∃ i, Q m x i)) :
    ∃ i : Fin d, ∃ S' : FinsetSequence α, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ On2 S' (fun m x => Q m x i) := by
  classical
  obtain ⟨η, hη, hSGrowth⟩ := hS
  let filteredSets : Fin d → FinsetSequence α := fun i m => (S m).filter (fun x => Q m x i)
  have hEventuallyOneLeT : ∀ᶠ m in PointCountHypotheses, 1 ≤ T m := hT.eventually_ge_atTop 1
  have hEventuallyDLeTPow : ∀ᶠ m in PointCountHypotheses, (d : ℝ) ≤ T m ^ (η / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp hT).eventually_ge_atTop _
  have hcov : ∀ᶠ m in PointCountHypotheses, ∃ i, (S m).card ≤ d * (filteredSets i m).card := by
    filter_upwards [hQ, hSGrowth, hEventuallyOneLeT] with m hm hmLower3 hm1
    have hpos : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
    have hcard : (0 : ℝ) < (S m).card := hpos.trans_le hmLower3
    have hNonzero : (S m).Nonempty := Finset.card_pos.1 (by exact_mod_cast hcard)
    obtain ⟨x, hx⟩ := hNonzero
    obtain ⟨i0, -⟩ := hm x hx
    have hsub : S m ⊆ Finset.univ.biUnion (fun i => filteredSets i m) := by
      intro y hy
      obtain ⟨i, hi⟩ := hm y hy
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hy, hi⟩⟩
    have hle : (S m).card ≤ ∑ i, (filteredSets i m).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hSumCardLe : ∑ _i : Fin d, (S m).card ≤ ∑ i : Fin d, d * (filteredSets i m).card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left d hle
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le ⟨i0, Finset.mem_univ _⟩ hSumCardLe
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ᶠ m in PointCountHypotheses, (S m).card ≤ d * (filteredSets i m).card := by
    by_contra hcon
    have hNoEventuallyCardLe : ∀ i, ¬ ∀ᶠ m in PointCountHypotheses, (S m).card ≤ d * (filteredSets i m).card := fun i h => hcon ⟨i, h⟩
    have hEventuallyAllNotCardLe : ∀ᶠ m in PointCountHypotheses, ∀ i, ¬ ((S m).card ≤ d * (filteredSets i m).card) := by
      rw [Filter.eventually_all]
      intro i
      exact (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (hNoEventuallyCardLe i)
    obtain ⟨m, hm1, hCovBound2⟩ := (hcov.and hEventuallyAllNotCardLe).exists
    obtain ⟨i, hi⟩ := hm1
    exact hCovBound2 i hi
  refine ⟨i, filteredSets i, fun m => Finset.filter_subset _ _, ⟨η / 2, by positivity, ?_⟩,
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.1 hx).2⟩
  filter_upwards [hi, hSGrowth, hEventuallyOneLeT, hEventuallyDLeTPow] with m h1 h2 h3 h4
  have hpos : 0 < T m ^ (η / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hsq : T m ^ η = T m ^ (η / 2) * T m ^ (η / 2) := by
    rw [← Real.rpow_add (by linarith)]
    congr 1
    ring
  have hCardCastLe : ((S m).card : ℝ) ≤ d * (filteredSets i m).card := by exact_mod_cast h1
  have h5 : T m ^ (η / 2) * T m ^ (η / 2) ≤ T m ^ (η / 2) * (filteredSets i m).card :=
    calc T m ^ (η / 2) * T m ^ (η / 2) = T m ^ η := hsq.symm
      _ ≤ (S m).card := h2
      _ ≤ d * (filteredSets i m).card := hCardCastLe
      _ ≤ T m ^ (η / 2) * (filteredSets i m).card := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_left h5 hpos

theorem main_reduction3 : ModularFiniteness.F.vanishingStepReduction := by
  intro hBaseInput7 hGrowthInput6 hExistsCoeffs hFracGen hInduction hTowerAux3 N ℓ s T hT S π A P f hGrowth hBase hTower hf hOn
  obtain ⟨piRight2, phi, hCompatible11, hPhiAux2, γ, hγ, hRepresentation⟩ := hf
  have hSwapTower := generated_paramProd T S π piRight2 A P hTower hCompatible11
  have hSwapCondition : IsAdmissibleExtension T (paramProd π piRight2) S := hSwapTower.2.1
  have hPhiCompAnalytic : AnalyticAt ℂ (fun w : (paramProd π piRight2).W N => phi (projSecond π.r piRight2.r π.p piRight2.p N w)) 0 := by
    have h0 : AnalyticAt ℂ phi (projSecond π.r piRight2.r π.p piRight2.p N 0) := by rw [map_zero]; exact hPhiAux2
    exact h0.comp ((projSecond π.r piRight2.r π.p piRight2.p N).analyticAt 0)
  obtain ⟨d, c, hc, hPolyEq4⟩ := hExistsCoeffs _ _ _ _ A _
    ⟨hSwapTower.1, fun j => ⟨(hSwapTower.2.2 j).1, (hSwapTower.2.2 j).2.1, (hSwapTower.2.2 j).2.2.1⟩⟩ _ hPhiCompAnalytic
  have hPointCover : On2 S (fun m x => ∃ i : Fin d, c i ((paramProd π piRight2).arg m x) = 0 ∧
      ∃ᶠ y in 𝓝 x, c i ((paramProd π piRight2).arg m y) ≠ 0) := by
    have e1 := eventually_eventually_arg T hT S (paramProd π piRight2) _ hBase hSwapCondition hPolyEq4
    have e2 := eventually_eventually_arg T hT S (paramProd π piRight2)
      (fun w => (∀ i, AnalyticAt ℂ (c i) w) ∧
        AnalyticAt ℂ (fun w : (paramProd π piRight2).W N => phi (projSecond π.r piRight2.r π.p piRight2.p N w)) w) hBase hSwapCondition
      ((Filter.eventually_all.2 fun i => (hc i).1.eventually_analyticAt).and
        hPhiCompAnalytic.eventually_analyticAt)
    filter_upwards [e1, e2, hRepresentation, hOn] with m h1 h2 h3 h4 x hx
    obtain ⟨hfx, hfr⟩ := h4 x hx
    have hrep := h3 x hx
    obtain ⟨hPointAtX, hAtPoint2⟩ := (h2 x hx).self_of_nhds
    have hca := (continuous_arg (N := N) (paramProd π piRight2) m).continuousAt (x := x)
    refine change_support_weight_bound x (scaledOrbitSet π P m) d (fun i y => c i ((paramProd π piRight2).arg m y))
      (fun y => phi (projSecond π.r piRight2.r π.p piRight2.p N ((paramProd π piRight2).arg m y))) ?_ ?_ ?_ ?_ ?_
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [h1 x hx] with y hy hyMemZ
      have hPolyVanish : ∀ j, P j (π.arg m y) = 0 := hyMemZ
      exact hy fun j => by
        show P j (projFirst π.r piRight2.r π.p piRight2.p N ((paramProd π piRight2).arg m y)) = 0
        rw [projLeft_paramProd_arg]
        exact hPolyVanish j
    · have hEventuallyFEq : ∀ᶠ y in 𝓝[scaledOrbitSet π P m] x,
          f m y = γ m * phi (projSecond π.r piRight2.r π.p piRight2.p N ((paramProd π piRight2).arg m y)) :=
        (hrep.filter_mono nhdsWithin_le_nhds).mono fun y hy => by rw [hy, projRight_paramProd_arg]
      exact hfr.mp (hEventuallyFEq.mono fun y hy hNonzero h0 => hNonzero (by rw [hy, h0, mul_zero]))
    · have h := hrep.eq_of_nhds
      rw [hfx] at h
      show phi (projSecond π.r piRight2.r π.p piRight2.p N ((paramProd π piRight2).arg m x)) = 0
      rw [projRight_paramProd_arg]
      exact (mul_eq_zero.1 h.symm).resolve_left (hγ m)
    · exact hAtPoint2.continuousAt.comp hca
    · exact fun i => (hPointAtX i).continuousAt.comp hca
  obtain ⟨i, S', hsub, hSubsetGrowth, hSubsetProperty⟩ := exists_large_subfamily_of_finite_cover T hT S d _ hGrowth hPointCover
  obtain ⟨S'', hRestrictedSet, hRestrictionAux2, hres⟩ := hFracGen hInduction N ℓ s T hT S' (paramProd π piRight2) A _ (c i) hSubsetGrowth
    (base_mono hBase hsub) (generated_mono3 hSwapTower hsub) (hc i).1 (hc i).2 hSubsetProperty
  exact ⟨S'', fun m => (hRestrictedSet m).trans (hsub m), hRestrictionAux2, hres⟩

end

end ModularFiniteness.F.ParamProductReduction
