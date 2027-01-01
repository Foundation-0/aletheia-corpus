import Ising.PaperI.ComplexAnalysis.Coverings.SpaceTop

/-!
# Stage C4: properness and finite degree of `π` in `lem:cover`

`manuscript/ising_obstructions_combined.tex` l.2424-2428: `π⁻¹(closedBall 0 R)` is compact for
every `R` and `#π⁻¹(z) ≤ n`.

* `combRS_isCompact_preimage_closedBall` (locked). Route: the bad set is closed and discrete,
  so only finitely many bad points `c₁, …, c_k` lie in `closedBall 0 (R + 1)`. Over
  `closedBall cᵢ (rad cᵢ / 2)` the preimage is the finite union over the cycles of the images of
  the closed parameter discs `|t|ᵉ ≤ rad cᵢ / 2` (compact images under the continuous
  `combRS_branchMap`; completeness of the cycles is field `roots`). The remaining part
  `K' = closedBall 0 R \ ⋃ ball cᵢ (rad cᵢ / 2)` consists of good points; its preimage is
  `ptGood '' {(z, w) : z ∈ K', P_z(w) = 0}`, closed and bounded in `ℂ × ℂ` (roots bounded by
  `artAlg_root_bound` with `a_j` continuous on `K'`), hence compact, and `ptGood` is continuous.
* `combRS_fiber_encard_le` (locked). Route: over a good `z` the fibre is the set of roots of the
  degree-`n` polynomial `P_z`; over a bad `c` it is `Fin (m c)` and `m c ≤ Σ e c i = n` (card of
  field `roots` at a nearby point; `e c i ≥ 1`).
* `combRS_isProperMap`: from the two above by `isProperMap_iff_isCompact_preimage`; proved below.

All statements are proved. Helpers: `combRS_coverProper_cases` (every point is in `S°` or a branch
point), `combRS_coverProper_continuous_proj` (continuity of `π` from the final topology, so that
this file does not depend on Stage C2a), `combRS_coverProper_isCompact_paramDisc`,
`combRS_coverProper_bad_finite`, `combRS_coverProper_m_le` (`m c ≤ n`) and
`combRS_coverProper_good_eq_branchMap` (points of `S°` near a bad point lie on a branch
parametrisation).
-/

open Filter Topology Metric
open scoped ContDiff

namespace Ising3D

noncomputable section

variable {n : ℕ} {a : Fin n → ℂ → ℂ} (D : combRS_PuiseuxData a)

/-- Every point of `S` is an unramified point `ptGood x` or a branch point `ptBranch b`. -/
theorem combRS_coverProper_cases (q : combRS_Pt D) :
    (∃ x, q = combRS_ptGood D x) ∨ ∃ b, q = combRS_ptBranch D b := by
  rcases (q : combRS_Good a ⊕ combRS_BranchIdx D) with x | b
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨b, rfl⟩

/-- `π (z, w) = z` on `S°`. -/
theorem combRS_coverProper_proj_ptGood (x : combRS_Good a) :
    combRS_proj D (combRS_ptGood D x) = x.1.1 :=
  rfl

/-- `π (c, i) = c` at a branch point. -/
theorem combRS_coverProper_proj_ptBranch (b : combRS_BranchIdx D) :
    combRS_proj D (combRS_ptBranch D b) = b.1 :=
  rfl

/-- `π` is continuous: along the inclusion of `S°` it is `(z, w) ↦ z`, along every branch
parametrisation it is `t ↦ c + tᵉ`, and `S` carries the final topology of these maps. -/
theorem combRS_coverProper_continuous_proj : Continuous (combRS_proj D) := by
  have key : Continuous (combRS_proj D) ↔ Continuous (combRS_proj D ∘ combRS_ptGood D) ∧
      ∀ b, Continuous (combRS_proj D ∘ combRS_branchMap D b) :=
    continuous_sup_dom.trans (and_congr continuous_coinduced_dom
      (continuous_iSup_dom.trans (forall_congr' fun _ ↦ continuous_coinduced_dom)))
  refine key.2 ⟨continuous_fst.comp continuous_subtypeVal, fun b ↦ ?_⟩
  have he : D.e b.1 b.2 ≠ 0 := by
    have := D.e_pos b.1 b.2
    omega
  have h : combRS_proj D ∘ combRS_branchMap D b =
      fun t : combRS_BranchDom D b ↦ (b.1 : ℂ) + t.1 ^ D.e b.1 b.2 := by
    funext t
    by_cases ht : t.1 = 0
    · simp only [Function.comp_apply, combRS_branchMap, ht, ↓reduceDIte,
        combRS_coverProper_proj_ptBranch, zero_pow he, add_zero]
    · simp only [Function.comp_apply, combRS_branchMap, ht, ↓reduceDIte,
        combRS_coverProper_proj_ptGood]
  rw [h]
  fun_prop

/-- The closed parameter disc `|t|ᵉ ≤ ρ` (`e ≥ 1`) is compact: it is closed and contained in
`closedBall 0 (max 1 ρ)`. -/
theorem combRS_coverProper_isCompact_paramDisc {e : ℕ} (he : 1 ≤ e) (ρ : ℝ) :
    IsCompact {t : ℂ | ‖t‖ ^ e ≤ ρ} := by
  refine (isCompact_closedBall (0 : ℂ) (max 1 ρ)).of_isClosed_subset
    (isClosed_le (continuous_norm.pow e) continuous_const) fun t ht ↦ ?_
  rw [mem_closedBall, dist_zero_right]
  rcases le_or_gt ‖t‖ 1 with h | h
  · exact h.trans (le_max_left _ _)
  · exact (le_self_pow₀ h.le (by omega)).trans (ht.trans (le_max_right _ _))

/-- Only finitely many bad points lie in a closed disc (the bad set has no accumulation
point). -/
theorem combRS_coverProper_bad_finite (hbad : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ artAlgBad a)
    (R : ℝ) : (artAlgBad a ∩ closedBall (0 : ℂ) R).Finite := by
  have hcpt : IsCompact (artAlgBad a ∩ closedBall (0 : ℂ) R) :=
    (isCompact_closedBall (0 : ℂ) R).inter_left (artAlg_isClosed_of_discrete hbad)
  refine hcpt.finite ?_
  rw [isDiscrete_iff_nhdsNE]
  intro x _
  rw [inf_principal_eq_bot]
  filter_upwards [hbad x] with w hw hwS
  exact hw hwS.1

/-- At a bad point `c` the number of cycles is at most `n`: at a nearby point the `n` roots of
`P_z` are the values of the cycles, `e c i ≥ 1` of them for the cycle `i`. -/
theorem combRS_coverProper_m_le {c : ℂ} (hc : c ∈ artAlgBad a) : D.m c ≤ n := by
  have hr := D.rad_pos c
  have hzc : ‖(c + ((D.rad c / 2 : ℝ) : ℂ)) - c‖ = D.rad c / 2 := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  obtain ⟨-, hroots⟩ := D.roots c hc (c + ((D.rad c / 2 : ℝ) : ℂ))
    (by rw [hzc]; positivity) (by rw [hzc]; linarith)
  have hcard := artAlgPoly_card_roots a (c + ((D.rad c / 2 : ℝ) : ℂ))
  rw [hroots, Multiset.card_sum] at hcard
  refine le_of_le_of_eq ?_ hcard
  calc D.m c = ∑ _i : Fin (D.m c), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ ?_
  have he := D.e_pos c i
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq
    ((c + ((D.rad c / 2 : ℝ) : ℂ)) - c) (by omega : 0 < D.e c i)
  rw [Multiset.card_map, Nat.one_le_iff_ne_zero, Ne, Multiset.card_eq_zero,
    Multiset.eq_zero_iff_forall_notMem]
  push Not
  exact ⟨t, (Polynomial.mem_nthRoots (by omega)).2 ht⟩

/-- Over the punctured disc `0 < |z - c| < rad c` about a bad point `c`, every point `(z, w)` of
`S°` is `branchMap (c, i) t` for a cycle `i` and a parameter `t` with `|t|ᵉ = |z - c|`
(field `roots` of the Puiseux data). -/
theorem combRS_coverProper_good_eq_branchMap {c : ℂ} (hc : c ∈ artAlgBad a)
    (x : combRS_Good a) (h₀ : 0 < ‖x.1.1 - c‖) (h₁ : ‖x.1.1 - c‖ < D.rad c) :
    ∃ (i : Fin (D.m c)) (t : combRS_BranchDom D ⟨⟨c, hc⟩, i⟩),
      ‖t.1‖ ^ D.e c i = ‖x.1.1 - c‖ ∧
        combRS_branchMap D ⟨⟨c, hc⟩, i⟩ t = combRS_ptGood D x := by
  obtain ⟨-, hroots⟩ := D.roots c hc x.1.1 h₀ h₁
  have hw : x.1.2 ∈ (artAlgPoly a x.1.1).roots :=
    (Polynomial.mem_roots (artAlgPoly_monic a _).ne_zero).2 x.2.2
  rw [hroots, Multiset.mem_sum] at hw
  obtain ⟨i, -, hi⟩ := hw
  obtain ⟨t, ht, hφ⟩ := Multiset.mem_map.1 hi
  have he := D.e_pos c i
  rw [Polynomial.mem_nthRoots (by omega)] at ht
  have hte : ‖t‖ ^ D.e c i = ‖x.1.1 - c‖ := by rw [← norm_pow, ht]
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (by omega : D.e c i ≠ 0)] at hte
    exact h₀.ne hte
  refine ⟨i, ⟨t, (lt_of_eq_of_lt hte h₁ : ‖t‖ ^ D.e c i < D.rad c)⟩, hte, ?_⟩
  simp only [combRS_branchMap, ht0, ↓reduceDIte]
  congr 1
  apply Subtype.ext
  simp only [ht, hφ, add_sub_cancel]

/-- **Compactness of `π⁻¹(closed disc)`** (l.2426). -/
theorem combRS_isCompact_preimage_closedBall
    (hbad : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ artAlgBad a) (R : ℝ) :
    IsCompact (combRS_proj D ⁻¹' closedBall (0 : ℂ) R) := by
  classical
  have hBfin := combRS_coverProper_bad_finite hbad R
  -- the good part `K'` of the disc: remove the half discs about the bad points
  set K' : Set ℂ := closedBall (0 : ℂ) R \
    ⋃ c ∈ artAlgBad a ∩ closedBall (0 : ℂ) R, ball c (D.rad c / 2)
  have hK'c : IsCompact K' :=
    (isCompact_closedBall _ _).diff (isOpen_biUnion fun c _ ↦ isOpen_ball)
  have hK'good : ∀ z ∈ K', z ∉ artAlgBad a := by
    intro z hz hzb
    refine hz.2 (Set.mem_biUnion ⟨hzb, hz.1⟩ ?_)
    exact mem_ball_self (by linarith [D.rad_pos z])
  have hcont : ∀ j, ContinuousOn (a j) K' := by
    intro j z hz
    have hzg := hK'good z hz
    simp only [artAlgBad, Set.mem_ofPred_eq, not_not] at hzg
    exact (hzg.1 j).continuousAt.continuousWithinAt
  choose C hC using fun j ↦ hK'c.exists_bound_of_continuousOn (hcont j)
  -- the roots over `K'` form a compact subset `A` of `ℂ × ℂ`
  set M : ℝ := 1 + ∑ j, C j with hM
  have hgcont : ContinuousOn
      (fun x : ℂ × ℂ ↦ x.2 ^ n + ∑ j : Fin n, a j x.1 * x.2 ^ (j : ℕ)) (K' ×ˢ closedBall 0 M) := by
    refine (continuous_snd.pow n).continuousOn.add (continuousOn_finsetSum _ fun j _ ↦ ?_)
    exact ((hcont j).comp continuousOn_fst fun (x : ℂ × ℂ) (hx : x ∈ K' ×ˢ closedBall 0 M) ↦
      hx.1).mul (continuous_snd.pow _).continuousOn
  set A : Set (ℂ × ℂ) := K' ×ˢ closedBall 0 M ∩
    (fun x : ℂ × ℂ ↦ x.2 ^ n + ∑ j : Fin n, a j x.1 * x.2 ^ (j : ℕ)) ⁻¹' {0}
  have hAc : IsCompact A :=
    (hK'c.prod (isCompact_closedBall _ _)).of_isClosed_subset
      (hgcont.preimage_isClosed_of_isClosed (hK'c.isClosed.prod isClosed_closedBall)
        isClosed_singleton) Set.inter_subset_left
  have hAgood : ∀ x ∈ A, x.1 ∉ artAlgBad a ∧ (artAlgPoly a x.1).IsRoot x.2 := by
    intro x hx
    refine ⟨hK'good x.1 hx.1.1, ?_⟩
    rw [Polynomial.IsRoot.def, artAlgPoly_eval]
    exact hx.2
  have hC₁ : IsCompact (combRS_ptGood D '' (Subtype.val ⁻¹' A)) := by
    refine (Subtype.isCompact_iff.2 ?_).image (combRS_continuous_ptGood D)
    rw [Set.image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, hAgood x hx⟩, rfl⟩]
    exact hAc
  -- the closed parameter discs at the bad points of the disc
  have hT : ∀ (b : combRS_BranchIdx D), IsCompact
      (Subtype.val ⁻¹' {t : ℂ | ‖t‖ ^ D.e b.1 b.2 ≤ D.rad b.1 / 2} :
        Set (combRS_BranchDom D b)) := by
    intro b
    refine Subtype.isCompact_iff.2 ?_
    rw [Set.image_preimage_eq_of_subset fun t ht ↦
      ⟨⟨t, lt_of_le_of_lt ht (half_lt_self (D.rad_pos _))⟩, rfl⟩]
    exact combRS_coverProper_isCompact_paramDisc (D.e_pos _ _) _
  have hC₂ : IsCompact (⋃ c ∈ (Subtype.val ⁻¹' (artAlgBad a ∩ closedBall (0 : ℂ) R) :
      Set {c : ℂ // c ∈ artAlgBad a}), ⋃ i : Fin (D.m c),
        combRS_branchMap D ⟨c, i⟩ '' (Subtype.val ⁻¹' {t : ℂ | ‖t‖ ^ D.e c i ≤ D.rad c / 2})) :=
    (hBfin.preimage Subtype.val_injective.injOn).isCompact_biUnion fun c _ ↦
      isCompact_iUnion fun i ↦ (hT ⟨c, i⟩).image (combRS_continuous_branchMap D _)
  refine (hC₁.union hC₂).of_isClosed_subset
    (isClosed_closedBall.preimage (combRS_coverProper_continuous_proj D)) fun q hq ↦ ?_
  rcases combRS_coverProper_cases D q with ⟨x, rfl⟩ | ⟨b, rfl⟩
  · rw [Set.mem_preimage, combRS_coverProper_proj_ptGood] at hq
    by_cases hU : x.1.1 ∈ ⋃ c ∈ artAlgBad a ∩ closedBall (0 : ℂ) R, ball c (D.rad c / 2)
    · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hU
      have hxc' : ‖x.1.1 - c‖ < D.rad c / 2 := by rwa [mem_ball, dist_eq_norm] at hxc
      have h₀ : 0 < ‖x.1.1 - c‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        rintro hxc
        exact x.2.1 (hxc ▸ hc.1)
      obtain ⟨i, t, hte, heq⟩ := combRS_coverProper_good_eq_branchMap D hc.1 x h₀
        (by linarith [D.rad_pos c])
      refine Or.inr (Set.mem_iUnion₂.2 ⟨⟨c, hc.1⟩, hc, Set.mem_iUnion.2 ⟨i, t, ?_, heq⟩⟩)
      show ‖t.1‖ ^ D.e c i ≤ D.rad c / 2
      rw [hte]
      exact hxc'.le
    · refine Or.inl ⟨x, ⟨⟨⟨hq, hU⟩, ?_⟩, ?_⟩, rfl⟩
      · rw [mem_closedBall, dist_zero_right]
        have hb := artAlg_root_bound a x.1.1 1 x.1.2 x.2.2
        simp only [one_mul, one_pow] at hb
        refine hb.trans ?_
        rw [hM]
        gcongr with j
        exact hC j _ ⟨hq, hU⟩
      · have h := x.2.2
        rw [Polynomial.IsRoot.def, artAlgPoly_eval] at h
        exact h
  · rw [Set.mem_preimage, combRS_coverProper_proj_ptBranch] at hq
    refine Or.inr (Set.mem_iUnion₂.2 ⟨b.1, ⟨b.1.2, hq⟩, Set.mem_iUnion.2
      ⟨b.2, ⟨0, combRS_zero_mem_branchDom D b⟩, ?_, ?_⟩⟩)
    · show ‖(0 : ℂ)‖ ^ D.e b.1 b.2 ≤ D.rad b.1 / 2
      rw [norm_zero, zero_pow (by have := D.e_pos b.1 b.2; omega)]
      linarith [D.rad_pos b.1]
    · simp only [combRS_branchMap, ↓reduceDIte]

/-- **Finite degree** (l.2427): every fibre of `π` has at most `n` points. -/
theorem combRS_fiber_encard_le (z : ℂ) : (combRS_proj D ⁻¹' {z}).encard ≤ n := by
  classical
  by_cases hz : z ∈ artAlgBad a
  · have hsub : combRS_proj D ⁻¹' {z} ⊆
        Set.range (fun i : Fin (D.m z) ↦ combRS_ptBranch D ⟨⟨z, hz⟩, i⟩) := by
      intro q hq
      rcases combRS_coverProper_cases D q with ⟨x, rfl⟩ | ⟨⟨⟨c, hc⟩, i⟩, rfl⟩
      · rw [Set.mem_preimage, combRS_coverProper_proj_ptGood, Set.mem_singleton_iff] at hq
        exact absurd (hq ▸ hz) x.2.1
      · rw [Set.mem_preimage, combRS_coverProper_proj_ptBranch, Set.mem_singleton_iff] at hq
        subst hq
        exact ⟨i, rfl⟩
    calc (combRS_proj D ⁻¹' {z}).encard
        ≤ (Set.range (fun i : Fin (D.m z) ↦ combRS_ptBranch D ⟨⟨z, hz⟩, i⟩)).encard :=
          Set.encard_le_encard hsub
      _ ≤ (Set.univ : Set (Fin (D.m z))).encard := by
          rw [← Set.image_univ]
          exact Set.encard_image_le _ _
      _ = D.m z := by simp
      _ ≤ n := by exact_mod_cast combRS_coverProper_m_le D hz
  · have hgood : ∀ q ∈ combRS_proj D ⁻¹' {z}, ∃ x : combRS_Good a, x.1.1 = z ∧
        q = combRS_ptGood D x := by
      intro q hq
      rcases combRS_coverProper_cases D q with ⟨x, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨x, hq, rfl⟩
      · rw [Set.mem_preimage, combRS_coverProper_proj_ptBranch, Set.mem_singleton_iff] at hq
        exact absurd (hq ▸ b.1.2) hz
    have hinj : Set.InjOn (combRS_val D) (combRS_proj D ⁻¹' {z}) := by
      intro q₁ hq₁ q₂ hq₂ hv
      obtain ⟨x₁, hx₁, rfl⟩ := hgood q₁ hq₁
      obtain ⟨x₂, hx₂, rfl⟩ := hgood q₂ hq₂
      have hv' : x₁.1.2 = x₂.1.2 := hv
      exact congrArg _ (Subtype.ext (Prod.ext (hx₁.trans hx₂.symm) hv'))
    have hsub : combRS_val D '' (combRS_proj D ⁻¹' {z}) ⊆
        ((artAlgPoly a z).roots.toFinset : Set ℂ) := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨x, hxz, rfl⟩ := hgood q hq
      rw [Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots (artAlgPoly_monic a z).ne_zero, ← hxz]
      exact x.2.2
    rw [← hinj.encard_image]
    calc (combRS_val D '' (combRS_proj D ⁻¹' {z})).encard
        ≤ ((artAlgPoly a z).roots.toFinset : Set ℂ).encard := Set.encard_le_encard hsub
      _ = (artAlgPoly a z).roots.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ n := by
          exact_mod_cast (Multiset.toFinset_card_le _).trans (artAlgPoly_card_roots a z).le

/-- **`π` is proper** (l.2402, l.2426): continuous, and preimages of compact sets are compact
(a compact set lies in a closed disc; closed subsets of compact sets are compact). -/
theorem combRS_isProperMap (hbad : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ artAlgBad a) :
    IsProperMap (combRS_proj D) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨combRS_coverProper_continuous_proj D, fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  exact (combRS_isCompact_preimage_closedBall D hbad R).of_isClosed_subset
    (hK.isClosed.preimage (combRS_coverProper_continuous_proj D)) (Set.preimage_mono hR)

end

end Ising3D
