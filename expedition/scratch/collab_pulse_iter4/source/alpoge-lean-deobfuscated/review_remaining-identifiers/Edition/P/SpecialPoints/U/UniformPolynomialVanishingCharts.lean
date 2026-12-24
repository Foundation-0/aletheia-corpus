/- Reading edition
Uses constancy of root counts and continuous root branches to construct bounded charts
where each polynomial vanishes everywhere or nowhere.
-/

import P.SpecialPoints.Z.ZetaCoefficientPolynomialCalculus
import P.SpecialPoints.P.PuncturedPolydiscAndPolynomialCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.ThetaGraphInputTransfer
open MvPolynomial Filter Topology
open scoped Classical
variable {s a k r T T₀ x y : ℕ} {ζ : V s} {F : ℕ → ℕ} {ρ : ℝ} {𝒮 : Finset (MvPolynomial (Option (Fin r)) ℂ)}

theorem zero_or_nonzero_of_const_zero_count {X ι : Type} [TopologicalSpace X] [Fintype ι] {S : Set X} (c : IsPreconnected S) {g : ι → X → ℂ}
    (h : ∀ i, ContinuousOn (g i) S)
    (n : ∀ x ∈ S, ∀ y ∈ S, (Finset.univ.filter (g · x = 0)).card = (Finset.univ.filter (g · y = 0)).card) (i : ι) :
    (∀ x ∈ S, g i x = 0) ∨ ∀ x ∈ S, g i x ≠ 0 := by
  let _ : TopologicalSpace (Finset ι) := ⊥
  have : DiscreteTopology (Finset ι) := ⟨rfl⟩
  have k : ContinuousOn (fun x => Finset.univ.filter (g · x = 0)) S := fun x m => by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    have e : ∀ᶠ y in 𝓝[S] x, ∀ j, g j x ≠ 0 → g j y ≠ 0 := eventually_all.2 fun j => by
      by_cases z : g j x = 0
      · simp [z]
      · exact (Tendsto.eventually_ne (h j x m) z).mono fun _ p _ => p
    filter_upwards [e, self_mem_nhdsWithin] with y p q
    refine Finset.eq_of_subset_of_card_le (fun j l => ?_) (n x m y q).le
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, not_not.1 fun z => p j z (Finset.mem_filter.1 l).2⟩
  by_contra! H
  obtain ⟨⟨x, m, p⟩, y, m', q⟩ := H
  have e : Finset.univ.filter (g · y = 0) = Finset.univ.filter (g · x = 0) := c.constant k m' m
  exact p (Finset.mem_filter.1 (e.le (Finset.mem_filter.2 ⟨Finset.mem_univ i, q⟩))).2

theorem le_iterate_one_of_le_ack (o : AdmissibleGrowthFunction ζ F) {j : ℕ} (p : x ≤ A j T) (l : j ≤ 9 := by decide) : x ≤ F^[1] T := p.trans ((Setup6.ack_iterate_mono_index l).trans (o.inducedMap.le T))
theorem mul_le_iterate_one (o : AdmissibleGrowthFunction ζ F) (b : ScaleAtLeast65536 T) (p : x ≤ T) (q : y ≤ T) : x * y ≤ F^[1] T := le_iterate_one_of_le_ack o (Setup6.segmentProfile b (j := 0) p q)
theorem succ_le_iterate_one (o : AdmissibleGrowthFunction ζ F) (b : ScaleAtLeast65536 T) (p : x ≤ T) : x + 1 ≤ F^[1] T := le_iterate_one_of_le_ack o (Setup6.ad b (j := 0) p (Setup6.constantLift b (by norm_num)))

theorem cons_coord (cmp : HolomorphicCoordinateHeightComparison) (o : AdmissibleGrowthFunction ζ F) (b : ScaleAtLeast65536 T) {h : V a → V k} {β : V a → V r} (p : IsBoundedCoordinateMap ζ T ρ h) (q : IsBoundedCoordinateMap ζ T ρ β) (i : Fin k) :
    IsBoundedCoordinateMap ζ (F^[4] T) ρ fun x => (Fin.cons (h x i) (β x) : V (r + 1)) := by
  have u := (cmp _ ζ F T o b _ _ _ _ p).2.2.2.1 _ _ q
  refine u.withTensor (le_trans (by have := i.2; omega) u.2.1) fun j => ?_
  induction j using Fin.cases with
  | zero => exact ⟨Fin.castAdd r i, fun x _ => by simp⟩
  | succ j => exact ⟨Fin.natAdd k j, fun x _ => by simp⟩

variable (𝒮) in
def UniformFiberVanishing (a : ℕ) (ψ : V a → V (r + 1)) : Prop := ∀ P ∈ 𝒮, (∀ x ∈ isChartPlace 1000 a, (eval2 P (Fin.tail (ψ x))).eval (ψ x 0) = 0) ∨
  ∀ x ∈ isChartPlace 1000 a, (eval2 P (Fin.tail (ψ x))).eval (ψ x 0) ≠ 0
variable (𝒮 ρ) in
def HasUniformRootEnumeration (β : V a → V r) (h : V a → V k) : Prop := ∀ P ∈ 𝒮, (∀ x ∈ isChartPlace ρ a, eval2 P (β x) = 0) ∨
  ((∀ x ∈ isChartPlace ρ a, ∀ Y, (eval2 P (β x)).eval Y = 0 → Y ∈ Set.range (h x)) ∧
    ∀ i, (∀ x ∈ isChartPlace ρ a, (eval2 P (β x)).eval (h x i) = 0) ∨ ∀ x ∈ isChartPlace ρ a, (eval2 P (β x)).eval (h x i) ≠ 0)

theorem uniform_charts_of_root_branches (cmp : HolomorphicCoordinateHeightComparison) (fb : GraphAvoidanceCharts2) (o : AdmissibleGrowthFunction ζ F) (b : ScaleAtLeast65536 T) {β : V a → V r} {h : V a → V k} (c : IsBoundedImmersion ζ T 1000 β) (l : IsBoundedCoordinateMap ζ T 1000 h)
    (inj : ∀ x ∈ isChartPlace 1000 a, Function.Injective (h x)) (H : HasUniformRootEnumeration 1000 𝒮 β h) :
    RestrictsWithDiagonal ζ (F^[69] T) {p : V (r + 1) | Fin.tail p ∈ β '' Support2 a} (UniformFiberVanishing 𝒮) := by
  have hGrowth40 := o.hundred_le_lam b 60
  have hHundredLe := o.hundred_le_lam hGrowth40 4
  have e : F^[4] (F^[4] (F^[60] T)) = F^[68] T := by rw [iterate_iterate_eq_add, iterate_iterate_eq_add]
  have hPush := (fb _ ζ F T o b a k h l inj).push (R' := F^[68] T) (o.mono T (by omega)) subset_rfl
    (fun p => (Fin.cons (p 0) (β (Fin.tail p)) : V (r + 1))) (Q' := UniformFiberVanishing 𝒮) fun a' ψ hPsiBound9 q _ _ _ => by
      have l1 := (cmp _ ζ F _ o hGrowth40 _ _ _ _ (c.1.mono (o.le 60 T) le_rfl)).2.2.1 _ _ _ hPsiBound9.1.tail3 fun w m => (q w m).1
      have routing_lower_bound := cons_coord cmp o hHundredLe (hPsiBound9.1.mono (o.le 4 _) le_rfl) l1 0
      rw [e] at routing_lower_bound
      refine ⟨⟨routing_lower_bound, fun w m => (injective_fderiv_iff_coord_kernel (routing_lower_bound.hAnalytic2 w m).differentiableAt).2 fun v z => ?_⟩, fun P hP => ?_⟩
      · refine (injective_fderiv_iff_coord_kernel (hPsiBound9.1.hAnalytic2 w m).differentiableAt).1 (hPsiBound9.2 w m) v fun j => ?_
        have dt := (hPsiBound9.1.tail3.hAnalytic2 w m).differentiableAt
        have z' : fderiv ℂ (fun x => Fin.tail (ψ x)) w v = 0 := c.2 _ (q w m).1 (by
          rw [map_zero, ← ContinuousLinearMap.comp_apply, ← fderiv_comp w (c.1.hAnalytic2 _ (q w m).1).differentiableAt dt]
          exact funext fun i => (fderiv_apply_coord2 (l1.hAnalytic2 w m).differentiableAt v i).trans (z i.succ))
        induction j using Fin.cases with
        | zero => exact z 0
        | succ j => exact (fderiv_apply_coord2 dt v j).symm.trans (congrFun z' j)
      · simp only [Function.comp_apply, Fin.tail_cons, Fin.cons_zero]
        exact (H P hP).imp (fun z w m => by rw [z _ (q w m).1, Polynomial.eval_zero]) fun z w m u => (q w m).2 (z.1 _ (q w m).1 _ u)
  have sec : ∀ i, RestrictsWithDiagonal ζ (F^[68] T) ((fun x => (Fin.cons (h x i) (β x) : V (r + 1))) '' Support2 a) (UniformFiberVanishing 𝒮) := fun i => by
    have routing_lower_bound := (cons_coord cmp o b l c.1 i).mono (o.mono T (k := 68) (by omega)) le_rfl
    refine RestrictsWithDiagonal.one2 ⟨routing_lower_bound, fun w m => (injective_fderiv_iff_coord_kernel (routing_lower_bound.hAnalytic2 w m).differentiableAt).2 fun v z =>
      (injective_fderiv_iff_coord_kernel (c.1.hAnalytic2 w m).differentiableAt).1 (c.2 w m) v fun j => z j.succ⟩ (fun P hP => ?_) (le_trans (by norm_num) (o.hundred_le_lam b 68))
    simp only [Fin.tail_cons, Fin.cons_zero]
    exact (H P hP).elim (fun z => .inl fun w m => by rw [z w m, Polynomial.eval_zero]) fun z => z.2 i
  refine RestrictsWithDiagonal.of_finite_cover2 (ι := Option (Fin k)) (T := fun i => i.elim ((fun p : V (a + 1) => (Fin.cons (p 0) (β (Fin.tail p)) : V (r + 1))) ''
      {p | Fin.tail p ∈ Support2 a ∧ p 0 ∉ Set.range (h (Fin.tail p))}) fun i => (fun x => (Fin.cons (h x i) (β x) : V (r + 1))) '' Support2 a)
    (fun i => by cases i; exacts [hPush, sec _]) (o.mono T (by omega)) ?_ ?_
  · rw [Fintype.card_option, Fintype.card_fin]
    exact (mul_le_iterate_one o (o.hundred_le_lam b 68) ((succ_le_iterate_one o b l.2.1).trans (o.mono T (by omega))) le_rfl).trans_eq (iterate_iterate_eq_add F 1 68 T)
  · rintro p ⟨x, m, q⟩
    by_cases u : p 0 ∈ Set.range (h x)
    · obtain ⟨i, u⟩ := u
      exact ⟨some i, x, m, by simp only [u, q, Fin.cons_self_tail]⟩
    · exact ⟨none, Fin.cons (p 0) x, ⟨m, u⟩, by simp only [Fin.tail_cons, Fin.cons_zero, q, Fin.cons_self_tail]⟩

theorem mono_diagonal_eq_pow (n : ℕ) (w : V a) : mono (Matrix.diagonal fun _ => n) w = w ^ n := funext fun j =>
  (Finset.prod_eq_single j (fun i _ e => by rw [Matrix.diagonal_apply_ne' _ e, pow_zero]) (by simp)).trans (by simp)

theorem restricts_with_uniform_fiber_vanishing (cmp : HolomorphicCoordinateHeightComparison) (ref : SmallDiameterChartRefinement) (ord : EigenDecomposition) (exists_bounded_base_rep : ExistsBoundedBaseRep) (fb : GraphAvoidanceCharts2) (o : AdmissibleGrowthFunction ζ F) (b : ScaleAtLeast65536 T) {φ : V a → V r} (c : IsBoundedImmersion ζ T 1000 φ)
    (toPoint2 : T₀.factorial ≤ T) (cl : ∀ P ∈ 𝒮, ∀ p, (eval2 P p).natDegree ≠ 0 → pderiv none P ∈ 𝒮) (zp : ∀ 𝒬 ⊆ 𝒮, isDefinable ζ T₀ (∏ P ∈ 𝒬, P))
    (constantLift : ∀ Q, isDefinable ζ T₀ Q → ∀ x ∈ isChartPlace 1000 a, ∀ x' ∈ isChartPlace 1000 a, (eval2 Q (φ x)).degree = (eval2 Q (φ x')).degree ∧
      (eval2 Q (φ x)).roots.toFinset.card = (eval2 Q (φ x')).roots.toFinset.card) :
    RestrictsWithDiagonal ζ (F^[83] T) {p : V (r + 1) | Fin.tail p ∈ φ '' Support2 a} (UniformFiberVanishing 𝒮) := by
  have hZeroP : ∀ P ∈ 𝒮, isDefinable ζ T₀ P := fun P m => by simpa using zp {P} (by simpa using m)
  have hOneMem : (1 : V a) ∈ Support2 a := fun j => by simp
  have m1 : (1 : V a) ∈ isChartPlace 1000 a := unit_region_subset_puncturedPolydisc (by norm_num) hOneMem
  have hT0Le : T₀ ≤ T := (Nat.self_le_factorial _).trans toPoint2
  have hTLarge : (65536 : ℝ) ≤ T := by exact_mod_cast b
  obtain ⟨𝒬, hQDef⟩ : ∃ 𝒬 : Finset _, 𝒬 = 𝒮.filter fun P => eval2 P (φ 1) ≠ 0 := ⟨_, rfl⟩
  have sub : 𝒬 ⊆ 𝒮 := hQDef ▸ Finset.filter_subset _ _
  have nz : ∀ P ∈ 𝒮, ∀ x ∈ isChartPlace 1000 a, P ∈ 𝒬 ↔ eval2 P (φ x) ≠ 0 := fun P m x hXMem12 => by
    rw [hQDef, Finset.mem_filter, and_iff_right m, Ne, Ne, ← Polynomial.degree_eq_bot, ← Polynomial.degree_eq_bot, (constantLift P (hZeroP P m) 1 m1 x hXMem12).1]
  have hEvalProd : ∀ p, eval2 (∏ P ∈ 𝒬, P) p = ∏ P ∈ 𝒬, eval2 P p := fun p => map_prod (aeval _) _ _
  have hZp := zp 𝒬 sub
  generalize ∏ P ∈ 𝒬, P = Q at hEvalProd hZp
  have hQNonzero : eval2 Q (φ 1) ≠ 0 := by rw [hEvalProd]; exact Finset.prod_ne_zero_iff.2 fun P m => (nz P (sub m) 1 m1).1 m
  have hDegLe : (eval2 Q (φ 1)).natDegree ≤ T₀ := (specialize_natDegree_le _ _).trans hZp.indexWeight
  have hRootsCard : (eval2 Q (φ 1)).roots.toFinset.card ≤ T := ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans (hDegLe.trans hT0Le)
  have hDegEq := Polynomial.degree_eq_natDegree hQNonzero
  generalize (eval2 Q (φ 1)).natDegree = d at hDegLe hDegEq
  have hFactLe : d.factorial ≤ T := (Nat.factorial_le hDegLe).trans toPoint2
  have r1 : (1 : ℝ) < 1 + 1 / T := lt_add_of_pos_right _ (by positivity)
  have hPowLe : (1 + 1 / T : ℝ) ^ d.factorial ≤ 1000 := by
    refine (pow_le_pow_right₀ r1.le hFactLe).trans ((pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp (1 / T))) T).trans ?_)
    rw [← Real.exp_nat_mul, mul_one_div_cancel (by positivity)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  obtain ⟨h, hAnalytic2, hh⟩ := exists_bounded_base_rep a d _ (1 + 1 / T) (fun x => eval2 Q (φ x)) (by positivity)
    (fun i x m => by
      simp only [specialize_coeff]
      exact analyticAt_mvPolynomial_eval2 (analyticAt_pi_iff.1 (c.1.hAnalytic2 x (puncturedPolydisc_mono hPowLe m))) _)
    fun x m => ⟨(constantLift Q hZp x (puncturedPolydisc_mono hPowLe m) 1 m1).1.trans hDegEq, (constantLift Q hZp x (puncturedPolydisc_mono hPowLe m) 1 m1).2⟩
  have hOrd := (ord _ ζ F T o b a c.1.1).1 (Matrix.diagonal fun _ => d.factorial) (1 + 1 / T)
    (fun i j => by rw [Matrix.diagonal_apply]; split_ifs; exacts [hFactLe, T.zero_le])
    (by rw [Matrix.diagonal_map Nat.cast_zero, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 d.factorial_ne_zero)
  rw [funext (mono_diagonal_eq_pow d.factorial)] at hOrd
  have hMapsTo : Set.MapsTo (fun w : V a => w ^ d.factorial) (isChartPlace (1 + 1 / T) a) (isChartPlace 1000 a) := fun w m j => ⟨pow_ne_zero _ (m j).1,
    ((norm_pow _ _).trans_lt (pow_lt_pow_left₀ (m j).2 (norm_nonneg _) d.factorial_ne_zero)).trans_le hPowLe⟩
  have hGrowth40 := o.hundred_le_lam b 1
  have hTwice := o.hundred_le_lam hGrowth40 4
  have hStep := o.hundred_le_lam hTwice 4
  have hComp := c.comp hOrd hMapsTo ((cmp _ ζ F _ o hGrowth40 _ _ _ _ (c.1.mono (o.le 1 T) le_rfl)).2.2.1 _ _ _ hOrd.1 hMapsTo)
  have hRootRange : ∀ P ∈ 𝒬, ∀ w ∈ isChartPlace (1 + 1 / T) a, ∀ Y, (eval2 P (φ (w ^ d.factorial))).eval Y = 0 → Y ∈ Set.range (h w) := fun P m w hWMem14 Y z =>
    ((hh w hWMem14).2 Y).1 (by rw [hEvalProd, Polynomial.eval_prod]; exact Finset.prod_eq_zero m z)
  have co : ∀ P ∈ 𝒬, ∀ i, (∀ w ∈ isChartPlace (1 + 1 / T) a, (eval2 P (φ (w ^ d.factorial))).eval (h w i) = 0) ∨
      ∀ w ∈ isChartPlace (1 + 1 / T) a, (eval2 P (φ (w ^ d.factorial))).eval (h w i) ≠ 0 := fun P m => by
    have e : ∀ w ∈ isChartPlace (1 + 1 / T) a, (Finset.univ.filter fun i => (eval2 P (φ (w ^ d.factorial))).eval (h w i) = 0).card =
        (eval2 P (φ (w ^ d.factorial))).roots.toFinset.card := fun w hWMem14 => by
      rw [← Finset.card_image_of_injective _ (hh w hWMem14).1]
      congr 1
      ext Y
      rw [Multiset.mem_toFinset, Polynomial.mem_roots ((nz P (sub m) _ (hMapsTo hWMem14)).1 m), Finset.mem_image]
      exact ⟨fun ⟨i, p, q⟩ => q ▸ (Finset.mem_filter.1 p).2, fun z => (hRootRange P m w hWMem14 Y z).imp fun i q =>
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [q]; exact z⟩, q⟩⟩
    refine zero_or_nonzero_of_const_zero_count isPreconnected_puncturedPolydisc (g := fun i w => (eval2 P (φ (w ^ d.factorial))).eval (h w i)) (fun i w hWMem14 => ?_) fun w hWMem14 w' hEq =>
      (e w hWMem14).trans ((constantLift P (hZeroP P (sub m)) _ (hMapsTo hWMem14) _ (hMapsTo hEq)).2.trans (e w' hEq).symm)
    simp only [eval_generic_fiber]
    refine (analyticAt_mvPolynomial_eval2 (fun j => ?_) P).continuousAt.continuousWithinAt
    cases j
    exacts [analyticAt_pi_iff.1 (hAnalytic2 w hWMem14) i, analyticAt_pi_iff.1 (hComp.1.hAnalytic2 w hWMem14) _]
  have hExistsP : ∀ i, ∃ P ∈ 𝒮, ∀ w ∈ isChartPlace (1 + 1 / T) a, (eval2 P (φ (w ^ d.factorial))).eval (h w i) = 0 ∧
      (eval2 P (φ (w ^ d.factorial))).derivative.eval (h w i) ≠ 0 := fun i => by
    have m0 : (1 : V a) ∈ isChartPlace (1 + 1 / T) a := unit_region_subset_puncturedPolydisc r1 hOneMem
    have z := ((hh 1 m0).2 _).2 ⟨i, rfl⟩
    rw [hEvalProd, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at z
    obtain ⟨P, m, hMin⟩ := (𝒬.filter fun P => (eval2 P (φ (1 ^ d.factorial))).eval (h 1 i) = 0).exists_min_image
      (fun P => (eval2 P (φ (1 ^ d.factorial))).natDegree) (z.imp fun _ => Finset.mem_filter.2)
    obtain ⟨m, z⟩ := Finset.mem_filter.1 m
    have d0 := (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root ((nz P (sub m) _ (hMapsTo m0)).1 m) z)).ne'
    have m' := (nz _ (cl P (sub m) _ d0) _ (hMapsTo m0)).2 fun e => d0 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero ((derivative_generic_fiber _ _).trans e))
    refine ⟨P, sub m, fun w hWMem14 => ⟨(co P m i).resolve_right (fun q => q 1 m0 z) w hWMem14, ?_⟩⟩
    rw [derivative_generic_fiber]
    refine (co _ m' i).resolve_left (fun q => ?_) w hWMem14
    have := hMin _ (Finset.mem_filter.2 ⟨m', q 1 m0⟩)
    rw [← derivative_generic_fiber] at this
    exact this.not_gt (Polynomial.natDegree_derivative_lt d0)
  choose P hPMem12 hP using hExistsP
  have hTLe : T ≤ F^[4] (F^[1] T) := (o.le 1 T).trans (o.le 4 _)
  have hFinal := (cmp _ ζ F _ o hTwice _ _ _ _ hComp.1).2.2.2.2 _ (hRootsCard.trans hTLe) h P hAnalytic2 fun i => ⟨(hZeroP _ (hPMem12 i)).mono (hT0Le.trans hTLe), hP i⟩
  obtain ⟨N, hN, a', ψ, hψ, hRef⟩ := ref _ ζ F T o b a c.1.1
  have e : F^[69] (F^[4] (F^[4] (F^[4] (F^[1] T)))) = F^[82] T := by rw [iterate_iterate_eq_add, iterate_iterate_eq_add, iterate_iterate_eq_add, iterate_iterate_eq_add]
  refine RestrictsWithDiagonal.of_finite_cover2 (R := F^[82] T) (T := fun i => {p | Fin.tail p ∈ ((φ ∘ fun w => w ^ d.factorial) ∘ ψ i) '' Support2 (a' i)}) (fun i => ?_)
    (o.mono T (by omega)) ?_ ?_
  · obtain ⟨hPsiBound9, hSecond, -⟩ := hψ i
    have hMono := hPsiBound9.1.mono ((o.le 4 _).trans (o.le 4 _)) le_rfl
    rw [← e]
    refine uniform_charts_of_root_branches cmp fb o (o.hundred_le_lam hStep 4) (hComp.comp hPsiBound9 hSecond ((cmp _ ζ F _ o hStep _ _ _ _ (hComp.1.mono (o.le 4 _) le_rfl)).2.2.1 _ _ _ hMono hSecond))
      ((cmp _ ζ F _ o hStep _ _ _ _ hFinal).2.2.1 _ _ _ hMono hSecond) (fun x m => (hh _ (hSecond m)).1) fun P m => ?_
    by_cases q : P ∈ 𝒬
    · exact .inr ⟨fun x hXMem12 => hRootRange P q _ (hSecond hXMem12), fun j => (co P q j).imp (fun z x hXMem12 => z _ (hSecond hXMem12)) fun z x hXMem12 => z _ (hSecond hXMem12)⟩
    · exact .inl fun x hXMem12 => not_not.1 fun z => q ((nz P m _ (hMapsTo (hSecond hXMem12))).2 z)
  · rw [Fintype.card_fin]
    exact (mul_le_iterate_one o (o.hundred_le_lam b 82) (hN.trans (o.mono T (by omega))) le_rfl).trans_eq (iterate_iterate_eq_add F 1 82 T)
  · rintro p ⟨x, m, q⟩
    choose w hw using fun j => IsAlgClosed.exists_pow_nat_eq (x j) d.factorial_pos
    obtain ⟨i, v, mv, e⟩ := hRef w fun j => ⟨fun z => (m j).1 (by rw [← hw, z, zero_pow d.factorial_ne_zero]),
      (pow_le_one_iff_of_nonneg (norm_nonneg _) d.factorial_ne_zero).1 (by rw [← norm_pow, hw]; exact (m j).2)⟩
    exact ⟨i, v, mv, (congrArg φ (funext fun j => (congrArg (fun u : V a => u j ^ d.factorial) e).trans (hw j))).trans q⟩

theorem exists_pderiv_closed_family_bounded_prod (o : AdmissibleGrowthFunction ζ F) (b : ScaleAtLeast65536 T) (l : r ≤ T) : ∃ 𝒮 : Finset (MvPolynomial (Option (Fin r)) ℂ),
    (∀ Q, isDefinable ζ T Q → rename (finSuccEquiv r) Q ∈ 𝒮) ∧ (∀ P ∈ 𝒮, ∀ p, (eval2 P p).natDegree ≠ 0 → pderiv none P ∈ 𝒮) ∧
      ∀ 𝒬 ⊆ 𝒮, isDefinable ζ (F^[3] T) (∏ P ∈ 𝒬, P) := by
  have hGrowth40 := o.hundred_le_lam b 1
  have u := o.le 1 T
  have r1 := succ_le_iterate_one o b l
  have hL : ∀ j ≤ T, AlgebraicHeight.scale2^[3] (F^[1] T) * T ^ j ≤ A 2 (F^[1] T) := fun j h => Setup6.segmentProfile hGrowth40 (AlgebraicHeight.iterate_le_A_one_of_large hGrowth40) (Setup6.scale2 hGrowth40 (j := 0) u (h.trans u))
  obtain ⟨S, cS, hS⟩ := finite_bounded_zeta_polys (ζ := ζ) (κ := Option (Fin r)) (Setup6.hundred_le_lam hGrowth40 (j := 2)) le_rfl
    (by rw [Fintype.card_option, Fintype.card_fin]; exact Setup6.ad hGrowth40 (Setup6.standardProductBasis (o.parameter_count_le_iterate_succ 0 T)) (Setup6.standardProductBasis r1))
  rw [Setup6.A_comp_eq_add] at cS
  have mk : ∀ P, (∃ j ≤ T, HasBoundedPolynomialLift ζ T (AlgebraicHeight.scale2^[3] (F^[1] T) * T ^ j) P ∧ ∀ p, (eval2 P p).natDegree + j ≤ T) → P ∈ S.filter fun P =>
      ∃ j ≤ T, HasBoundedPolynomialLift ζ T (AlgebraicHeight.scale2^[3] (F^[1] T) * T ^ j) P ∧ ∀ p, (eval2 P p).natDegree + j ≤ T := fun P ⟨j, h, z⟩ =>
    Finset.mem_filter.2 ⟨(hS P).2 (z.1.to_uniform_bound (Setup6.standardProductBasis u) (hL j h)), j, h, z⟩
  refine ⟨_, fun Q h => mk _ ?_, fun P m p d => mk _ ?_, fun 𝒬 sub => ?_⟩
  · have z := (h.lift_bound o (k := 0) u (by rw [Fintype.card_fin]; exact r1)).rename (finSuccEquiv r)
    exact ⟨0, T.zero_le, by rw [pow_zero, mul_one]; exact z, fun p => (specialize_natDegree_le _ p).trans z.indexWeight⟩
  · obtain ⟨j, -, z, q⟩ := (Finset.mem_filter.1 m).2
    have := q p
    refine ⟨j + 1, by omega, by rw [pow_succ, ← mul_assoc]; exact z.pderiv2 none, fun p' => ?_⟩
    have := q p'
    have := Polynomial.natDegree_derivative_le (eval2 P p')
    rw [← derivative_generic_fiber]
    omega
  · have z := HasBoundedPolynomialLift.abelianProd (ζ := ζ) (d := fun _ => T) (L := fun _ => A 2 (F^[1] T)) (p := fun P => P) 𝒬 fun P m =>
      (Finset.mem_filter.1 (sub m)).2.elim fun j h => h.2.1.mono le_rfl (hL j h.1)
    have n := (Finset.card_le_card (sub.trans (Finset.filter_subset _ _))).trans cS
    have e : F^[1] (F^[1] T) ≤ F^[3] T := (iterate_iterate_eq_add F 1 1 T).trans_le (o.mono T (by omega))
    rw [Finset.sum_const, Finset.prod_const, smul_eq_mul] at z
    exact z.to_uniform_bound ((le_iterate_one_of_le_ack o (Setup6.segmentProfile hGrowth40 n (Setup6.standardProductBasis u))).trans e) ((le_iterate_one_of_le_ack o (Setup6.scale2 hGrowth40 (Setup6.up le_rfl) n)).trans e)

theorem vanishing_pattern_induction_step (cmp : HolomorphicCoordinateHeightComparison) (ref : SmallDiameterChartRefinement) (ord : EigenDecomposition) (consequence_of_common_and_shared : FiberDegreeAndRootCountInvariance) (exists_bounded_base_rep : ExistsBoundedBaseRep) (fb : GraphAvoidanceCharts2) : VanishingPatternInductionStep := fun s ζ F R R₁ r o b l u hArg => by
  obtain ⟨𝒮, h1, h2, h3⟩ := exists_pderiv_closed_family_bounded_prod o b l
  have hHundred := o.hundred_le_lam b 3
  have hGrowth40 : ScaleAtLeast65536 R₁ := le_trans (o.hundred_le_lam b 5) u
  have toPoint2 : (F^[3] R).factorial ≤ R₁ := ((le_iterate_one_of_le_ack o (Setup6.toPoint2 hHundred (j := 0) le_rfl)).trans_eq (iterate_iterate_eq_add F 1 3 R)).trans ((o.mono R (by omega)).trans u)
  refine hArg.of_maps_to_and_preimage_restrictions (R₁ := F^[83] R₁) Fin.tail (Set.mapsTo_univ _ _) (fun a φ c q => ?_) (o.mono R₁ (by omega))
    (((mul_le_iterate_one o (o.hundred_le_lam hGrowth40 83) (o.le 83 R₁) le_rfl).trans_eq (iterate_iterate_eq_add F 1 83 R₁)).trans (o.mono R₁ (by omega)))
  refine (restricts_with_uniform_fiber_vanishing cmp ref ord exists_bounded_base_rep fb o hGrowth40 c toPoint2 h2 h3 fun Q z x m x' m' => consequence_of_common_and_shared _ ζ F _ o hHundred r (l.trans (o.le 3 R)) Q z _ _ fun P hP2 => ?_).mono
    le_rfl (fun p m => m.2) fun a' ψ _ g Q z => ?_
  · rw [iterate_iterate_eq_add] at hP2
    exact (q P hP2).elim (fun h => iff_of_true (h x m) (h x' m')) fun h => iff_of_false (h x m) (h x' m')
  · have e : ∀ p : V (r + 1), (eval2 (rename (finSuccEquiv r) Q) (Fin.tail p)).eval (p 0) = eval p Q := fun p => by
      rw [eval_generic_fiber, eval_rename]
      congr 2
      funext i
      induction i using Fin.cases <;> simp [Fin.tail]
    simpa only [e] using g _ (h1 Q z)

theorem leadingCoefficientSpace (st : VanishingPatternInductionStep) : UnitDetCoveringMatrices := fun s ζ F R r o b l => by
  induction r generalizing R with
  | zero =>
    refine (RestrictsWithDiagonal.one2 (φ := id) (Q := HasConstantVanishingPattern ζ R) ⟨⟨l, l, 0, l, id, ⟨analyticOnNhd_id, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩,
      fun _ _ => Function.injective_of_subsingleton _⟩ (fun Q _ => ?_) (le_trans (by norm_num) b)).mono le_rfl fun p _ => ⟨p, fun i => i.elim0, rfl⟩
    exact (em (eval 0 Q = 0)).imp (fun h x _ => Subsingleton.elim 0 x ▸ h) fun h x _ => Subsingleton.elim 0 x ▸ h
  | succ r ih =>
    have l' : r ≤ R := by omega
    have := st s ζ F R _ r o b l' (o.le _ _) (ih _ (o.hundred_le_lam b 5) (l'.trans (o.le 5 R)))
    rwa [iterate_iterate_eq_add, iterate_iterate_eq_add, show 110 + 115 * r + 5 = 115 * (r + 1) by omega] at this
end PureShimuraBounds2.HeightSizeComparisons.ThetaGraphInputTransfer
