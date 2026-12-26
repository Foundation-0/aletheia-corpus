/- Reading edition
Derives nonconstant analytic solution curves with pairwise algebraically dependent
auxiliary coordinates from counting hypotheses and verifies analyticity of mixed theta
coordinates.
-/

import P.SpecialSubvarieties.T.ThetaParametrizationAndCountingInputs
import P.SpecialSubvarieties.F.FactorialLevelDivisibility
import P.AdditionalResults.A.AnalyticBranchWitnessConstruction
import P.AdditionalResults.W.WeierstrassDivisionInstantiation
import P.MixedShimura.C.CountingAnalyticGermsSlices
import P.Siegel.S.SymmetricCoordinatesAndMatrixCalculus
import P.AdditionalResults.D.DifferentialAlgebraOfFunctionSpans

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace ZilberPink3.C.SmallPointGapAndCounting
open Filter Topology PfaffianCounting MvPolynomial
open GrowthBounds (ComplexDegreeBound ComplexDegreeClosureRules ComplexFunction)
open GrowthBounds.C (hKDLeW elim exists_analytic_curve_selection toFiltration_smul2 exists_finset_same_zero_locus weierstrass_division_holds)

theorem exists_polynomial_of_mem_empty_span_pow {ι : Type} (D : ℕ) : ∀ f ∈ W ([] : List (hasGraphSizeBound ι)) ^ D,
    ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f x := by
  have ad : ∀ (D : ℕ) (f f' : hasGraphSizeBound ι), (∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f x) →
      (∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f' x) →
      ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = (f + f') x :=
    fun D f f' ⟨F, a, b⟩ ⟨F', a', b'⟩ => ⟨F + F', (totalDegree_add _ _).trans (max_le a a'), fun x => by simp [b, b']⟩
  induction D with
  | zero =>
    intro f hf
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (pow_zero (W ([] : List (hasGraphSizeBound ι))) ▸ hf)
    exact ⟨C y, by simp, fun x => by simp⟩
  | succ D ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun m hm n hn => ?_) (ad _)
    obtain ⟨F, a, b⟩ := ih m hm
    obtain ⟨F', a', b'⟩ : ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ 1 ∧ ∀ x, eval x F = n x := by
      induction hn using Submodule.span_induction with
      | mem u hu =>
        rcases hu with (rfl | ⟨i, rfl⟩) | h
        exacts [⟨1, by simp, fun x => by simp⟩, ⟨X i, by simp, fun x => by simp⟩, absurd h (by simp)]
      | zero => exact ⟨0, by simp, fun x => by simp⟩
      | add u v _ _ p q => exact ad _ _ _ p q
      | smul c u _ p =>
        obtain ⟨F, a, b⟩ := p
        exact ⟨c • F, (totalDegree_smul_le _ _).trans a, fun x => by simp [b]⟩
    exact ⟨F * F', (totalDegree_mul _ _).trans (add_le_add a a'), fun x => by simp [b, b']⟩

section
variable {I A B N ν : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype N] {ψ : N → (A → ℂ) × (B → ℂ) → ℂ}

variable (ψ) in
def HasAnalyticArc (v : A → ℂ) (p : B → ℂ) : Prop := ∃ (d : ℂ → A → ℂ) (ζ : ℂ → B → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧
  ζ 0 = p ∧ d 0 = v ∧ (¬ ∀ᶠ s in 𝓝 0, ζ s = p) ∧ (∀ᶠ s in 𝓝 0, ∀ n, ψ n (d s, ζ s) = 0) ∧
  ∀ e e', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 0, eval ![d s e, d s e'] H = 0

theorem analytic_curve_of_failed_isolation (wd : hKDLeW) {y : (I → ℝ) → B → ℂ} (theta_mem_projective_cone : Continuous y) (y2 : y.Injective) {G : hasGraphSizeBound (A ⊕ I)}
    {p : A ⊕ I → ℝ} (h1 : ∀ n, AnalyticAt ℂ (ψ n) (fun a => p (.inl a), y (p ∘ .inr)))
    (h3 : ∀ x, G x = 0 → ∀ n, ψ n (fun a => x (.inl a), y (x ∘ .inr)) = 0)
    (h : ¬ EffectiveModularRelations.LocallyRigidOutside G (Finset.univ.map .inl) p) : HasAnalyticArc ψ (fun a => p (.inl a)) (y (p ∘ .inr)) := by
  obtain ⟨H, hH⟩ := not_forall.1 h
  have := frequently_iff_neBot.1 (not_eventually.1 hH)
  obtain ⟨U, hU⟩ := @Ultrafilter.exists_le _ _ this
  have u1 := eventually_iff.2 (le_principal_iff.1 (hU.trans inf_le_right))
  have hULe := hU.trans inf_le_left
  obtain ⟨t, ht⟩ := (u1.mono fun x c => of_not_imp (not_of_not_imp c)).choice
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.1 (u1.mono fun x c => Function.ne_iff.1 (y2.ne (a₁ := x ∘ .inr)
    (a₂ := p ∘ .inr) fun e => not_of_not_imp (not_of_not_imp c) (by
      rintro (i | i) hi
      exacts [absurd (by simp) hi, congrFun e i])))
  choose R r1 r2 using fun e : A × A => elim U t (fun x i => x (.inl (![e.1, e.2] i))) (fun i => H (.inl (![e.1, e.2] i)))
    fun i => ht.mono fun x c => c _ (by simp)
  have c := fun o => analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : A ⊕ B → ℂ))) o
  have a1 := fun a => (analyticAt_const (v := (p (.inl a) : ℂ))).add (c (.inl a))
  have a2 := (analyticAt_const (v := y (p ∘ .inr))).add (analyticAt_pi_iff.2 fun b => c (.inr b))
  obtain ⟨γ, g1, g2, hComp10, hComp11⟩ := exists_analytic_curve_selection wd (A ⊕ B) (N ⊕ A × A) (fun i z => i.elim
    (fun n => ψ n (fun a => p (.inl a) + z (.inl a), y (p ∘ .inr) + fun b => z (.inr b))) fun e => eval (fun i =>
        (p (.inl (![e.1, e.2] i)) : ℂ) + z (.inl (![e.1, e.2] i))) (R e)) (fun z => z (.inr j)) (by
      rintro (n | e)
      exacts [(h1 n).comp_of_eq ((analyticAt_pi_iff.2 a1).prod a2) (Prod.ext (funext fun _ => add_zero _) (add_zero _)),
        (AnalyticOnNhd.eval_mvPolynomial (R e) _ trivial).comp (analyticAt_pi_iff.2 fun i => a1 _)]) (c _)
    (Tendsto.frequently (f := fun x : A ⊕ I → ℝ => Sum.elim (fun a => (x (.inl a) : ℂ) - p (.inl a))
      (y (x ∘ .inr) - y (p ∘ .inr))) (Tendsto.mono_left (Continuous.tendsto' (continuous_pi (by
        rintro (a | b) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply] <;> fun_prop)) p 0 (by
          ext o; cases o <;> simp)) hULe) (((u1.and hj).and (eventually_all.2 r2)).mono fun x c => ⟨sub_ne_zero.2 c.1.2, by
      have := h3 x (of_not_imp c.1.1)
      rintro (n | e) <;> simp only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel]
      exacts [this n, c.2 e]⟩).frequently)
  refine ⟨_, _, (analyticAt_pi_iff.2 a1).comp_of_eq g1 g2, a2.comp_of_eq g1 g2, by ext; simp [g2], by ext; simp [g2],
    fun d => hComp11 (d.mono fun s e => add_eq_left.1 (congrFun e j)), (eventually_all.2 hComp10).mono fun s d n => d (.inl n),
      fun e e' => ⟨R (e, e'), r1 _, (hComp10 (.inr (e, e'))).mono
        fun s d => Eq.trans (congrArg (eval · _) (funext fun i => by fin_cases i <;> rfl)) d⟩⟩

theorem count2 [DecidableEq I] [DecidableEq A] (wd : hKDLeW) (al : ThetaAlgebraicityFromTorsion) (closureRules : ComplexDegreeClosureRules) (netParams : EffectiveModularRelations.existsCountingInput) {c S D δ : ℕ} (K : SchemeClass c)
    {L : List (hasGraphSizeBound I)} {y : (I → ℝ) → B → ℂ} (theta_mem_projective_cone : Continuous y) (y2 : y.Injective)
    (h1 : ∀ n d t, AnalyticAt ℂ (ψ n) (d, y t)) (F : ν → ComplexFunction I) (Q : N → MvPolynomial (A ⊕ ν) ℂ)
    (h2 : ∀ k, ComplexDegreeBound L D (F k)) (h3 : ∀ n, (Q n).totalDegree ≤ δ)
    (h4 : ∀ n d t, eval (Sum.elim d fun k => F k t) (Q n) = 0 ↔ ψ n (d, y t) = 0) (D1 : 1 ≤ D) (hD : 2 * (δ * D) ≤ S)
    (ok : K.ok S (L.map (pull (.inr : I → A ⊕ I)))) {T : ℝ} (hT : 1 ≤ T) (P : Finset (I → ℝ)) (v : (I → ℝ) → A → ℤ)
    (hP : ∀ t ∈ P, (∀ n, ψ n (fun a => v t a, y t) = 0) ∧ ∀ a, |(v t a : ℝ)| ≤ T)
    (hc : slotDegree (Fintype.card A + c + 11) S * T ^ (1 / (S : ℝ)) < P.card) :
    ∃ t ∈ P, ∃ t' ∈ P, HasAnalyticArc ψ (fun a => v t' a) (y t) := by
  classical
  by_contra hn
  have mem : ∀ (L' : List (hasGraphSizeBound (A ⊕ I))) (F' : ν → ComplexFunction (A ⊕ I)), (∀ k, ComplexDegreeBound L' D (F' k)) →
      (∑ n, fun x : A ⊕ I → ℝ => ‖eval (Sum.elim (fun a => (x (.inl a) : ℂ)) fun k => F' k x) (Q n)‖ ^ 2) ∈ W L' ^ S :=
    fun L' F' h => sum_mem fun n _ => (al.1 _ L' 0 _).1 S hD (by
      have := ((closureRules _ L' _ 0 _ 0).2.2.1 ((closureRules _ L' D δ 0 0).2.2.2.1 _
        (Sum.elim (fun a (x : A ⊕ I → ℝ) => (x (.inl a) : ℂ)) F') (Q n) (by
          rintro (a | k)
          exacts [(closureRules _ L' D 0 0 0).2.1 (fun x => x (.inl a)) ((al.1 _ L' 0 1).1 D D1 (by
            rw [pow_one]; exact Submodule.subset_span (.inl (.inr ⟨_, rfl⟩)))), h k]) (h3 n))).2.2.2.1
      convert this using 6 with x
      funext o; cases o <;> rfl)
  obtain ⟨G, hG⟩ : ∃ G : hasGraphSizeBound (A ⊕ I), G = ∑ n, fun x : A ⊕ I → ℝ =>
    ‖eval (Sum.elim (fun a => (x (.inl a) : ℂ)) fun k => F k (x ∘ .inr)) (Q n)‖ ^ 2 := ⟨_, rfl⟩
  have g1 : ∀ x, G x = 0 ↔ ∀ n, ψ n (fun a => x (.inl a), y (x ∘ .inr)) = 0 := fun x => by
    rw [hG, Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    simp [h4]
  have hPiecewise : ∀ x p : A ⊕ I → ℝ, (Finset.univ.map .inl).piecewise x p = Sum.elim (x ∘ .inl) (p ∘ .inr) := fun x p => by
    ext o; cases o <;> simp [Finset.piecewise]
  have := netParams c K _ S _ G (Finset.univ.map .inl) T (P.image fun t => Sum.elim (fun a => (v t a : ℝ)) t) ⟨ok, ?_, hT,
    fun p => ?_, Finset.forall_mem_image.2 fun t ht => ⟨(g1 _).2 (by simpa using (hP t ht).1),
      fun l hl => ?_, Finset.forall_mem_image.2 fun t' ht' => ⟨fun _ => by_contra fun d => hn ⟨t, ht, t', ht', ?_⟩,
        fun d => by rw [show t = t' from funext fun i => d (.inr i) (by simp)]⟩⟩⟩
  · rw [Finset.card_image_of_injective (f := fun t => Sum.elim (fun a => (v t a : ℝ)) t) _ fun t t' e =>
      congrArg (· ∘ Sum.inr) e, Finset.card_map,
      Finset.card_univ] at this
    exact hc.not_ge this
  · exact hG ▸ mem _ (fun k x => F k (x ∘ .inr)) fun k =>
      ⟨(al.1 I L 0 D).2.2.1 _ _ _ (h2 k).1, (al.1 I L 0 D).2.2.1 _ _ _ (h2 k).2⟩
  · obtain ⟨H, a, b⟩ := exists_polynomial_of_mem_empty_span_pow S _ (mem [] (fun k _ => F k (p ∘ .inr)) fun k => (closureRules _ [] D 0 0 0).1 _)
    exact ⟨H, a, fun x => by rw [b, hG, hPiecewise, Finset.sum_apply, Finset.sum_apply]; rfl⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hl
    exact ⟨(hP t ht).2 a, _, rfl⟩
  · rw [hPiecewise] at d
    simpa using analytic_curve_of_failed_isolation wd theta_mem_projective_cone y2 (fun n => h1 n _ _) (fun x => (g1 x).1) d

end

open Siegel2 Siegel2.AnalyticUniformization MixedShimura2 Matrix
open GrowthBounds (E Le)

theorem analyticAt_upper_left_block {g r : ℕ} (z : Point3 (g + r)) : AnalyticAt ℂ (fun z : Point3 (g + r) => upperTriangularCoords (tau2 (sym z))) z :=
  analyticAt_pi_iff.2 fun _ => analyticAt_sym_apply analyticAt_id _ _

theorem tau_coords_mem_iff {g r : ℕ} {T : CoordinateFamily (g + r)} (h : T.IsSymm) : upperTriangularCoords (tau2 T) ∈ heightSubmodule g ↔ T ∈ siegelBlockMatrices g r := by
  rw [heightSubmodule, Set.mem_setOf_eq, sym_unsym_of_transpose_eq (A := tau2 T) (h.submatrix _)]
  exact (and_iff_right h).symm

theorem analyticAt_coord (coe : PeriodDomainCompatibility) (theta_series_analytic_derivative : ThetaSeriesAnalyticDerivative) {g r : ℕ} (M : ℕ) {z : Point3 (g + r)} (h : sym z ∈ siegelBlockMatrices g r) (k : PreservesUpper g r M) :
    AnalyticAt ℂ (fun z => MixedShimura2.co M (sym z) k) z := by
  have m : ∀ (n : ℕ) (e : Fin n → Fin (g + r)) (i : Fin n), AnalyticAt ℂ
      (fun z : Point3 (g + r) => ((sym z).submatrix e (Fin.natAdd g) *ᵥ pairIndicator2 k.1) i) z := fun n e i =>
    Finset.analyticAt_fun_sum .univ fun j _ =>
      (analyticAt_sym_apply analyticAt_id (e i) (Fin.natAdd g j)).mul (analyticAt_const (v := pairIndicator2 k.1 j))
  have a := fun a b => (theta_series_analytic_derivative g 1 a b (fun _ => 1) (upperTriangularCoords (tau2 (sym z)), (2 * Real.pi * Complex.I : ℂ) • traceOrthogonalCenter (sym z) *ᵥ pairIndicator2 k.1)
    one_pos ⟨1, fun u => by simp⟩ ((tau_coords_mem_iff h.1).2 h)).1.comp_of_eq ((analyticAt_upper_left_block z).prod
      (analyticAt_pi_iff.2 fun i => (analyticAt_const (v := (2 * Real.pi * Complex.I : ℂ))).mul (m g (Fin.castAdd r) i))) rfl
  simp only [one_mul] at a
  rw [funext fun z => coe g r M (sym z) k (sym_transpose2 z)]
  exact (analyticAt_const.mul ((Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
    (m r (Fin.natAdd g) i)).div_const)).cexp.mul (analyticAt_const.mul (a _ _))

theorem assembly_of_inputs (closureRules : ComplexDegreeClosureRules) (netParams : EffectiveModularRelations.existsCountingInput) (hStep53 : hJCube) : pointCountingAssembly := by
  classical
  intro good coe theta_series_analytic_derivative reduction_from_matrix_bound g M lv r R hFiniteType δ e ι hIota β _ Y S v f Q he hY hf hQ hS hc
  obtain ⟨I, _, _, L, K, τ, s, c1, c2, hFinitenessBranch, slotLabels, widthFactor, hPowerLower, hLowerBound, hC8Le⟩ := reduction_from_matrix_bound g r M _ R (good _ M lv.succ_of_scale_by_q)
    ((GrowthBounds.E_mono_index (by norm_num) M).trans hFiniteType.1) hFiniteType.2
  obtain ⟨F, f1, f2⟩ := exists_finset_same_zero_locus (Set.range f)
  obtain ⟨F', hFSub, hFCard⟩ := exists_finset_same_zero_locus (Set.range Q)
  have hContainsSL : GrowthBounds.ScaleAtLeast65536 (E 8 R) := (lv.large_level.mono ((GrowthBounds.le_E 95 M).trans hFiniteType.1)).E 8
  have hE8LeE9 : E 8 R ≤ E 9 R := GrowthBounds.E_mono_index (by norm_num) R
  generalize E 8 R = b at c1 c2 hLowerBound hC8Le hContainsSL hE8LeE9
  generalize E 9 R = b' at hc hE8LeE9
  obtain ⟨X, x1, hTwoDeltaB, hXRest⟩ : ∃ X, δ + e + Fintype.card ι + b' ≤ X ∧ 2 * (δ * b) ≤ X ∧
      GrowthBounds.slotDegree (Fintype.card ι + 14 + 11) X = GrowthBounds.slotDegree (Fintype.card ι + 40) (δ + e + Fintype.card ι + b') :=
    ⟨GrowthBounds.slotDegree 15 _, GrowthBounds.exponent_le_slotDegree _ _, (Le.mul Le.discriminant_estimates_le_bound (Le.mul (j := 13) (Le.pairSub (by omega)) (Le.pairSub (by omega))))
      (hContainsSL.mono (by omega)), GrowthBounds.tower_comp _ _ _⟩
  have hSymFixed : ∀ t, sym (upperTriangularCoords (τ t)) = τ t := fun t => sym_unsym_of_transpose_eq (widthFactor t).1.1
  choose k hLower8 hPowEq19 using fun n : F => show ∃ k ≤ δ, n.1.IsHomogeneous k by
    obtain ⟨j, hj⟩ := f1 n.2
    exact hj ▸ (hf j).1
  choose! tt ht using fun p hp => hPowerLower p (hS p hp).1
  obtain ⟨_, a1, _, a2, d, ζ, g1, g2, hComp10, hComp11, hG1Spec, hG2Spec, hZetaSpec⟩ := count2 (N := F ⊕ F')
    (ψ := Sum.elim (fun n z => eval (MixedShimura2.co M (sym z.2)) n.1) fun n z => eval (Sum.elim z.1 (pairEntry (sym z.2))) n.1)
    weierstrass_division_holds PfaffianCounting.A.function_span_algebra closureRules netParams K (y := fun t => upperTriangularCoords (τ t)) (continuous_pi fun p => hFinitenessBranch.matrix_elem _ _)
    (fun t t' h => slotLabels ((hSymFixed t).symm.trans ((congrArg sym h).trans (hSymFixed t')))) (by
      rintro (n | n) d t
      · exact (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
          (analyticAt_coord coe theta_series_analytic_derivative M ((hSymFixed t).symm ▸ (widthFactor t).1) i).comp_of_eq analyticAt_snd rfl)
      · refine (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 ?_)
        rintro (i | i)
        exacts [analyticAt_pi_iff.1 analyticAt_fst i, analyticAt_sym_apply analyticAt_snd _ _])
    (Sum.elim (fun i t => s t * MixedShimura2.co M (τ t) i) fun (i : EuclideanPlane (g + r)) t => τ t i.1 i.2)
    (Sum.elim (fun n => rename (.inr ∘ .inl) n.1) fun n => rename (Sum.map id .inr) n.1)
    (by rintro (i | i); exacts [hC8Le i, hLowerBound _ _]) (by
      rintro (n | n) <;> refine (totalDegree_rename_le _ _).trans ?_
      · exact (hPowEq19 n).totalDegree_le.trans (hLower8 n)
      · obtain ⟨j, hj⟩ := hFSub n.2
        exact hj ▸ hQ j) (by
      rintro (n | n) d t <;> simp only [Sum.elim_inl, Sum.elim_inr, eval_rename, hSymFixed]
      · exact (congrArg (· = 0) (toFiltration_smul2 (hPowEq19 n) _ _)).to_iff.trans (mul_eq_zero_iff_left (pow_ne_zero _ (widthFactor t).2))
      · exact (congrArg (eval · n.1 = 0) (funext fun o => by cases o <;> rfl)).to_iff)
    (le_trans (by norm_num) hContainsSL) hTwoDeltaB (c2 _ .inr X (by omega) (by rw [Fintype.card_sum]; omega)) hY (S.image tt)
    (fun t => v (τ t)) (Finset.forall_mem_image.2 fun p hp => ⟨by
      rintro (n | n) <;> simp only [Sum.elim_inl, Sum.elim_inr, hSymFixed] <;> rw [ht p hp]
      · obtain ⟨j, hj⟩ := f1 n.2
        exact hj ▸ (hS p hp).2.1 j
      · obtain ⟨j, hj⟩ := hFSub n.2
        exact hj ▸ (hS p hp).2.2.1 j, (ht p hp).symm ▸ (hS p hp).2.2.2⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans ((congrArg τ h).trans (ht q hq)),
        ← GrowthBounds.slotDegree_eq_head_add, hXRest]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 (by omega)))) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a1
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 a2
  have s0 : sym (ζ 0) = p := by rw [hComp10, hSymFixed, ht p hp]
  obtain ⟨T, d', hScaledLe, hTagCapacity, hIndexCard, hConstrCost, hSizeLe, hFirstBound, hSecondBound⟩ := MixedShimura2.scaleFactor5.germ_extends_to_disk (d₀ := v q) (p := p)
    (Q := fun d T => T ∈ siegelBlockMatrices g r ∧ (∀ k, eval (MixedShimura2.co M T) (f k) = 0) ∧ ∀ l, eval (Sum.elim d (pairEntry T)) (Q l) = 0)
    ⟨d, fun s => sym (ζ s), g1, analyticAt_sym_apply g2, s0, by rw [hComp11, ht q hq], fun h => hG1Spec (h.mono fun s e =>
      (sym_injective (e.trans s0.symm)).trans hComp10), (hG2Spec.and (((analyticAt_upper_left_block _).comp g2).continuousAt.eventually_mem
        ((hStep53 g).1.mem_nhds ((tau_coords_mem_iff (sym_transpose2 _)).2 (s0 ▸ (hS p hp).1.1))))).mono fun s h =>
          ⟨sym_transpose2 _, (tau_coords_mem_iff (sym_transpose2 _)).1 h.2, fun k => f2 _ (fun n => h.1 (.inl n)) _ ⟨k, rfl⟩,
            fun l => hFCard _ (fun n => h.1 (.inr n)) _ ⟨l, rfl⟩⟩, hZetaSpec⟩ one_pos
  exact ⟨p, hp, q, hq, T, d', ⟨fun i => hScaledLe i.1 i.2, fun t ht => (hSecondBound t ht).2.2.1⟩, hTagCapacity, hIndexCard, hConstrCost, hSizeLe, hFirstBound,
    fun t ht => (hSecondBound t ht).2.2.2⟩

end ZilberPink3.C.SmallPointGapAndCounting
