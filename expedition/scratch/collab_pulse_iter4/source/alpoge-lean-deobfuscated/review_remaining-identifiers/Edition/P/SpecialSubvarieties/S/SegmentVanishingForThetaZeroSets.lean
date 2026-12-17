/- Reading edition
Studies parameter segments in a period space, showing polynomial zero conditions transform
under group action and vanishing on a fine grid of points extends to the whole segment.
-/

import P.SpecialSubvarieties.L.LinearParameterSpaceForThetaPoints
import P.MixedShimura.L.LevelGroupActionAndDimensionLemmas
import P.AdditionalResults.P.PolynomialGrowthPredicate

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.ProjectiveVarieties2
open Matrix Complex MvPolynomial Filter Topology
open Siegel2 MixedShimura2 Siegel2.ThetaAndLieBounds.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}

def coordinateZeroLocus (M : ℕ) (P : MvPolynomial (PreservesUpper g r M) ℂ) : Set (W g r) := {w | ∃ T, IsTranslationBound w T ∧ eval (MixedShimura2.co M T) P = 0}

theorem IsTranslationBound.eq (h1 : coefficientNorm2) (hLevelProps : MixedCoordinateStatement) {w : W g r} {ε : ℝ} (c : IsStrictlyPositiveForm ε w.1) {T T'} (h : IsTranslationBound w T) (h' : IsTranslationBound w T') : T' = T := by
  rw [← ((hLevelProps g r).1 T h.1).1, ← ((hLevelProps g r).1 T' h'.1).1, h.2.2.1, h'.2.2.1, h.2.2.2, h'.2.2.2,
    eq_of_real_parts_commute h1 h.2.1.1 h'.2.1.1 (commute_of_commute h1 c h.2.1 h'.2.1.2)]

theorem eventually_isSymm_imp_mem_siegelBlockMatrices {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) : ∀ᶠ T' in 𝓝 T, T'ᵀ = T' → T' ∈ siegelBlockMatrices g r :=
  ((((continuous_id.matrix_submatrix (Fin.castAdd r) (Fin.castAdd r)).matrix_map continuous_im).tendsto T).eventually
    (eventually_pos_def_of_symmetric h.2.2)).mono fun _ k s => ⟨s, IsSymm.submatrix s _, k ((IsSymm.submatrix s _).map _)⟩

theorem analytic_at_eval_coordinates (b1 : hBOne) (P : MvPolynomial (PreservesUpper g r M) ℂ) {α : Type} [NormedAddCommGroup α] [NormedSpace ℂ α]
    {F : α → CoordinateFamily (g + r)} {x : α} (hF : ∀ i j, AnalyticAt ℂ (fun y => F y i j) x) (h : F x ∈ siegelBlockMatrices g r) :
    AnalyticAt ℂ (fun y => eval (MixedShimura2.co M (F y)) P) x :=
  (AnalyticOnNhd.eval_mvPolynomial P _ trivial).comp (f := fun y => MixedShimura2.co M (F y)) (analyticAt_pi_iff.2 fun _ =>
    (((b1 g r).1 _ h).2.2.1 _).comp (f := fun y i j => F y i j) (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (hF i)))

theorem exists_homogeneous_transform_zero_iff {𝒯} (b : ThetaFamilyStructure g r M 𝒯) {γ : SubFamily (g + r)} (h : FixesLowVectors γ) {P : MvPolynomial (PreservesUpper g r M) ℂ} {e : ℕ}
    (hP : P.IsHomogeneous e) : ∃ P' : MvPolynomial (PreservesUpper g r M) ℂ, P'.IsHomogeneous e ∧ ∀ T ∈ siegelBlockMatrices g r,
      act2 γ.1 T ∈ siegelBlockMatrices g r → (eval (MixedShimura2.co M (act2 γ.1 T)) P' = 0 ↔ eval (MixedShimura2.co M T) P = 0) := by
  obtain ⟨n, n0, H⟩ := b.mono
  obtain ⟨π, ζ, z, -, H⟩ := H γ h
  refine ⟨aeval (fun k => C (ζ k)⁻¹ * X (k.1, π k.1 k.2)) P, by
    simpa using hP.aeval _ fun k => (isHomogeneous_X ℂ _).C_mul _, fun T hT hT' => ?_⟩
  obtain ⟨s, -, hs⟩ := H T hT
  obtain ⟨c, hc⟩ := (b.off _ hT').2 none
  have s0 : s ≠ 0 := fun e => hc (by simpa [e] using hs (none, (π none).symm c))
  rw [← mul_eq_zero_iff_left (b := eval _ P) (pow_ne_zero e s0), ← eval_smul_of_homogeneous2 hP, aeval_eq_bind₁, ← aeval_eq_eval, aeval_bind₁,
    aeval_eq_eval]
  refine Eq.congr_left (congrArg (eval · P) (funext fun k => ?_))
  have : ζ k ≠ 0 := fun e => by simpa [e, n0.ne'] using z k
  simp only [map_mul, eval_C, eval_X, aeval_eq_eval, hs, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem isTranslationBound_line_of_two {w u : W g r} {T} {a b : ℝ} (n : a ≠ b) (h : IsTranslationBound (w + a • u) T) (h' : IsTranslationBound (w + b • u) T) (s : ℝ) :
    IsTranslationBound (w + s • u) T := by
  have k : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {x y : V}, x + a • y = x + b • y → y = 0 := fun e =>
    (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 (by rw [sub_smul, add_left_cancel e, sub_self])
  have k1_2 := k (h.2.2.1.symm.trans h'.2.2.1)
  have k2 := k (Matrix.map_injective ofReal_injective (h.2.2.2.symm.trans h'.2.2.2))
  have e : ∀ c : ℝ, hcLe2 (tau2 T) * (w + c • u).1 = (w + c • u).1 * hcLe2 (tau2 T) ↔
      hcLe2 (tau2 T) * w.1 - w.1 * hcLe2 (tau2 T) + c • (hcLe2 (tau2 T) * u.1 - u.1 * hcLe2 (tau2 T)) = 0 := fun c => by
    rw [← sub_eq_zero]
    refine Eq.congr_left ?_
    simp only [Prod.fst_add, Prod.smul_fst, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    module
  have hLower8 := k (((e a).1 h.2.1.2).trans ((e b).1 h'.2.1.2).symm)
  exact ⟨h.1, ⟨h.1.2, (e s).2 (by simpa [hLower8] using (e a).1 h.2.1.2)⟩, by simpa [k1_2] using h.2.2.1, by
    simpa [k2] using h.2.2.2⟩

variable (f : ThetaAndLieBounds.Frame) (hLevelProps : MixedCoordinateStatement) (b1 : hBOne) (hTowerInput : GrowthBounds.AnalyticCurveSelection)
include f hLevelProps b1 hTowerInput

theorem segment_in_zero_set_of_local {P : MvPolynomial (PreservesUpper g r M) ℂ} {w u : W g r} {ε : ℝ} (c : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsStrictlyPositiveForm ε (w + s • u).1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : ∀ᶠ s' in 𝓝 s, w + s' • u ∈ coordinateZeroLocus M P) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, w + s • u ∈ coordinateZeroLocus M P := by
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image (f := fun s : ℝ =>
    ((Fintype.card (SymplecticIndex g) : ℝ) - ((w.1 + s • u.1) * (w.1 + s • u.1)).trace) / (2 * ε))
    ((continuous_const.sub (Continuous.matrix_trace (by fun_prop))).div_const _).continuousOn
  let Φ : ℝ × CoordinateFamily g → CoordinateFamily (g + r) := fun p => point2 p.2 (w + p.1 • u).2.1 (local_rules (w + p.1 • u).2.2)
  have hPhiContinuous : Continuous Φ := (hLevelProps g r).2.2.2.2.2.1.comp (f := fun p : ℝ × CoordinateFamily g => (p.2, (w + p.1 • u).2.1,
    local_rules (w + p.1 • u).2.2)) (continuous_snd.prodMk (Continuous.prodMk (by fun_prop)
      (Continuous.matrix_map (by fun_prop) continuous_ofReal)))
  have cm : Continuous (matrixOfCoordinates (G := g + r)) := continuous_matrix fun i j => continuous_apply _
  have K := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_trace_sublevel f.hOneLeL4 b)).inter_right
    (isClosed_eq hPhiContinuous.matrix_transpose hPhiContinuous)).image (f := fun p => Sum.elim (fun _ : Unit => (p.1 : ℂ)) (pairEntry (Φ p)))
    (continuous_pi (by
      rintro (_ | q)
      exacts [continuous_ofReal.comp continuous_fst, hPhiContinuous.matrix_elem _ _]))
  refine Icc_subset_of_accumulation_mem_interior (Z := {s | w + s • u ∈ coordinateZeroLocus M P}) (fun s _ H => ?_) hs h
  refine (zeros_propagate_near_parameter hTowerInput (.inl ()) (U := {x | matrixOfCoordinates x ∈ siegelBlockMatrices g r}) (f := fun x => eval (MixedShimura2.co M (matrixOfCoordinates x)) P) (definingMatrices_cutOut_degree_three w u) K ?_
    (H.mono ?_)).mono fun s' ⟨x, x1, hValueEq, hValueCondition, hPointSpec⟩ => ⟨_, (defining_matrices_iff_segment_relation f.hOneLeL4 hLevelProps w u s' x1).1 (hValueEq ▸ hValueCondition), hPointSpec⟩
  · rintro _ ⟨p, hp, rfl⟩
    have m : Φ p ∈ siegelBlockMatrices g r := ⟨hp.2, by convert hp.1.2.1; ext; simp [Φ, point2]⟩
    exact ⟨analytic_at_eval_coordinates b1 P (fun i j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : HomogeneousMatrixIndex (g + r) => ℂ)
      (.inr (i, j))).analyticAt _) m,
      ((cm.tendsto' _ (Φ p) rfl).eventually (eventually_isSymm_imp_mem_siegelBlockMatrices m)).mono fun y hy z => hy z.2.1⟩
  · rintro s' ⟨⟨T, h1, h2⟩, h3⟩
    have h4 := Set.Ioo_subset_Icc_self h3
    have e : Φ (s', tau2 T) = T := by
      simp only [Φ, ← h1.2.2.1, ← h1.2.2.2]; exact ((hLevelProps g r).1 T h1.1).1
    refine ⟨_, ⟨(s', tau2 T), ⟨⟨h4, h1.1.2, le_trans ((le_div_iff₀' (by linarith [(c s' h4).1])).2
      (mul_assoc 2 ε _ ▸ (c s' h4).rowSchedule f.hOneLeL4 h1.2.1)) (hb ⟨s', h4, rfl⟩)⟩, by
        show (Φ (s', tau2 T))ᵀ = Φ (s', tau2 T)
        rw [e]; exact h1.1.1⟩, rfl⟩, rfl, ?_⟩
    beta_reduce
    rw [e]
    exact ⟨(defining_matrices_iff_segment_relation f.hOneLeL4 hLevelProps w u s' h1.1).2 h1, h2⟩

attribute [local irreducible] GrowthBounds.E GrowthBounds.slotDegree

omit hLevelProps in
theorem segment_subset_zero_locus_of_grid (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (cn : CountingToAnalyticCurve) {R : ℕ} (lv : logT 6 g M) (hGrowth35 : layeredSizeAtMost g r M R) (A : GrowthBounds.Good g M R) {𝒯}
    (b : ThetaFamilyStructure g r M 𝒯) {P : MvPolynomial (PreservesUpper g r M) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (he : e ≤ R) {w u : W g r}
    (c : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsStrictlyPositiveForm 1 (w + s • u).1 ∧ (∀ i j, |(w + s • u).1 i j| ≤ R) ∧
      (∀ i j, |(w + s • u).2.1 i j| ≤ R) ∧ ∀ i j, |(w + s • u).2.2 i j| ≤ R) {Q : ℕ} (hQ : GrowthBounds.E 14 R ≤ Q)
    (h : ∀ k : ℕ, k ≤ Q * Q → w + (k / (Q * Q : ℕ) : ℝ) • u ∈ coordinateZeroLocus M P) : ∀ s ∈ Set.Icc (0 : ℝ) 1, w + s • u ∈ coordinateZeroLocus M P := by
  classical
  have hLevelProps := l.hSymmetricInput
  obtain ⟨hR, hκ⟩ := GrowthBounds.large_base_and_genus_le_of_growth A
  obtain ⟨Γ, g1, g2⟩ := exists_finite_reducing_set f l.hOptimalInput hLevelProps (A.mono (GrowthBounds.le_E 1 R)) (GrowthBounds.le_E_of_le 1 ((Nat.le_add_left r g).trans hGrowth35.2))
  rw [GrowthBounds.E_comp] at g1
  obtain ⟨C, hC, c1⟩ : ∃ C, C = GrowthBounds.slotDegree (Fintype.card Unit + 40) (R + 2 + Fintype.card Unit + GrowthBounds.E 9 R) ∧
      Γ.card * C ≤ Q := ⟨_, rfl, le_trans (GrowthBounds.le_E_succ_of_Le (k := 13) hR ((GrowthBounds.Le.pairSub g1).mul fun h =>
    (GrowthBounds.tower_mono_height (by simp) _).trans (GrowthBounds.tower_mono_base 98 (GrowthBounds.le_E_succ_of_Le (k := 12) hR (by
      rw [Fintype.card_unit]; have := GrowthBounds.le_E 12 R; have := GrowthBounds.up (k := 12) (le_refl (GrowthBounds.E 9 R)); repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound))))) hQ⟩
  have hQPos : 0 < Q := lt_of_lt_of_le (show 0 < 65536 by norm_num) ((hR.E 14).mono hQ)
  have hQMulQPos : 0 < Q * Q := Nat.mul_pos hQPos hQPos
  obtain ⟨N, hN⟩ : ∃ N, N = Q * Q := ⟨_, rfl⟩
  rw [← hN] at h hQMulQPos
  have hCastNPos : (0 : ℝ) < N := Nat.cast_pos.2 hQMulQPos
  have I : ∀ k : ℕ, k ≤ N → (k / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k hk =>
    ⟨div_nonneg k.cast_nonneg hCastNPos.le, div_le_one_of_le₀ (Nat.cast_le.2 hk) hCastNPos.le⟩
  choose! T t1 t2 using h
  choose! γ a1 a2 a3 using fun k (hk : k ≤ N) => g2 (T k) (t1 k hk).1 (by
    have k1_2 := (c _ (I k hk)).1.rowSchedule f.hOneLeL4 (t1 k hk).2.1
    have k2 := (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _
      fun i _ => abs_mul_entry_le_card_mul (c _ (I k hk)).2.1 (c _ (I k hk)).2.1 i i))
    have hLower8 := ((f.hOneLeL4 g).1 _ (t1 k hk).1.2).2.2.1.posSemidef.trace_nonneg
    rw [nsmul_eq_mul, Finset.card_univ] at k2
    refine le_trans ?_ ((add_le_add_right k2 (Fintype.card (SymplecticIndex g))).trans (GrowthBounds.real_le_E_one_of_abs_le hR (by
      simp only [Fintype.card_sum, Fintype.card_fin]; have := le_refl R; repeat' first | exact GrowthBounds.Le.pairSub (by with_reducible assumption) | exact GrowthBounds.AbsLe.mkLabeled (by with_reducible assumption) (by positivity) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.AbsLe.splitting_map | apply GrowthBounds.AbsLe.add | apply GrowthBounds.AbsLe.mul | apply GrowthBounds.AbsLe.pow | apply GrowthBounds.AbsLe.isBetweenAt_of_affine | apply GrowthBounds.AbsLe.sub2 | apply GrowthBounds.AbsLe.abs2 | apply GrowthBounds.AbsLe.valuation_derivation_le_of_over | apply GrowthBounds.AbsLe.inv_mul2 | apply GrowthBounds.AbsLe.inv_pow2 | apply GrowthBounds.AbsLe.inv_div2) | exact GrowthBounds.Le.discriminant_estimates_le_bound | exact GrowthBounds.AbsLe.discriminant_estimates_le_bound)))
    exact le_trans (by linarith! [hLower8]) (k1_2.trans_eq (sub_eq_add_neg _ _)))
    (fun i j => (t1 k hk).2.2.1 ▸ GrowthBounds.real_le_E_of_le_base 1 ((c _ (I k hk)).2.2.1 i j))
    fun i j => (t1 k hk).2.2.2 ▸ GrowthBounds.real_le_E_of_le_base 1 ((c _ (I k hk)).2.2.2 i j)
  obtain ⟨δ, -, hδ⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Finset.range (N + 1)) (t := Γ)
    (f := γ) (n := C * Q) (fun k hk => a1 k (Finset.mem_range_succ_iff.1 hk)) (by
      rw [Finset.card_range, hN, ← mul_assoc]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ c1))
  generalize hS : (Finset.range (N + 1)).filter (γ · = δ) = S at hδ
  replace hS : ∀ k ∈ S, k ≤ N ∧ FixesLowVectors δ ∧ JordanSl2Decomposition (act2 δ.1 (T k)) := fun k hk => by
    obtain ⟨x, rfl⟩ := Finset.mem_filter.1 (hS ▸ hk)
    have := Finset.mem_range_succ_iff.1 x
    exact ⟨this, a2 k this, a3 k this⟩
  obtain ⟨k₀, hIndexMem⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hδ)
  have i := (hS _ hIndexMem).2.1
  by_cases inj : Set.InjOn (fun k => act2 δ.1 (T k)) S
  swap
  · simp only [Set.InjOn, not_forall] at inj
    obtain ⟨k, hk, k', hk', e, n⟩ := inj
    have := congrArg (act2 δ⁻¹.1) e
    rw [arithmetic_action_inv_apply2 G l i (t1 k (hS k hk).1).1, arithmetic_action_inv_apply2 G l i (t1 k' (hS k' hk').1).1] at this
    exact fun s _ => ⟨_, isTranslationBound_line_of_two (by simpa [div_left_inj' hCastNPos.ne'] using n) (t1 k (hS k hk).1)
      (this ▸ t1 k' (hS k' hk').1) s, t2 k (hS k hk).1⟩
  obtain ⟨w', u', mv⟩ := move f l.hOptimalInput hLevelProps i w ((N : ℝ)⁻¹ • u)
  simp only [smul_smul, ← div_eq_mul_inv] at mv
  obtain ⟨P', p1, p2⟩ := exists_homogeneous_transform_zero_iff b i hP
  have back : ∀ (s : ℝ), ∀ T' ∈ siegelBlockMatrices g r, DefiningMatrices w' u' s T' → ∃ T₀, T' = act2 δ.1 T₀ ∧ IsTranslationBound (w + (s / N) • u) T₀ :=
    fun s T' m q => by
      have m' := arithmeticAction_mem_of_terms G l (fixes_low_inv l i) m
      have e := arithmetic_action_inv_apply2 G l (fixes_low_inv l i) m
      rw [inv_inv] at e
      exact ⟨_, e.symm, (mv s _ m').1 (e.symm ▸ (defining_matrices_iff_segment_relation f.hOneLeL4 hLevelProps _ _ s m).1 q)⟩
  choose! κ hPrimeMem5 hGammaLe using fun p (hp : p ∈ S.image fun k => act2 δ.1 (T k)) => Finset.mem_image.1 hp
  obtain ⟨p, -, p', hp, T', d, r1, r2, hImageEq, hMapSpec, -, ⟨z, hZMem, hZSpec⟩, hConstructionSpec⟩ := cn g M lv r R hGrowth35 R 2 Unit
    {F : MvPolynomial (HomogeneousMatrixIndex (g + r)) ℂ // F.totalDegree ≤ 3 ∧ ∀ y, DefiningMatrices w' u' (y (.inl ())) (matrixOfCoordinates y) → eval y F = 0} Unit N _
    (fun p _ => κ p) (fun _ => P') (·.1) two_pos (Nat.one_le_cast.2 hQMulQPos) (fun _ => ⟨⟨e, he, p1⟩, fun _ => trivial⟩)
    (fun F => F.2.1.trans (le_trans (by norm_num) hR)) (fun p hp => by
      obtain ⟨x, -, y⟩ := hS _ (hPrimeMem5 p hp)
      have q := (defining_matrices_iff_segment_relation f.hOneLeL4 hLevelProps _ _ _ y.1).2 ((mv _ _ (t1 _ x).1).2 (t1 _ x))
      have q' := (p2 _ (t1 _ x).1 y.1).2 (t2 _ x)
      rw [hGammaLe p hp] at y q q'
      exact ⟨⟨y.1, p, y, fun i j => by simp⟩, fun _ => q', fun F => F.2.2 _ q, fun _ => by simpa using x⟩) (by
      rw [Finset.card_image_of_injOn inj, ← hC, hN, one_div, Nat.cast_mul, ← sq,
        Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) two_ne_zero]
      exact_mod_cast hδ)
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  have q : ∀ t ∈ Metric.ball (0 : ℂ) 1, DefiningMatrices w' u' (d t ()) (T' t) := fun t ht =>
    definingMatrices_cutOut_degree_three w' u' (Sum.elim (d t) (pairEntry (T' t))) fun F a b => (hConstructionSpec t ht).2 ⟨F, a, b⟩
  have d0 : d 0 () = ((κ p' : ℝ) : ℂ) := congrFun hMapSpec ()
  have x := I _ (hS _ (hPrimeMem5 p' hp)).1
  have := arithmetic_action_preserves_curve (p := fun y => ∃ T₁ ∈ siegelBlockMatrices g r, DefiningMatrices w' u' y T₁ ∧ eval (MixedShimura2.co M T₁) P' = 0) ((r2 ()).analyticAt B) d0
    (eventually_of_mem B fun t ht => ⟨_, r1.2 t ht, q t ht, (hConstructionSpec t ht).1 ()⟩) fun H => hZSpec (by
      have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
      have e := ((r2 ()).analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected o H hZMem
      obtain ⟨T₀, e0, hyPos⟩ := back _ _ (r1.2 0 o) (d0 ▸ q 0 o)
      obtain ⟨T₁, e1, hBackSpec⟩ := back _ _ (r1.2 z hZMem) ((show d z () = _ from e.trans d0) ▸ q z hZMem)
      rw [← hImageEq, e0, e1, IsTranslationBound.eq f.hOneLeL4 hLevelProps (c _ x).1 hyPos hBackSpec])
  refine segment_in_zero_set_of_local f hLevelProps b1 hTowerInput (fun s hs => (c s hs).1) x ((((continuous_mul_const (N : ℝ)).tendsto' _ _
    (div_mul_cancel₀ _ hCastNPos.ne')).eventually this).mono fun s ⟨T₁, m, q, y⟩ => ?_)
  obtain ⟨T₀, rfl, hyPos⟩ := back _ _ m q
  rw [mul_div_cancel_right₀ _ hCastNPos.ne'] at hyPos
  exact ⟨_, hyPos, (p2 _ hyPos.1 m).1 y⟩

end ZilberPink3.ProjectiveVarieties2
