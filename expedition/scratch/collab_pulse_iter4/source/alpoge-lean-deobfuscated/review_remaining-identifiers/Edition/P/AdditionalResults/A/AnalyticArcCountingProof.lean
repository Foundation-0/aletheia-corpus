/- Reading edition
Shows modelled functions are closed under constants, sums, products, bounded-degree
polynomials and analytic shifts, builds a counting model for linear relations, and deduces
that many bounded points yield an analytic arc.
-/

import Mathlib
import P.AdditionalResults.C.ConditionalAtypicalPointCount
import P.AdditionalResults.E.EllipticRelationRankFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticZilberPink.AnalyticArcCounting

open Filter Topology ModularFiniteness.F ModularFiniteness.PointCountReduction ModularFiniteness.F.RepresentableClosure

noncomputable section

section PointCounting
variable {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PointCountHypotheses atTop) {S : SetSequence N ℓ}
include hT

theorem isModelled_const_seq (a : ℕ → ℂ) : isModelledFunction T S fun m _ => a m := by
  simpa using representable_smul_seq N ℓ T hT S a _ (representable_const_and_coords N ℓ T hT S).1

theorem isModelled_finset_sum {α : Type} (s : Finset α) (f : α → ℕ → X N ℓ → ℂ) (h : ∀ i, isModelledFunction T S (f i)) :
    isModelledFunction T S fun m x => ∑ i ∈ s, f i m x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isModelled_const_seq hT fun _ => 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using closedUnderAdd_holds N ℓ T hT S _ _ (h i) ih

theorem isModelled_finset_prod {α : Type} (s : Finset α) (f : α → ℕ → X N ℓ → ℂ) (h : ∀ i, isModelledFunction T S (f i)) :
    isModelledFunction T S fun m x => ∏ i ∈ s, f i m x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isModelled_const_seq hT fun _ => 1
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using closedUnderMul_holds N ℓ T hT S _ _ (h i) ih

theorem isModelled_poly_eval {ι : Type} [Fintype ι] (u : ℕ → X N ℓ → ι → ℂ) (h : ∀ e, isModelledFunction T S fun m x => u m x e)
    (P : ℕ → MvPolynomial ι ℂ) {δ : ℕ} (hP : ∀ m, (P m).totalDegree ≤ δ) :
    isModelledFunction T S fun m x => MvPolynomial.eval (u m x) (P m) := by
  classical
  have h1 : ∀ m x, MvPolynomial.eval (u m x) (P m) = ∑ μ ∈ Finset.Icc 0 (Finsupp.equivFunOnFinite.symm
      fun _ : ι => δ), (P m).coeff μ * ∏ e, ∏ _i ∈ Finset.range (μ e), u m x e := fun m x => by
    simp only [Finset.prod_const, Finset.card_range]
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset (fun μ hμ => Finset.mem_Icc.mpr ⟨bot_le, fun e => ?_⟩) fun μ _ hμ => by
      rw [MvPolynomial.notMem_support_iff.mp hμ, zero_mul]
    exact ((MvPolynomial.monomial_le_degreeOf e hμ).trans (MvPolynomial.degreeOf_le_totalDegree _ e)).trans (hP m)
  simp only [h1]
  exact isModelled_finset_sum hT _ _ fun μ => representable_smul_seq N ℓ T hT S _ _ (isModelled_finset_prod hT _ _ fun e => isModelled_finset_prod hT _ _ fun _ => h e)

end PointCounting

theorem isModelled_analytic_shift {N k : ℕ} {T : ℕ → ℝ} (hT : ∀ m, 1 ≤ T m) {S : SetSequence N 0} {z : ℕ → Fin k → ℂ} {p : Fin k → ℂ}
    (hz : Tendsto z PointCountHypotheses (𝓝 p)) (q : Fin k → Fin N) {F : (Fin k → ℂ) → ℂ} (hF : AnalyticAt ℂ F p) :
    isModelledFunction T S fun m x => F fun j => z m j + x.1 (q j) := by
  refine ⟨⟨k, 0, fun m => z m - p, fun _ => Fin.elim0, Fin.elim0, fun _ j => j.elim0,
    tendsto_sub_nhds_zero_iff.mpr hz⟩, fun w => F fun j => p j + w.1 j + w.2.2 (q j),
    fun C => Eventually.of_forall fun m x _ => (pi_norm_le_iff_of_nonneg
      (Real.rpow_nonneg (zero_le_one.trans (hT m)) _)).mpr fun j => j.elim0, ?_, fun _ => 1,
    fun _ => one_ne_zero, Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by simp [PointFamilyParameters.arg]⟩
  refine hF.comp_of_eq (AnalyticAt.pi fun j => (analyticAt_const.add ?_).add ?_) (funext fun j => by simp)
  · exact ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ (Fin k → ℂ)
      ((Fin 0 → ℂ) × (Fin N → ℂ)))).analyticAt _
  · exact ((ContinuousLinearMap.proj (q j)).comp ((ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin k → ℂ) _))).analyticAt _

variable {k c e : ℕ} (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (ρ : ℝ) (T : ℕ → ℝ) (a : ℕ → Fin c → Fin k → ℂ)

abbrev linearRelationModel : ImportedModel where
  K := k
  ι := Fin c × Fin e
  L := Fin c
  UniformPowerComparison m d ζ := ζ ∈ Z ∧ ∀ l, ∑ j, a m l j * ζ j = ∑ r, β r * d (l, r)
  TaggedIndex m d ζ := ζ ∈ Z ∧ ‖ζ‖ ≤ ρ ∧ (∀ u, |(d u : ℝ)| ≤ T m) ∧ ∀ l, ∑ j, a m l j * ζ j = ∑ r, β r * (d (l, r) : ℂ)
  R l m ζ := MvPolynomial.C (∑ j, a m l j * ζ j) - ∑ r, MvPolynomial.monomial (Finsupp.single (l, r) 1) (β r)

theorem arcModel_withinBounds : (linearRelationModel Z β ρ T a).withinBounds := by
  have h : ∀ (l : Fin c) (w : ℂ) (d : Fin c × Fin e → ℂ), MvPolynomial.eval d (MvPolynomial.C w -
      ∑ r, MvPolynomial.monomial (Finsupp.single (l, r) 1) (β r)) = w - ∑ r, β r * d (l, r) :=
    fun l w d => by simp [MvPolynomial.eval_monomial]
  refine ⟨fun l m ζ => (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_C _).trans_le zero_le_one)
    (MvPolynomial.totalDegree_finsetSum_le fun r _ => (MvPolynomial.totalDegree_monomial_le _ _).trans
      (by simp))), fun m d ζ h1 l => (h _ _ _).trans (sub_eq_zero.mpr (h1.2 l)),
    fun m d d' ζ ζ' h1 h2 h3 => ⟨h1.1, h1.2.1, h2.2.2.1, fun l => sub_eq_zero.mp ((h _ _ _).symm.trans (h3 l))⟩⟩

theorem arcModel_frameExistence (hDataZ : IsLocallyAnalytic Z) : frameExistence2 (linearRelationModel Z β ρ T a) T := by
  intro S g hT hR hB _ Pm δ hδ hP
  classical
  have hCastTNeZero : ∀ m, (T m : ℂ) ≠ 0 := fun m => by exact_mod_cast (zero_lt_one.trans_le (hT.2 m)).ne'
  have hOneLeTRpow : ∀ m (η : ℝ), 0 < η → 1 ≤ T m ^ η := fun m η h => Real.one_le_rpow (hT.2 m) h.le
  have hρ : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, ∀ j, ‖x.1 j‖ ≤ |ρ| := hR.mono fun m hm x hx j =>
    ((norm_le_pi_norm _ j).trans (hm x hx).1.2.1).trans (le_abs_self ρ)
  obtain ⟨domainSize, ⟨q⟩⟩ := Finite.exists_equiv_fin ((Fin c × Fin e) ⊕ Fin k)
  let φ : Fin domainSize → ℕ → X k 0 → ℂ := fun i m x => Sum.elim (fun u => (g m x u : ℂ) / T m) x.1 (q.symm i)
  obtain ⟨S', x0, η, hS, hB', hη, h0, h1⟩ := ModularFiniteness.GL.LinearAlgebraToolkit.concentrateNearBasePoint_holds ModularFiniteness.F.CharacterToolkit.pigeonholeLargeSubfamily_holds
    ModularFiniteness.F.CharacterToolkit.coveringLargeSubfamily_holds _ T hT S domainSize φ (fun i η hη => ⟨1 + |ρ|, (hR.and hρ).mono fun m hm =>
      ⟨0, fun x hx => by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (hOneLeTRpow m η hη))
        obtain ⟨u | j, rfl⟩ := q.surjective i <;> simp only [φ, Equiv.symm_apply_apply, sub_zero]
        · refine le_add_of_le_of_nonneg ?_ (abs_nonneg ρ)
          rw [Sum.elim_inl, norm_div, Complex.norm_intCast, Complex.norm_real]
          exact div_le_one_of_le₀ (((hm.1 x hx).1.2.2.1 u).trans (le_abs_self _)) (norm_nonneg _)
        · exact le_add_of_nonneg_of_le zero_le_one (hm.2 x hx j)⟩⟩) hB
  have hR' := eventuallyOn_of_subfamily hR hS
  obtain ⟨p, -, hp⟩ := (isCompact_closedBall (0 : Fin k → ℂ) ρ).ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun m => (x0 m).1) (le_principal_iff.mpr ((h0.and hR').mono fun m hm =>
      mem_closedBall_zero_iff.mpr (hm.2 _ hm.1).1.2.1))
  replace hp : Tendsto (fun m => (x0 m).1) PointCountHypotheses (𝓝 p) := hp
  obtain ⟨N, F, hF, hU⟩ := hDataZ p
  have h2 : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S' m, ‖fun i => φ i m x - φ i m (x0 m)‖ ≤ T m ^ (-η) :=
    (eventually_all.mpr h1).mono fun m hm x hx => (pi_norm_le_iff_of_nonneg
      (Real.rpow_nonneg (zero_le_one.trans (hT.2 m)) _)).mpr fun i => hm i x hx
  have h3 : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S' m, (∀ i, F i x.1 = 0) ∧ ∀ᶠ ζ in 𝓝 x.1, (∀ i, F i ζ = 0) → ζ ∈ Z := by
    obtain ⟨ε, hε, hU⟩ := Metric.eventually_nhds_iff.mp hU
    filter_upwards [eventually_all.mpr h1, hR', Metric.tendsto_nhds.mp hp _ (half_pos hε),
      ((tendsto_rpow_neg_atTop hη).comp hT.1).eventually_lt_const (half_pos hε)] with m e1 e2 hClose3 hHalfLt x hx
    refine hU (((dist_triangle _ (x0 m).1 _).trans_lt (add_lt_add ((dist_pi_lt_iff (half_pos hε)).mpr
      fun j => ?_) hClose3)).trans_eq (add_halves ε)) (e2 x hx).1.1
    simpa [φ, dist_eq_norm] using (e1 (q (.inr j)) x hx).trans_lt hHalfLt
  obtain ⟨targetSize, ⟨r⟩⟩ := Finite.exists_equiv_fin ((Fin c × Fin e) ⊕ Fin c ⊕ Fin N)
  let perturbedG : ℕ → X domainSize 0 → Fin c × Fin e → ℂ := fun m y u => g m (x0 m) u + T m * y.1 (q (.inl u))
  let perturbedX : ℕ → X domainSize 0 → Fin k → ℂ := fun m y j => (x0 m).1 j + y.1 (q (.inr j))
  let f : (Fin c × Fin e) ⊕ Fin c ⊕ Fin N → ℕ → X domainSize 0 → ℂ := Sum.elim
    (fun u m y => MvPolynomial.eval (perturbedG m y) (Pm u m)) (Sum.elim
      (fun l m y => ∑ j, a m l j * perturbedX m y j + -1 * ∑ s, β s * perturbedG m y (l, s)) fun i m y => F i (perturbedX m y))
  let emb : ℕ → X k 0 → X domainSize 0 := fun m x => (fun i => φ i m x - φ i m (x0 m), 0)
  have hg : ∀ m x, perturbedG m (emb m x) = hBoxCompat (g m x) := fun m x => funext fun u => by
    have := hCastTNeZero m
    simp only [perturbedG, emb, φ, hBoxCompat, Equiv.symm_apply_apply, Sum.elim_inl]; field_simp; ring
  have hz : ∀ m x, perturbedX m (emb m x) = x.1 := fun m x => funext fun j => by simp [perturbedX, emb, φ]
  have im : ∀ {P : ℕ → X domainSize 0 → Prop}, On2 S' (fun m x => P m (emb m x)) →
      On2 (ReductionData2.xLeft (M := linearRelationModel Z β ρ T a) ⟨domainSize, 0, 0, targetSize, emb, perturbedG, perturbedX, fun i => f (r.symm i), fun _ => 0,
        fun u => q (.inl u), fun m => g m (x0 m), Fin.elim0⟩ S') P := fun h => h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := (@Finset.mem_image _ _ (_) _ _ _).mp hy
    exact hm x hx
  refine ⟨S', ⟨domainSize, 0, 0, targetSize, emb, perturbedG, perturbedX, fun i => f (r.symm i), fun _ => 0, fun u => q (.inl u),
    fun m => g m (x0 m), Fin.elim0⟩, hS, hB', fun m x _ y _ h => ?_, ⟨η, hη, im h2⟩, fun i => ?_, fun i => im ?_,
    fun u => ⟨r (.inl u), fun m y => by simp [f]⟩, fun m x _ => hg m x, fun m x _ => hz m x,
    fun u v h => Sum.inl_injective (q.injective h), fun _ _ _ => rfl,
    ⟨0, .of_forall fun m => ⟨(x0 m).1, (LinearMap.funLeft ℂ ℂ fun j => q (.inr j)).comp (LinearMap.fst ℂ _ _),
      fun _ => rfl, fun y => ?_⟩⟩, fun _ _ => Subsingleton.elim _ _, ?_,
    fun κ h => absurd (Subsingleton.elim _ _) h, le_rfl, .of_forall fun _ _ _ _ _ => rfl,
    fun _ => ⟨0, .of_forall fun m y y' => (pi_norm_le_iff_of_nonneg (by rw [Real.rpow_zero]; positivity)).mpr
      fun j => j.elim0⟩,
    im (h3.mono fun m hm x hx => ?_), .of_forall fun m y _ => .of_forall fun y' _ _ h4 h5 => ?_⟩
  · exact Prod.ext ((hz m x).symm.trans ((congrArg (perturbedX m) h).trans (hz m y))) (Subsingleton.elim _ _)
  · have g1 := fun S u => closedUnderAdd_holds domainSize 0 T hT.1 S _ _ (isModelled_const_seq hT.1 fun m => (g m (x0 m) u : ℂ))
      (representable_smul_seq domainSize 0 T hT.1 S (fun m => T m) _ ((representable_const_and_coords domainSize 0 T hT.1 S).2 (q (.inl u))))
    show isModelledFunction T _ (f (r.symm i))
    rcases r.symm i with u | l | i
    · exact isModelled_poly_eval hT.1 perturbedG (g1 _) _ (hδ u)
    · exact closedUnderAdd_holds domainSize 0 T hT.1 _ _ _ (isModelled_finset_sum hT.1 _ _ fun j => representable_smul_seq domainSize 0 T hT.1 _ _ _
        (closedUnderAdd_holds domainSize 0 T hT.1 _ _ _ (isModelled_const_seq hT.1 _) ((representable_const_and_coords domainSize 0 T hT.1 _).2 _)))
        (representable_smul_seq domainSize 0 T hT.1 _ (fun _ => -1) _ (isModelled_finset_sum hT.1 _ _ fun s =>
          representable_smul_seq domainSize 0 T hT.1 _ (fun _ => β s) _ (g1 _ _)))
    · exact isModelled_analytic_shift hT.2 hp _ (hF i)
  · show On2 S' fun m x => f (r.symm i) m (emb m x) = 0
    rcases r.symm i with u | l | i <;> simp only [f, Sum.elim_inl, Sum.elim_inr, hg, hz]
    · exact eventuallyOn_of_subfamily (hP u) hS
    · exact hR'.mono fun m hm x hx => by simp [(hm x hx).1.2.2.2 l, hBoxCompat]
    · exact h3.mono fun m hm x hx => (hm x hx).1 i
  · rw [Real.rpow_zero, one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => (norm_le_pi_norm y.1 _).trans (norm_fst_le y)
  · rw [show ModularFiniteness.GL.Loc T S = ⊤ from eq_top_iff.mpr fun μ _ η hη => ⟨∑ j, |(μ j : ℝ)| * |ρ|,
      hρ.mono fun m hm => ⟨0, fun x hx => by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (hOneLeTRpow m η hη))
        rw [sub_zero]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hm x hx j)) (abs_nonneg _)))⟩⟩]
    simp
  · have g1 : Tendsto (perturbedX m) (𝓝 (emb m x)) (𝓝 x.1) := Continuous.tendsto' (by fun_prop) _ _ (hz m x)
    refine (g1.eventually (hm x hx).2).mono fun y hy h4 _ => ⟨hy fun i => ?_, fun l => ?_⟩
    · simpa [f] using h4 (r (.inr (.inr i)))
    · simpa [f, add_neg_eq_zero] using h4 (r (.inr (.inl l)))
  · refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
    obtain ⟨u | j, rfl⟩ := q.surjective i
    · exact mul_left_cancel₀ (hCastTNeZero m) (add_left_cancel (congrFun h4 u))
    · exact add_left_cancel (congrFun h5 j)

theorem many_points_give_arc : ManyPointsGiveArc := by
  intro k c e Z β ρ ε hDataZ hε
  classical
  by_contra hNonzero
  push Not at hNonzero
  choose T hT a CellAssignment hSpec46 hc hA using fun m : ℕ => hNonzero m
  choose G hG using fun m ζ h => (hSpec46 m ζ h).2.2
  refine reductionImpliesMain ModularFiniteness.GL.ModularMainReduction.exists_subdatum_maximal_loc_rank FrameTransferLemmas.coordinatesTransferProperties_holds FrameTransferLemmas.characterGivesNewLocDirection_holds FrameTransferLemmas.shifted_bound
    ReductionStepProofs.no_bad_subdatum_holds ReductionStepProofs.subdatum_pullback_holds ReductionStepProofs.polynomial_relations_on_subdatum_holds FrameTransferLemmas.coordRelationPullsBack_holds FrameTransferLemmas.concentrationGivesNewLocDirection_holds
    ReductionStepProofs.relationRankStepFromTools_holds ReductionStepProofs.local_uniformization _ (fun m => max (T m) m) (arcModel_withinBounds Z β ρ _ a) ModularFiniteness.AlgIndependence.unimodular_chart_bound_holds
    ModularFiniteness.B.Base2.prime_count_bound CharacterToolkit.pigeonholeLargeSubfamily_holds CharacterToolkit.coveringLargeSubfamily_holds (arcModel_frameExistence Z β ρ _ a hDataZ)
    (fun m => (CellAssignment m).image fun z => (z, 0)) (fun m x => if h : x.1 ∈ CellAssignment m then G m x.1 h else 0)
    ⟨tendsto_atTop_mono (fun m => le_max_right _ _) (tendsto_natCast_atTop_atTop.mono_left
      Nat.hyperfilter_le_atTop), fun m => (hT m).trans (le_max_left _ _)⟩
    (.of_forall fun m x hx => ?_) ⟨min ε 1, lt_min hε one_pos, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    simp only [dif_pos hz]
    exact ⟨⟨(hSpec46 m z hz).1, (hSpec46 m z hz).2.1, fun u => ((hG m z hz).1 u).trans (le_max_left _ _),
      (hG m z hz).2⟩, hA m z hz⟩
  · filter_upwards [(eventually_ge_atTop 1).filter_mono Nat.hyperfilter_le_atTop] with m hm
    rw [Finset.card_image_of_injective _ fun z w h => (Prod.ext_iff.mp h).1]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : 1 ≤ T m ^ ε := Real.one_le_rpow (hT m) hε.le
    refine le_trans ?_ (hc m).le
    rcases le_total (T m) (m : ℝ) with h | h
    · rw [max_eq_right h]
      exact ((Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)).trans_eq (Real.rpow_one _)).trans
        (le_mul_of_one_le_right (by linarith) h1)
    · rw [max_eq_left h]
      exact (Real.rpow_le_rpow_of_exponent_le (hT m) (min_le_left _ _)).trans
        (le_mul_of_one_le_left (by linarith) hm1)

theorem point_set_locally_analytic : ∀ E, PointMorphisms E := by
  intro E n inputFam p
  let QuasiPeriodicData : ((Fin n → ℂ) → ℂ) → Prop := fun g => ∃ w : (Fin n → ℂ) → ℂ, AnalyticAt ℂ w p ∧
    AnalyticAt ℂ (fun ζ => w ζ * g ζ) p ∧ ∀ ζ, (∀ i, ζ i ∉ E.L.lattice) → w ζ ≠ 0
  have hp : ∀ i, AnalyticAt ℂ (fun ζ : Fin n → ℂ => ζ i) p := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt p
  have h1 : ∀ (f : ℂ → ℂ) (i : Fin n), Meromorphic f → AnalyticOnNhd ℂ f E.L.latticeᶜ → QuasiPeriodicData fun ζ => f (ζ i) := by
    intro f i h h'
    by_cases hi : p i ∈ E.L.lattice
    · obtain ⟨k, hk⟩ := h (p i)
      exact ⟨fun ζ => (ζ i - p i) ^ k, ((hp i).sub analyticAt_const).pow k, hk.comp_of_eq (hp i) rfl,
        fun ζ hζ => pow_ne_zero _ (sub_ne_zero.mpr fun e => hζ i (e ▸ hi))⟩
    · exact ⟨fun _ => 1, analyticAt_const, analyticAt_const.mul ((h' _ hi).comp_of_eq (hp i) rfl),
        fun _ _ => one_ne_zero⟩
  have h2 : ∀ G : MvPolynomial (Fin n ⊕ Fin n) ℚ,
      QuasiPeriodicData fun ζ => MvPolynomial.aeval (Sum.elim (fun i => shiftedWeierstrassX3 E (ζ i)) fun i => weierstrassY3 E (ζ i)) G := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C a => exact ⟨fun _ => 1, analyticAt_const, by simpa using analyticAt_const, fun _ _ => one_ne_zero⟩
    | add G H hG hH =>
      obtain ⟨w, a1, a2, a3⟩ := hG
      obtain ⟨v, b1, b2, first_index_card_le_two_pow_T⟩ := hH
      refine ⟨w * v, a1.mul b1, ((a2.mul b1).add (a1.mul b2)).congr (.of_forall fun ζ => ?_),
        fun ζ h => mul_ne_zero (a3 ζ h) (first_index_card_le_two_pow_T ζ h)⟩
      simp only [Pi.add_apply, Pi.mul_apply, map_add]; ring
    | mul_X G i hG =>
      obtain ⟨w, a1, a2, a3⟩ := hG
      obtain ⟨v, b1, b2, first_index_card_le_two_pow_T⟩ : QuasiPeriodicData fun ζ => Sum.elim (fun i => shiftedWeierstrassX3 E (ζ i)) (fun i => weierstrassY3 E (ζ i)) i := by
        rcases i with i | i
        · exact h1 (shiftedWeierstrassX3 E) i (fun z => (E.L.meromorphic_weierstrassP z).add (.const _ _))
            (E.L.analyticOnNhd_weierstrassP.add analyticOnNhd_const)
        · exact h1 (weierstrassY3 E) i (fun z => (E.L.meromorphic_derivWeierstrassP z).div (.const _ _))
            E.L.analyticOnNhd_derivWeierstrassP.div_const
      refine ⟨w * v, a1.mul b1, (a2.mul b2).congr (.of_forall fun ζ => ?_),
        fun ζ h => mul_ne_zero (a3 ζ h) (first_index_card_le_two_pow_T ζ h)⟩
      simp only [Pi.mul_apply, map_mul, MvPolynomial.aeval_X]; ring
  choose w _ h3 h4 using h2
  refine ⟨_, _, fun i => h3 (inputFam.equivFin.symm i), .of_forall fun ζ hζ =>
    ⟨fun i => mul_eq_zero_of_right _ (hζ.2 _ (inputFam.equivFin.symm i).2), ?_⟩⟩
  refine (eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
    (E.L.isClosed_lattice.isOpen_compl.mem_nhds (hζ.1 i))).mono fun ζ' h5 hZetaPrimeCond => ⟨h5, fun G hG => ?_⟩
  have h7 := hZetaPrimeCond (inputFam.equivFin ⟨G, hG⟩)
  rw [Equiv.symm_apply_apply] at h7
  exact (mul_eq_zero.mp h7).resolve_left (h4 G ζ' h5)

end

end EllipticZilberPink.AnalyticArcCounting
