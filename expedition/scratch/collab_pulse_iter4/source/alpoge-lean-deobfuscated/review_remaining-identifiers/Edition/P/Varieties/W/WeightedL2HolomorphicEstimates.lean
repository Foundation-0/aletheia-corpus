/- Reading edition
Collects sum of squares nonnegativity, a sub mean value inequality on discs, and local
gluing of weights, then combines these weighted L² estimates with the main conjecture
inputs to deduce the target bound.
-/

import P.Varieties.A.AnalyticAbcAssemblyChain
import P.Varieties.F.FubiniSliceL2Estimates

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Set Filter Topology ArithmeticCore.Hyperbolic2
open scoped ContDiff

namespace ProjectiveVarieties2

namespace WeightedL2Estimates
variable {n : ℕ}

theorem normSq_nonneg5 (v : ComplexVec n) : 0 ≤ normSq2 v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem level2 (L : leviFormCalculus) {l : ℝ} (hl : 1 ≤ l) (y : ComplexVec n) (q v : ComplexVec (n + 1)) : normSq2 (T n v) ≤
    (1 + normSq2 (T n q - y)) ^ 2 * leviForm2 (fun q : ComplexVec (n + 1) => l * Real.log (1 + normSq2 (T n q - y))) q v := by
  have c2 : ∀ z, ContDiffAt ℝ 2 (normSq2 : ComplexVec n → ℝ) z := fun z => (contDiff_sum_norm_sq.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  obtain ⟨d0, d1, d2⟩ := contDiffAt_derivs_mul_log_one_add l (normSq_nonneg5 (T n q - y))
  have e := L.2.1 _ _ ((fun x => l * Real.log (1 + x)) ∘ (normSq2 : ComplexVec n → ℝ)) (fun q => T n q - y) q v (d0.comp _ (c2 _))
    (((T n).analyticAt q).fun_sub analyticAt_const)
  have f : fderiv ℂ (fun q => T n q - y) q = T n := ((T n).hasFDerivAt.sub_const y).fderiv
  have e' := L.2.2.1 _ (fun x => l * Real.log (1 + x)) normSq2 (T n q - y) (T n v) (c2 _) d0
  rw [d1, d2, (L.2.2.2 n _ _).1, (L.2.2.2 n _ _).2] at e'
  rw [f] at e
  exact (le_weight_combination_of_le_mul hl (normSq_nonneg5 _) (normSq_nonneg5 _) (norm_sq_star_dotProduct_le _ _)).trans_eq (congrArg ((1 + normSq2 (T n q - y)) ^ 2 * ·) (e.trans e').symm)

theorem weight_of_local_pullbacks (P : viscosityPshEquivalence) {Ω : Set (ComplexVec (n + 1))} (o : IsOpen Ω) {W : ComplexVec (n + 1) → ℝ}
    (h : ∀ q ∈ Ω, ∃ U w, IsOpen U ∧ T n q ∈ U ∧ IsExpBounded2 U w ∧ isViscosityPsh U w ∧ W =ᶠ[𝓝 q] w ∘ T n) : isPlurisubharmonic Ω W := by
  have c := (T n).continuous
  have lift : ∀ U w, IsExpBounded2 U w → IsExpBounded2 (T n ⁻¹' U) (w ∘ T n) := fun U w k =>
    ⟨upperSemicontinuousOn_comp_continuous k.1 c, fun q m => (k.2 _ m).imp fun b e => c.continuousAt.eventually e⟩
  have wt : IsExpBounded2 Ω W := by
    refine ⟨upperSemicontinuousOn_of_local_eq fun q m => ?_, fun q m => ?_⟩ <;> obtain ⟨U, w, hUOpen2, mU, k, -, e⟩ := h q m
    · exact ⟨_, (hUOpen2.preimage c).mem_nhds mU, _, (lift U w k).1, e⟩
    · exact ((lift U w k).2 q mU).imp fun b p => (p.and e).mono fun _ u => u.1.trans_eq u.2.symm
  refine (P _ Ω W o wt).1 fun q m ψ s hS v => ?_
  obtain ⟨U, w, hUOpen2, mU, k, hK, e⟩ := h q m
  have p' : isPlurisubharmonic (T n ⁻¹' U) (w ∘ T n) := ⟨lift U w k, fun y v H => by
    have := ((P _ U w hUOpen2 k).1 hK).2 (T n y) (T n v) fun ζ m => by simpa only [mem_preimage, map_add, map_smul] using H ζ m
    simpa only [Function.comp_apply, map_add, map_smul] using this⟩
  exact (P _ _ _ (hUOpen2.preimage c) (lift U w k)).2 p' q mU ψ s (hS.congr (e.mono fun x u => congrArg (· - ψ x) u)) v

theorem mean2 (L : holomorphicMeanValueAndMontel) {f : ℂ → ℂ} {c : ℂ} {γ e : ℝ} (hGammaPos4 : 0 < γ) (e0 : 0 ≤ e) (d : DifferentiableOn ℂ f (ball c √γ)) :
    ENNReal.ofReal (γ * ‖f c‖ ^ 2 * e) ≤ ∫⁻ s in ball c √γ, ENNReal.ofReal (‖f s‖ ^ 2 * e) :=
  additional_joint_input_proof (u := fun s => ‖f s‖ ^ 2) hGammaPos4 e0 (((L 1 (ball (fun _ => c) √γ) isOpen_ball).1 (fun z => f (z 0))
    (d.comp (differentiable_apply 0).differentiableOn fun _ m => (pre c (Real.sqrt_pos.2 hGammaPos4)).ge m)).2 _ _ (Real.sqrt_pos.2 hGammaPos4) subset_rfl)

theorem weightedTupleBound_log_weight (L : leviFormCalculus) {Ω : Set (ComplexVec (n + 1))} {G : ComplexVec (n + 1) → ℂ} {F : ComplexVec (n + 1) → ℝ} {g : ComplexVec n → ℂ} {y : ComplexVec n}
    {r l : ℝ} (hl : 1 ≤ l) (hg : ContDiff ℝ ∞ g) (h : ∀ q ∈ Ω, (T n q ∈ ball y r ∧ G =ᶠ[𝓝 q] g ∘ T n ∧
      F =ᶠ[𝓝 q] fun q => (1 + n * r ^ 2) ^ 2 * normSq2 fun j => wirtingerDbar g (T n q) (restrictToVar j)) ∨
        (G =ᶠ[𝓝 q] fun _ => 0) ∧ F =ᶠ[𝓝 q] fun _ => 0) :
    Dominated Ω G F fun q => l * Real.log (1 + normSq2 (T n q - y)) := by
  refine ⟨fun q m => ?_, (contDiff_log_weight_tailProj l y).contDiffOn, fun q m => ?_, fun q m => ?_⟩
  · rcases h q m with ⟨-, e, -⟩ | ⟨e, -⟩
    · exact ((hg.comp contDiff_tailProj).contDiffAt.congr_of_eventuallyEq e).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq e).contDiffWithinAt
  · rcases h q m with ⟨-, -, e⟩ | ⟨-, e⟩
    · have c : Continuous fun ξ => normSq2 fun j => wirtingerDbar g ξ (restrictToVar j) := continuous_dbar_norm_sq_sum hg restrictToVar
      exact ((continuous_const.mul (c.comp (T n).continuous)).continuousAt.congr e.symm).continuousWithinAt
    · exact (continuousAt_const.congr e.symm).continuousWithinAt
  have hNonneg := fun v => (mul_nonneg_iff_of_pos_left (pow_pos (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg5 _)) 2)).1
    ((normSq_nonneg5 _).trans (level2 L hl y q v))
  rcases h q m with ⟨b, e, f⟩ | ⟨e, f⟩ <;> rw [f.self_of_nhds]
  · refine ⟨mul_nonneg (sq_nonneg _) (normSq_nonneg5 _), fun v => ⟨hNonneg v, ?_⟩⟩
    have d : wirtingerDbar G q v = wirtingerDbar g (T n q) (T n v) := by rw [wirtingerDbar, wirtingerDbar, e.fderiv_eq, fderiv_comp_linear_projection hg, fderiv_comp_linear_projection hg, map_smul]
    have a : ‖wirtingerDbar g (T n q) (T n v)‖ ^ 2 ≤ (normSq2 fun j => wirtingerDbar g (T n q) (restrictToVar j)) * normSq2 (T n v) := lower_left_trace_eq_zero _ _
    rw [d]
    refine a.trans ((mul_le_mul_of_nonneg_left ((level2 L hl y q v).trans (mul_le_mul_of_nonneg_right (rowSchedule b) (hNonneg v))) (normSq_nonneg5 _)).trans_eq ?_)
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  · refine ⟨le_rfl, fun v => ⟨hNonneg v, ?_⟩⟩
    rw [wirtingerDbar, e.fderiv_eq]
    simp

end WeightedL2Estimates
open WeightedL2Estimates

theorem target_of_conjecture_inputs : ExplicitEstimateStatements → WeightedL2Solvability := by
  classical
  intro z n Z
  obtain ⟨Ω, root, a, hExpansion, hBase, h1, h2⟩ := z.baseComparison n Z
  have o := hExpansion.1
  have hTCont := (T n).continuous
  replace h1 : ∀ q ∈ Ω, (T n q, root q) ∈ Z.periodPoints2 ∧ ‖q 0 - root q‖ ≤ 1 := h1
  have cr : ∀ q ∈ Ω, ContinuousAt root q := fun q m => hBase.continuousOn.continuousAt (o.mem_nhds m)
  have hLocal : ∀ U t, Z.IsLocalSection U t → ∀ q ∈ Ω, T n q ∈ U → root q = t (T n q) → ∀ᶠ q' in 𝓝 q, root q' = t (T n q') :=
    fun U t s q m u e => by
      have k := (z.exists_local_sheets_of_covering n 0 0 Z Fin.elim0).2.1 _ (h1 q m).1 U t s u e.symm
      have : Tendsto (fun q' => (T n q', root q')) (𝓝 q) (𝓝[Z.periodPoints2] (T n q, root q)) := tendsto_nhdsWithin_iff.2
        ⟨hTCont.continuousAt.prodMk (cr q m), eventually_of_mem (o.mem_nhds m) fun q' m' => (h1 q' m').1⟩
      exact (this.eventually k).mono fun _ => Eq.symm
  have gp : ∀ p ∈ Z.periodPoints2, 0 < Z.scaledEvalPower a p.1 := fun p m =>
    pow_pos (div_pos (norm_pos_iff.2 m.2) (pow_pos (add_pos_of_pos_of_nonneg two_pos (normSq_nonneg5 _)) _)) _
  refine ⟨a, fun U t y r sh hU => ⟨2 * (NNReal.pi * Real.toNNReal ((1 + n * r ^ 2) ^ 2)), fun w l g hw hl hg => ?_⟩⟩
  have hPsh : isPlurisubharmonic Ω fun q => w (T n q, root q) := weight_of_local_pullbacks z.baseConsequence o fun q m => by
    have d : Differentiable ℂ fun ξ : ComplexVec n => (Fin.cons (q 0) ξ : ComplexVec (n + 1)) :=
      Differentiable.finCons (F' := fun _ => ℂ) (differentiable_const _) differentiable_id
    have e : (Fin.cons (q 0) (T n q) : ComplexVec (n + 1)) = q := Fin.cons_self_tail q
    have s : Z.IsLocalSection ((fun ξ : ComplexVec n => (Fin.cons (q 0) ξ : ComplexVec (n + 1))) ⁻¹' Ω) fun ξ => root (Fin.cons (q 0) ξ) :=
      ⟨o.preimage d.continuous, hBase.comp d.differentiableOn (mapsTo_preimage _ _), fun ξ u => by
        have := (h1 _ u).1
        rwa [tailProj_cons] at this⟩
    have u : T n q ∈ (fun ξ : ComplexVec n => (Fin.cons (q 0) ξ : ComplexVec (n + 1))) ⁻¹' Ω := mem_preimage.2 (mem_of_eq_of_mem e m)
    exact ⟨_, _, s.1, u, (hw _ _ s).1, (hw _ _ s).2,
      (hLocal _ _ s q m u (congrArg root e.symm)).mono fun q' p => congrArg (fun x => w (T n q', x)) p⟩
  obtain ⟨G, hGOn, hGOff⟩ : ∃ G : ComplexVec (n + 1) → ℂ, (∀ q, root q = t (T n q) → G q = g (T n q)) ∧ ∀ q, root q ≠ t (T n q) → G q = 0 :=
    ⟨fun q => if root q = t (T n q) then g (T n q) else 0, fun _ e => if_pos e, fun _ e => if_neg e⟩
  obtain ⟨F, hFOn, hFOff⟩ : ∃ F : ComplexVec (n + 1) → ℝ, (∀ q, root q = t (T n q) →
      F q = (1 + n * r ^ 2) ^ 2 * normSq2 fun j => wirtingerDbar g (T n q) (restrictToVar j)) ∧ ∀ q, root q ≠ t (T n q) → F q = 0 :=
    ⟨fun q => if root q = t (T n q) then (1 + n * r ^ 2) ^ 2 * normSq2 fun j => wirtingerDbar g (T n q) (restrictToVar j) else 0,
      fun _ e => if_pos e, fun _ e => if_neg e⟩
  have off : ∀ q, T n q ∉ tsupport g → G q = 0 ∧ F q = 0 := fun q s => by
    by_cases e : root q = t (T n q)
    · have : (normSq2 fun j => wirtingerDbar g (T n q) (restrictToVar j)) = 0 := dbar_norm_sq_sum_eq_zero_of_not_mem_tsupport restrictToVar s
      rw [hGOn q e, hFOn q e, this, mul_zero]
      exact ⟨image_eq_zero_of_notMem_tsupport s, rfl⟩
    · exact ⟨hGOff q e, hFOff q e⟩
  have hEst := weightedTupleBound_log_weight z.base20 (Ω := Ω) (G := G) (F := F) (y := y) (r := r) hl hg.1 fun q m => by
    by_cases s : T n q ∈ tsupport g
    · have b := hg.2.2 s
      have u := hU (ball_subset_closedBall b)
      by_cases e : root q = t (T n q)
      · exact Or.inl ⟨b, (hLocal U t sh q m u e).mono hGOn, (hLocal U t sh q m u e).mono hFOn⟩
      · have c0 : ContinuousAt (fun q => t (T n q)) q :=
          (sh.2.1.continuousOn.continuousAt (sh.1.mem_nhds u)).tendsto.comp hTCont.continuousAt.tendsto
        have c : ContinuousAt (fun q => root q - t (T n q)) q := (cr q m).sub c0
        have k : ∀ᶠ q' in 𝓝 q, root q' ≠ t (T n q') := (c.eventually_ne (sub_ne_zero.2 e)).mono fun _ p => sub_ne_zero.1 p
        exact Or.inr ⟨k.mono hGOff, k.mono hFOff⟩
    · have k : ∀ᶠ q' in 𝓝 q, T n q' ∉ tsupport g := hTCont.continuousAt.eventually ((isClosed_tsupport g).isOpen_compl.mem_nhds s)
      exact Or.inr ⟨k.mono fun q' p => (off q' p).1, k.mono fun q' p => (off q' p).2⟩
  obtain ⟨H, hHProp, hHRest⟩ := z.intermediate_condition _ Ω G F _ _ hExpansion hPsh hEst
  refine ⟨fun p => H (Fin.cons p.2 p.1), fun U' t' s' => ?_, fun U' t' s' => ?_⟩
  · exact hHProp.comp (DifferentiableOn.finCons (F' := fun _ => ℂ) s'.2.1 differentiableOn_id) fun ξ m =>
      (h2 _ (s'.2.2 ξ m) (t' ξ) (by simpa using gp _ (s'.2.2 ξ m))).1
  refine le_trans ?_ (hHRest.trans ?_)
  · refine low o (measurable_coe_real o ((hEst.1.continuousOn.sub hHProp.continuousOn).norm.pow 2) hPsh.1.1 hEst.2.1.continuousOn) s'.1 fun ξ m => ?_
    have b : ∀ s ∈ ball (t' ξ) √(Z.scaledEvalPower a ξ), (Fin.cons s ξ : ComplexVec (n + 1)) ∈ Ω ∧ root (Fin.cons s ξ) = t' ξ := fun s u =>
      h2 (ξ, t' ξ) (s'.2.2 ξ m) s ((Real.lt_sqrt (norm_nonneg _)).1 (mem_ball_iff_norm.1 u))
    have d : DifferentiableOn ℂ (fun s => H (Fin.cons s ξ)) (ball (t' ξ) √(Z.scaledEvalPower a ξ)) :=
      hHProp.comp (DifferentiableOn.finCons (F' := fun _ => ℂ) differentiableOn_id (differentiableOn_const ξ)) fun s u => (b s u).1
    have key : ∀ c : ℂ, (t' ξ = t ξ → c = g ξ) → (t' ξ ≠ t ξ → c = 0) → ∃ (c' : ℂ) (ρ : ℝ) (u : ℂ → ENNReal),
        (∀ s ∈ ball c' ρ, (Fin.cons s ξ : ComplexVec (n + 1)) ∈ Ω ∧ u s = ENNReal.ofReal (‖G (Fin.cons s ξ) - H (Fin.cons s ξ)‖ ^ 2 *
          Real.exp (-(w (T n (Fin.cons s ξ), root (Fin.cons s ξ)) + l * Real.log (1 + normSq2 (T n (Fin.cons s ξ) - y)))))) ∧
        ENNReal.ofReal (Z.scaledEvalPower a ξ * ‖c - H (Fin.cons (t' ξ) ξ)‖ ^ 2 * Real.exp (-(w (ξ, t' ξ) + l * Real.log (1 + normSq2 (ξ - y))))) ≤
          ∫⁻ s in ball c' ρ, u s := fun c c1 c0 => by
      have k := mean2 z.pointwiseInput (f := fun s => c - H (Fin.cons s ξ)) (c := t' ξ) (γ := Z.scaledEvalPower a ξ) (gp (ξ, t' ξ) (s'.2.2 ξ m))
        (Real.exp_nonneg (-(w (ξ, t' ξ) + l * Real.log (1 + normSq2 (ξ - y))))) (d.const_sub c)
      refine ⟨_, _, _, fun s u => ⟨(b s u).1, ?_⟩, k⟩
      have g1 := hGOn (Fin.cons s ξ)
      have hGVal := hGOff (Fin.cons s ξ)
      rw [tailProj_cons, (b s u).2] at g1 hGVal
      have hGEq : G (Fin.cons s ξ) = c := (em (t' ξ = t ξ)).elim (fun e => (g1 e).trans (c1 e).symm) fun e => (hGVal e).trans (c0 e).symm
      simp only [tailProj_cons, (b s u).2, hGEq]
    exact key _ (fun e => if_pos e) fun e => if_neg e
  · have k : mass2 Ω F ((fun q => w (T n q, root q)) + fun q => l * Real.log (1 + normSq2 (T n q - y))) ≤
        (NNReal.pi * Real.toNNReal ((1 + n * r ^ 2) ^ 2) : NNReal) *
          mass2 (ball y r) (fun ξ => normSq2 fun j => wirtingerDbar g ξ (restrictToVar j)) fun ξ => w (ξ, t ξ) + logDistanceWeight2 l y (ξ, t ξ) := by
      refine up o isOpen_ball (c := t) fun q m hFNe => ?_
      have f1 : F q ≠ 0 := fun e => hFNe (by simp only [e, zero_mul, ENNReal.ofReal_zero])
      have e : root q = t (T n q) := by_contra fun e => f1 (hFOff q e)
      refine ⟨hg.2.2 (by_contra fun s => f1 (off q s).2), (congrArg (fun x => ‖q 0 - x‖) e).symm.trans_le (h1 q m).2, le_of_eq ?_⟩
      show ENNReal.ofReal (F q * Real.exp (-(w (T n q, root q) + l * Real.log (1 + normSq2 (T n q - y))))) =
        ENNReal.ofReal ((1 + n * r ^ 2) ^ 2) * ENNReal.ofReal ((normSq2 fun j => wirtingerDbar g (T n q) (restrictToVar j)) *
          Real.exp (-(w (T n q, t (T n q)) + l * Real.log (1 + normSq2 (T n q - y)))))
      rw [hFOn q e, e, ← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    refine (mul_le_mul' le_rfl k).trans_eq ?_
    rw [← mul_assoc]
    exact congrArg (· * _) (ENNReal.coe_mul 2 _).symm

end ProjectiveVarieties2
