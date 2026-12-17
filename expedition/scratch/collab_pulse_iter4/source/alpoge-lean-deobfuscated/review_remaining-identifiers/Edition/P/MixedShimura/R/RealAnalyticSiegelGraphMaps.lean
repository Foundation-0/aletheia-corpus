/- Reading edition
Proves real analyticity of matrix maps built from symmetric period matrices, an eigen-type
identity for the graph projection, and derives germ existence and tangent statements from
supplied inputs.
-/

import Mathlib
import P.MixedShimura.S.SiegelBlockDerivativesAndSymmetry
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization.SymplecticGrowth
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
variable {G g r : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : Type} {x : E}
def FinalAssembly (f : E → Matrix m n ℂ) (x : E) : Prop := ∀ i j, AnalyticAt ℝ (fun y => f y i j) x
theorem FinalAssembly.mul [Fintype m] {f : E → Matrix l m ℂ} {k : E → Matrix m n ℂ} (h : FinalAssembly f x) (h' : FinalAssembly k x) :
    FinalAssembly (fun y => f y * k y) x := fun i j => by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun a _ => (h i a).mul (h' a j)
variable [Fintype n] [DecidableEq n] {f : E → Matrix n n ℂ}
theorem FinalAssembly.det (h : FinalAssembly f x) : AnalyticAt ℝ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem FinalAssembly.inv2 (h : FinalAssembly f x) (h0 : (f x).det ≠ 0) : FinalAssembly (fun y => (f y)⁻¹) x := fun i j => by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply, smul_eq_mul]
  refine (h.det.inv h0).mul (FinalAssembly.det (f := fun y => (f y).updateRow j (Pi.single i 1)) fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  exacts [analyticAt_const, h a b]
theorem FinalAssembly.ratio_scalar_descends (h : FinalAssembly f x) (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) (c : Matrix n n ℂ) : AnalyticAt ℝ (fun y => φ (f y - c)) x :=
  (((LinearMap.toContinuousLinearMap (φ ∘ₗ (Matrix.ofLinearEquiv ℂ).toLinearMap)).restrictScalars ℝ).analyticAt _).comp
    (AnalyticAt.pi fun i => AnalyticAt.pi fun j => (h i j).sub (analyticAt_const (v := c i j)))
end

theorem graph_inclusion_real_analytic (x : Point3 G) : FinalAssembly (fun y => periodGraphInclusion (sym y)) x := by
  rintro (i | i) j
  · simp only [periodGraphInclusion, fromRows_apply_inl, sym_apply_index2]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : archimedeanSum G => ℂ) _).analyticAt x
  · exact analyticAt_const (v := (1 : CoordinateFamily G) i j)
theorem graph_subgroup_real_analytic (hAnalytic45 : ComplexStructureEquivariance) {x : Point3 (g + r)} (hx : sym x ∈ siegelBlockMatrices g r) : FinalAssembly (fun y => inducedMap (sym y)) x := by
  have h : FinalAssembly (fun y : Point3 (g + r) => periodBasisMatrix (sym y)) x := by
    rintro i (j | j)
    · exact graph_inclusion_real_analytic x i j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [periodBasisMatrix, fromCols_apply_inr, of_apply, Fin.addCases_left, Fin.addCases_right]
      · exact AnalyticAt.comp (g := conjCLE) (conjCLE.analyticAt _) (graph_inclusion_real_analytic x i (Fin.castAdd r j))
      · exact analyticAt_const
  have h' : FinalAssembly (fun _ : Point3 (g + r) => (fromBlocks (I • 1) 0 0 (-I • 1) : MatrixFamily (g + r) ℂ)) x := fun _ _ => analyticAt_const
  unfold inducedMap
  exact FinalAssembly.mul (FinalAssembly.mul h h') (FinalAssembly.inv2 h (hAnalytic45 g r _ hx).1)

theorem germ_existence_from_inputs : GermPropagationFromInputs := by
  intro _ c2 hAnalytic45 _ g r 𝔩 T
  have k := Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (MixedShimura2.degreeBlock 𝔩)
  refine ⟨fun d e _ _ h S Γ H ⟨hDef, σ, h1, h2⟩ q hq => ⟨H.mem q hq, (k _).1 fun φ hφ => ?_⟩,
    fun α Δ h1 h2 h3 u hu h4 t ht => ⟨h3 t ht, (k _).1 fun φ hφ => ?_⟩⟩
  · exact c2 _ d e h S Γ H.cast_val_of_dvd H.conn.2 (fun p => φ (inducedMap (sym p.2.1) - inducedMap T)) (fun p hp =>
      AnalyticAt.comp (f := fun p : ParameterFiberPair (g + r) d e => p.2.1) ((graph_subgroup_real_analytic hAnalytic45 (H.mem p hp)).ratio_scalar_descends φ _)
        (analyticAt_fst.comp analyticAt_snd)) ⟨hDef, σ, h1, h2.mono fun w hw => ⟨hw.1, (k _).2 hw.2.2 φ hφ⟩⟩ q hq
  · exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun t => φ (inducedMap (sym (α t)) - inducedMap T))
      (fun s hs => ((graph_subgroup_real_analytic hAnalytic45 (h3 s hs)).ratio_scalar_descends φ _).comp (h2 s hs).restrictScalars) h1 hu
      (h4.mono fun s hs => (k _).2 hs.2 φ hφ) ht

theorem logDeriv2 (T T' : CoordinateFamily G) : periodGraphQuotient T * periodGraphInclusion T' = T' - T := by
  rw [periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg]
theorem quotient_mul_graph_eq {T : CoordinateFamily (g + r)} (h : (periodBasisMatrix T).det ≠ 0) : periodGraphQuotient T * inducedMap T = -I • periodGraphQuotient T := by
  have e : periodGraphQuotient T * periodBasisMatrix T * (fromBlocks (I • 1) 0 0 (-I • 1) : MatrixFamily (g + r) ℂ) = -I • (periodGraphQuotient T * periodBasisMatrix T) := by
    rw [periodBasisMatrix, mul_fromCols, logDeriv2, sub_self, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  rw [inducedMap, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ h.isUnit]

theorem tangent_statement_from_inputs : TangentInLieFromInputs := by
  intro _ hAnalytic45 _ g r 𝔩 α hα h
  have h0 := h.self_of_nhds.1
  have hs : Continuous (sym : Point3 (g + r) → _) := continuous_matrix fun i j => by
    simp only [sym_apply_index2]; exact continuous_apply _
  have t1 := (hs.tendsto _).comp (hasDerivAt_iff_tendsto_slope_zero.1 hα.differentiableAt.hasDerivAt)
  have t2 : Tendsto (fun t => inducedMap (sym (α t))) (𝓝[≠] 0) (𝓝 (inducedMap (sym (α 0)))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      (graph_subgroup_real_analytic hAnalytic45 h0 i j).continuousAt.tendsto.comp hα.continuousAt)
  have hc : Continuous fun p : MatrixFamily (g + r) ℂ × CoordinateFamily (g + r) => (2 * I) • p.2 -
      periodGraphQuotient (sym (α 0)) * (p.1 - inducedMap (sym (α 0))) * (fromRows (1 : CoordinateFamily (g + r)) (0 : CoordinateFamily (g + r)) * p.2) := by
    have c1 : Continuous fun p : MatrixFamily (g + r) ℂ × CoordinateFamily (g + r) => (2 * I) • p.2 := continuous_snd.const_smul (2 * I)
    have c2 : Continuous fun p : MatrixFamily (g + r) ℂ × CoordinateFamily (g + r) => p.1 - inducedMap (sym (α 0)) := continuous_fst.sub continuous_const
    exact c1.sub (((continuous_const (y := periodGraphQuotient (sym (α 0)))).matrix_mul c2).matrix_mul
      ((continuous_const (y := fromRows (1 : CoordinateFamily (g + r)) (0 : CoordinateFamily (g + r)))).matrix_mul continuous_snd))
  have := (lieTangentSubspace 𝔩 (sym (α 0))).closed_of_finiteDimensional.mem_of_tendsto ((hc.tendsto _).comp (t2.prodMk_nhds t1)) (by
    filter_upwards [nhdsWithin_le_nhds h] with t ht
    have a1 : periodGraphQuotient (sym (α 0)) * (inducedMap (sym (α t)) - inducedMap (sym (α 0))) * periodGraphInclusion (sym (α 0)) ∈ lieTangentSubspace 𝔩 (sym (α 0)) := by
      refine Submodule.span_induction (p := fun A _ => periodGraphQuotient (sym (α 0)) * A * periodGraphInclusion (sym (α 0)) ∈ lieTangentSubspace 𝔩 (sym (α 0)))
        ?_ (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) ht.2
      · rintro _ ⟨A, hA, rfl⟩; exact Submodule.subset_span ⟨A, hA, rfl⟩
      · rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem ha hb
      · rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c ha
    have a2 : inducedMap (sym (α t)) * periodGraphInclusion (sym (α t)) = I • periodGraphInclusion (sym (α t)) := (((hAnalytic45 g r _ ht.1).2.1 _).2 rfl).1
    have a3 : sym (t⁻¹ • (α (0 + t) - α 0)) = t⁻¹ • (sym (α t) - sym (α 0)) := by ext i j; simp [sym_apply_index2]
    have hFromRowsEq : fromRows (1 : CoordinateFamily (g + r)) (0 : CoordinateFamily (g + r)) * (sym (α t) - sym (α 0)) = periodGraphInclusion (sym (α t)) - periodGraphInclusion (sym (α 0)) := by
      rw [fromRows_mul]; ext (i | i) j <;> simp [periodGraphInclusion]
    have hSymDiffEq : periodGraphQuotient (sym (α 0)) * (inducedMap (sym (α t)) - inducedMap (sym (α 0))) * periodGraphInclusion (sym (α t)) = (2 * I) • (sym (α t) - sym (α 0)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, a2, quotient_mul_graph_eq (hAnalytic45 g r _ h0).1, Matrix.mul_smul, Matrix.smul_mul, logDeriv2]
      module
    simp only [Function.comp_apply]
    rw [a3, Matrix.mul_smul, Matrix.mul_smul, hFromRowsEq, Matrix.mul_sub _ (periodGraphInclusion _), hSymDiffEq, smul_comm (2 * I), ← smul_sub, sub_sub_cancel]
    exact Submodule.smul_mem _ _ a1)
  simp only [sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at this
  exact (Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)).1 this

end MixedShimura2.AnalyticUniformization.SymplecticGrowth
