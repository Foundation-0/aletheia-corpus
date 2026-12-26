/- Reading edition
Collects closure properties of a vanishing order predicate under sums, continuous
multipliers and local congruence, proves Cramer type determinant identities, and assembles
the order ideal axioms from imported inputs.
-/

import Mathlib
import P.PureShimura.M.ModularJetAlgebraStatementFramework
import P.PureShimura.C.ChartDerivationsAndWronskianWeights
import P.PureShimura.V.VanishingOrderAxiomsForModularFunctions
import P.PureShimura.G.GradedAutomorphicFunctionAlgebraPart2
import P.PureShimura.K.KillingProjectionsAndAnalyticLines
import P.PureShimura.D.DomainCayleySurjectivity
import P.PureShimura.C.ComplexStructureProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Auxiliary56
open Matrix MvPolynomial Filter Topology Asymptotics

section CongruenceActions
variable {D : Datum2}

theorem continuousWithinAt_of_holomorphic (ch : FunctionalTranscendence.ThetaCoordinateChange D) (analyticity_and_normal_sums : MixedShimura2.AnalyticUniformization.AnalyticityAndNormalSums) {f : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) :
    ContinuousWithinAt f D.X y := by
  have hChartRegular := (FunctionalTranscendence.BoundedDomainChart.holomorphic ch analyticity_and_normal_sums f).1 hf
  refine ((hChartRegular _ (ch.bij.2 y hy).1).continuousAt.comp_continuousWithinAt (ch.hAnalytic2.2 y hy)).congr (fun z hz => ?_) ?_
  · simp [Function.comp, (ch.bij.2 z hz).2.1]
  · simp [Function.comp, (ch.bij.2 y hy).2.1]

theorem holomorphic_congr_on2 {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) (e : ∀ y ∈ D.X, g y = f y) : D.IsHolomorphicAtIdentity g := by
  obtain ⟨φ, a, b⟩ := hf
  exact ⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩

theorem order_mul_continuous {f c : Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ} {j : ℕ} (h : Transfer4.IsAdaptedPoint D f y j) (hc : ContinuousWithinAt c D.X y) :
    Transfer4.IsAdaptedPoint D (fun z => c z * f z) y j := by
  unfold Transfer4.IsAdaptedPoint at *
  exact ((hc.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _

theorem order_sum {ι : Type} [Fintype ι] {f : ι → Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ} {j : ℕ} (h : ∀ i, Transfer4.IsAdaptedPoint D (f i) y j) :
    Transfer4.IsAdaptedPoint D (fun z => ∑ i, f i z) y j := by
  unfold Transfer4.IsAdaptedPoint at *
  exact (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _

theorem order_congr_nhdsWithin {f f' : Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ} {j : ℕ} (e : f =ᶠ[𝓝[D.X] y] f') :
    Transfer4.IsAdaptedPoint D f y j ↔ Transfer4.IsAdaptedPoint D f' y j := by
  unfold Transfer4.IsAdaptedPoint; exact isBigO_congr e EventuallyEq.rfl

theorem order_congr_on {f f' : Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ} {j : ℕ} (e : ∀ z ∈ D.X, f z = f' z) :
    Transfer4.IsAdaptedPoint D f y j ↔ Transfer4.IsAdaptedPoint D f' y j :=
  order_congr_nhdsWithin (eventually_mem_nhdsWithin.mono fun z hz => e z hz)

theorem order_of_order_succ {f : Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ} {j : ℕ} (h : Transfer4.IsAdaptedPoint D f y (j + 1)) : Transfer4.IsAdaptedPoint D f y j := by
  unfold Transfer4.IsAdaptedPoint at *
  exact h.trans (((isBigO_refl (fun z => ‖z - y‖ ^ j) _).mul
    (((by fun_prop : Continuous fun z : Vec2 D.n ℝ => ‖z - y‖).continuousAt.tendsto.isBigO_one ℝ).mono
      nhdsWithin_le_nhds)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)

theorem eq_zero_of_order_succ {f : Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ} {j : ℕ} (h : Transfer4.IsAdaptedPoint D f y (j + 1)) (hy : y ∈ D.X) : f y = 0 := by
  unfold Transfer4.IsAdaptedPoint at h
  exact h.eq_zero_imp.self_of_nhdsWithin hy (by simp)

theorem order_of_mul_nonvanishing {f c : Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ} {j : ℕ} (h : Transfer4.IsAdaptedPoint D (fun z => c z * f z) y j)
    (hc : ContinuousWithinAt c D.X y) (h0 : c y ≠ 0) : Transfer4.IsAdaptedPoint D f y j := by
  have := order_mul_continuous h (hc.inv₀ h0)
  refine (order_congr_nhdsWithin ?_).1 this
  exact (hc.eventually_ne h0).mono fun z hz => inv_mul_cancel_left₀ hz _

theorem det_updateRow_eq_adjugate_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (i : Fin n) :
    (A.updateRow i v).det = ∑ l, (adjugate Aᵀ) i l * v l := by
  have : A.updateRow i v = ((Aᵀ).updateCol i v)ᵀ := by rw [← updateRow_transpose, transpose_transpose]
  rw [this, det_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

theorem eq_inv_det_mul_sum_updateRow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (hA : A.det ≠ 0) (l : Fin n) :
    v l = (A.det)⁻¹ * ∑ i, A i l * (A.updateRow i v).det := by
  have e : Aᵀ *ᵥ (fun i => (A.updateRow i v).det) = A.det • v := by
    have : (fun i => (A.updateRow i v).det) = adjugate Aᵀ *ᵥ v := funext fun i => by rw [det_updateRow_eq_adjugate_sum]; rfl
    rw [this, mulVec_mulVec, mul_adjugate, det_transpose, smul_mulVec, one_mulVec]
  have := congrFun e l
  simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this, inv_mul_cancel_left₀ hA]

theorem subst_computed_apply {M w : ℕ} (r : ModularFunctionAlgebra D M w) (y : D.X) : evalAtOne3 r y = r.1 (y, 1) := by
  simp [evalAtOne3, y.2]

end CongruenceActions

theorem order_ideal_axioms_of_inputs (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (analyticity_and_normal_sums : MixedShimura2.AnalyticUniformization.AnalyticityAndNormalSums) (hStruct3 : gradedModularAlgebraAxioms) (modularDerivation_holds : ModularDerivationStatement) (hLocal44 : vanishingOrderAxioms) (S : Scheme2) : vanishingIdealCompatibility S := by
  intro n
  refine ⟨0, fun D Γ M w Ξ Y s 𝔇 β hh x δ _ hCBound hAuxBound _ => ?_⟩
  obtain ⟨ch⟩ := FunctionalTranscendence.MatrixAnalyticity.ex hc ce analyticity_and_normal_sums D
  obtain ⟨_, _, hSubgroupSpec, hGammaSpec⟩ := hCBound.level2.1
  have R := hStruct3 D M w
  have polynomialGrowthFunctions : ∀ r : ModularFunctionAlgebra D M w, evalAtOne3 r ∈ D.polynomialGrowthFunctions := R.2.1
  have hMemIff : ∀ k r, r ∈ Point3 M w Γ k ↔ GeometricPointStabilizers.isAutomorphicOfWeight D Γ (w * k) (evalAtOne3 r) ∧ r.1 = hat D k (evalAtOne3 r) := R.2.2.2.2 Γ hGammaSpec
  have hMemIff8 : ∀ k r, r ∈ Point3 M w (D.level2 M) k ↔ GeometricPointStabilizers.isAutomorphicOfWeight D (D.level2 M) (w * k) (evalAtOne3 r) ∧ r.1 = hat D k (evalAtOne3 r) :=
    R.2.2.2.2 (D.level2 M) (hSubgroupSpec.trans hGammaSpec)
  have hContinuousWithin : ∀ r : ModularFunctionAlgebra D M w, ∀ y ∈ D.X, ContinuousWithinAt (evalAtOne3 r) D.X y := fun r y hy => continuousWithinAt_of_holomorphic ch analyticity_and_normal_sums (polynomialGrowthFunctions r).1 hy
  have diagonal_add2 : ∀ a b : ModularFunctionAlgebra D M w, evalAtOne3 (a + b) = fun z => evalAtOne3 a z + evalAtOne3 b z := fun a b => funext fun z => by
    unfold evalAtOne3; split_ifs <;> simp
  have diagonal_mul2 : ∀ a b : ModularFunctionAlgebra D M w, evalAtOne3 (a * b) = fun z => evalAtOne3 a z * evalAtOne3 b z := fun a b => funext fun z => by
    unfold evalAtOne3; split_ifs <;> simp
  have diagonal_zero2 : evalAtOne3 (0 : ModularFunctionAlgebra D M w) = fun _ => 0 := funext fun z => by unfold evalAtOne3; split_ifs <;> simp
  have key : ∀ (y : D.X) j (r : ModularFunctionAlgebra D M w), r ∈ vanishingIdeal4 y j ↔ Transfer4.IsAdaptedPoint D (evalAtOne3 r) y j := by
    intro y j
    let I : Ideal (ModularFunctionAlgebra D M w) :=
      { carrier := {r | Transfer4.IsAdaptedPoint D (evalAtOne3 r) y j}
        zero_mem' := by
          show Transfer4.IsAdaptedPoint D (evalAtOne3 (0 : ModularFunctionAlgebra D M w)) y j
          rw [diagonal_zero2]; unfold Transfer4.IsAdaptedPoint; exact isBigO_zero _ _
        add_mem' := fun {a b} ha hb => by
          show Transfer4.IsAdaptedPoint D (evalAtOne3 (a + b)) y j
          rw [diagonal_add2]; unfold Transfer4.IsAdaptedPoint at *; exact ha.add hb
        smul_mem' := fun c r hr => by
          show Transfer4.IsAdaptedPoint D (evalAtOne3 (c * r)) y j
          rw [diagonal_mul2]; exact order_mul_continuous hr (hContinuousWithin c y y.2) }
    have : (vanishingIdeal4 y j : Ideal (ModularFunctionAlgebra D M w)) = I := Ideal.span_eq I
    intro r; rw [this]; rfl
  obtain ⟨hβ, ⟨m, hFormSpec, -⟩, hwr⟩ := hCBound.bounded_wronskian_power_expansion
  have hHolomorphic : D.IsHolomorphicAtIdentity hh := hFormSpec.1.1
  have hs : ∀ i, D.IsHolomorphicAtIdentity (s · i) := fun i => holomorphic_congr_on2 (polynomialGrowthFunctions (x i)).1 fun z hz => by
    rw [subst_computed_apply (x i) ⟨z, hz⟩, (hAuxBound i).1]; simp [hat]
  let matrixAt : Vec2 D.n ℝ → Matrix (Fin (W.domainComplexDimension D + 1)) (Fin (W.domainComplexDimension D + 1)) ℂ := fun z =>
    of fun j => Fin.cons (s z j) fun a => W.directionalDeriv D (β a) (s · j) z
  have hW : ∀ y ∈ D.X, ContinuousWithinAt matrixAt D.X y := fun y hy => by
    refine continuousWithinAt_pi.2 fun j => continuousWithinAt_pi.2 fun l => ?_
    refine Fin.cases ?_ (fun a => ?_) l
    · simp only [matrixAt, of_apply, Fin.cons_zero]; exact continuousWithinAt_of_holomorphic ch analyticity_and_normal_sums (hs j) hy
    · simp only [matrixAt, of_apply, Fin.cons_succ]; exact continuousWithinAt_of_holomorphic ch analyticity_and_normal_sums ((modularDerivation_holds D β hβ).1 a _ _ 0 (hs j) (hs j)).1 hy
  refine ⟨⟨fun y t k r hr => ?_, fun y => ?_, fun y j k r hr => ?_⟩, fun r y j => key y j r⟩
  · have e := ((hMemIff k r).1 hr).2
    show r.1 (y, t) = t ^ k * r.1 (y, 1)
    rw [e]; simp [hat]
  · refine ⟨eq_top_iff.2 fun r _ => (key y 0 r).2 ?_, fun j r hr => ⟨(key y j r).2 (order_of_order_succ ((key y (j + 1) r).1 hr)), ?_⟩⟩
    · unfold Transfer4.IsAdaptedPoint; exact ((hContinuousWithin r y y.2).tendsto.isBigO_one ℝ).congr_right fun _ => (pow_zero _).symm
    · have := eq_zero_of_order_succ ((key y (j + 1) r).1 hr) y.2
      rw [subst_computed_apply] at this
      exact this
  · have hrM : r ∈ Point3 M w (D.level2 M) k := (hMemIff8 k r).2
      ⟨⟨((hMemIff k r).1 hr).1.1, fun γ hγ => ((hMemIff k r).1 hr).1.2 γ (hSubgroupSpec hγ)⟩, ((hMemIff k r).1 hr).2⟩
    have hD : ∀ i, ∀ z ∈ D.X, evalAtOne3 (δ i r) z = hh z * ((matrixAt z).updateRow i
        (Fin.cons (k * evalAtOne3 r z) fun a => W.directionalDeriv D (β a) (evalAtOne3 r) z)).det := fun i z hz => (hAuxBound i).2 k r hrM z hz
    have hg := (polynomialGrowthFunctions r).1
    have hEvalAtY := ((hLocal44 D).1 β (evalAtOne3 r) hβ hg y y.2).2 j
    have hadj : ContinuousWithinAt (fun z => adjugate (matrixAt z)ᵀ) D.X y :=
      (continuous_id.matrix_transpose.matrix_adjugate).continuousAt.comp_continuousWithinAt (hW y y.2)
    refine ⟨fun hr1 i => ?_, fun hD0 hr0 hδ => ?_⟩
    · rw [key]
      obtain ⟨-, ga⟩ := hEvalAtY.1 ((key y (j + 1) r).1 hr1)
      rw [order_congr_on (hD i)]
      refine order_mul_continuous ?_ (continuousWithinAt_of_holomorphic ch analyticity_and_normal_sums hHolomorphic y.2)
      rw [order_congr_on (fun z _ => det_updateRow_eq_adjugate_sum (matrixAt z) _ i)]
      refine order_sum fun l => order_mul_continuous ?_
        (((continuous_apply l).comp (continuous_apply i) :
          Continuous fun A : Matrix (Fin (W.domainComplexDimension D + 1)) (Fin (W.domainComplexDimension D + 1)) ℂ => A i l).continuousAt.comp_continuousWithinAt hadj)
      refine Fin.cases ?_ (fun a => ?_) l
      · simp only [Fin.cons_zero]
        exact order_mul_continuous (order_of_order_succ ((key y (j + 1) r).1 hr1)) continuousWithinAt_const
      · simp only [Fin.cons_succ]; exact ga a
    · have e1 : evalAlgHom4 y 1 (aeval x 𝔇) = eval (s y) 𝔇 := by
        rw [show evalAlgHom4 y 1 (aeval x 𝔇) = ((evalAlgHom4 y 1).comp (aeval x)) 𝔇 from rfl, MvPolynomial.comp_aeval]
        have hx : (fun i => evalAlgHom4 y 1 (x i)) = s y := funext fun i => by
          show (x i).1 (y, 1) = s y i
          rw [(hAuxBound i).1]; simp [hat]
        rw [hx, MvPolynomial.aeval_def, Algebra.algebraMap_self]; rfl
      rw [e1, hwr y y.2] at hD0
      obtain ⟨hLeftNeZero, hw0⟩ := mul_ne_zero_iff.1 hD0
      have hEvalYZero : evalAtOne3 r y = 0 := by rw [subst_computed_apply]; exact hr0
      have hUpdateRowRegular : ∀ i, Transfer4.IsAdaptedPoint D (fun z => ((matrixAt z).updateRow i
          (Fin.cons (k * evalAtOne3 r z) fun a => W.directionalDeriv D (β a) (evalAtOne3 r) z)).det) y j := fun i => by
        have := (key y j _).1 (hδ i)
        rw [order_congr_on (hD i)] at this
        exact order_of_mul_nonvanishing this (continuousWithinAt_of_holomorphic ch analyticity_and_normal_sums hHolomorphic y.2) hLeftNeZero
      have hDetContinuousWithin : ContinuousWithinAt (fun z => (matrixAt z).det) D.X y :=
        (continuous_id.matrix_det).continuousAt.comp_continuousWithinAt (hW y y.2)
      have hDetYNeZero : (matrixAt y).det ≠ 0 := hw0
      rw [key]
      refine hEvalAtY.2 ⟨hEvalYZero, fun a => ?_⟩
      have ev : (fun z => W.directionalDeriv D (β a) (evalAtOne3 r) z) =ᶠ[𝓝[D.X] (y : Vec2 D.n ℝ)] fun z => ((matrixAt z).det)⁻¹ *
          ∑ i, matrixAt z i a.succ * ((matrixAt z).updateRow i (Fin.cons (k * evalAtOne3 r z) fun a => W.directionalDeriv D (β a) (evalAtOne3 r) z)).det :=
        (hDetContinuousWithin.eventually_ne hDetYNeZero).mono fun z hz => by
          have := eq_inv_det_mul_sum_updateRow (matrixAt z) (Fin.cons (k * evalAtOne3 r z) fun a => W.directionalDeriv D (β a) (evalAtOne3 r) z) hz a.succ
          simpa using this
      rw [order_congr_nhdsWithin ev]
      refine order_mul_continuous (order_sum fun i => order_mul_continuous (hUpdateRowRegular i) ?_) (hDetContinuousWithin.inv₀ hDetYNeZero)
      exact ((continuous_apply a.succ).comp (continuous_apply i) :
        Continuous fun A : Matrix (Fin (W.domainComplexDimension D + 1)) (Fin (W.domainComplexDimension D + 1)) ℂ => A i a.succ).continuousAt.comp_continuousWithinAt (hW y y.2)

theorem order_ideal_axioms_hold (S : Scheme2) : vanishingIdealCompatibility S :=
  order_ideal_axioms_of_inputs PureShimura2.L.cayley_param_bijection PureShimura2.L.lie_domain_chart_structure MixedShimura2.AnalyticUniformization.Q.analyticity_and_normal_sums
    (gradedModularAlgebraAxioms_holds (PureShimura2.L.polynomial_perturbation_bounds_hold PureShimura2.L.cayley_param_bijection PureShimura2.L.lie_domain_chart_structure PureShimura2.L.bounded_frobenius_prime_holds PureShimura2.L.domain_automorphism_properties3)) section_improvement_holds vanishing_axioms_hold S

end PureShimura2.Auxiliary56
