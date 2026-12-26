/- Reading edition
Combines derivative identities, polynomial degree estimates and zero bounds for successive
function extensions to construct a bounded graph parametrization from a theta differential
system.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.AdditionalResults.P.PeriodPointCoordinateEstimates
import P.AdditionalResults.C.ComplexDegreeBoundClosure

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace GrowthBounds
namespace GraphParametrization
open Siegel2 Finset Matrix PfaffianCounting.A
open PfaffianCounting (hasGraphSizeBound W HasBoundedPartials)
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords)
open scoped ContDiff Real
variable {g : ℕ}

theorem property_upper_block_entry {X : Type} {P : (X → ℂ) → Prop} (hc : ∀ z, P fun _ => z) {S : X → CoordinateFamily g} (hS : ∀ i j, P fun x => S x i j)
    (a a' : Fin g ⊕ Fin g) : P fun x => (fromBlocks 1 (S x) 0 1 : MatrixFamily g ℂ) a a' := by
  rcases a with a | a <;> rcases a' with a' | a'
  exacts [hc _, hS _ _, hc _, hc _]

theorem property_sym_entry {X : Type} {P : (X → ℂ) → Prop} {w : X → Point3 g} (hw : ∀ p, P fun x => w x p) (i j : Fin g) :
    P fun x => sym (w x) i j := by
  obtain ⟨p, hp⟩ := exists_coord_of_sym i j
  simp only [hp]
  exact hw p

theorem initial_chain_degree_bound {b : ℕ} (hg : g + 14 ≤ b) : HasBoundedPartials b (LocalUniformization g) :=
  hasBoundedPartials_mono ((PfaffianCounting.A.function_span_algebra.1 _ _ _ 0).2.2.2.2.2.2.1 (chartFunctions_chain_and_analytic g).1).1 hg

variable {M b B : ℕ} {ν : Type} [Fintype ν] {φ : ν → Point3 g → ℂ} {ψ : Point3 g → Point3 g} {δ : archimedeanSum g → Point3 g → Point3 g}
  {G : Point3 g → MatrixFamily g ℂ} {s : Point3 g → ℂ} {T : (KernelTestBounds g → ℝ) → Point3 g} {L : List (hasGraphSizeBound (KernelTestBounds g))}

theorem partial_comp_eq_sum_directional (hTSmooth2 : ContDiff ℝ ω T) (hFderivEq : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => signMatrix t k) t ξ • δ k (T t))
    {f : Point3 g → ℂ} {t : KernelTestBounds g → ℝ} (hf : DifferentiableAt ℂ f (T t)) (j : KernelTestBounds g) :
    complexPartial j (fun t => f (T t)) t = ∑ k, complexPartial j (fun t => signMatrix t k) t * fderiv ℂ f (T t) (δ k (T t)) := by
  rw [complexPartial, (fderiv_complex_comp_real hf (hTSmooth2.differentiable (by simp) t) _).2, hFderivEq, map_sum]
  simp only [map_smul, smul_eq_mul, complexPartial]

omit [Fintype ν] in
theorem complex_degree_of_polynomial_comp (degreeHyp : ComplexDegreeClosureRules) (HasPairedFlagTransfer : ∀ t, T t ∈ LevelFunction g) (hφ : ∀ a, ComplexDegreeBound L 1 fun t => φ a (T t)) {f : Point3 g → ℂ} (hf : Place2 φ b f) :
    ComplexDegreeBound L b fun t => f (T t) := by
  obtain ⟨P, h1, h2⟩ := hf
  simp only [h2 _ (HasPairedFlagTransfer _)]
  exact complexDegreeBound_mono_degree ((degreeHyp _ L 1 b 0 0).2.2.2.1 ν _ P hφ h1) (mul_one b).le

theorem exists_bounded_family2 (hInitialChain : InitialChainZeroBound) (adj : AlgebraicExtensionZeroBound) (degreeHyp : ComplexDegreeClosureRules) (h : BoundedThetaDifferentialSystem M b φ ψ δ G s) (hg : g + 14 ≤ b) (hB : 16 * (b * b) ≤ B)
    (hTSmooth2 : ContDiff ℝ ω T) (HasPairedFlagTransfer : ∀ t, T t ∈ LevelFunction g ∧ T t + ψ (T t) = signMatrix t)
    (hFderivEq : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => signMatrix t k) t ξ • δ k (T t)) :
    ∃ L, (∀ u ∈ LocalUniformization g, u ∈ L) ∧ (∀ a, ComplexDegreeBound L 1 fun t => φ a (T t)) ∧ HasBoundedPartials (3 * b) L ∧ TowerZeroBound L 5 B := by
  obtain ⟨L, a1, a2, a3, hImEq6⟩ := (degreeHyp _ (LocalUniformization g) (3 * b) 0 0 0).2.2.2.2 ν fun a t => φ a (T t)
  have hAnalytic2 : ∀ a, ContDiff ℝ ω fun t => φ a (T t) := fun a => contDiff_analytic_comp (fun t => h.hAnalytic2 a _ (HasPairedFlagTransfer t).1) hTSmooth2
  have b1 : 16 * b ≤ B := by nlinarith
  have q := fun a => show ∃ q : ℕ → ComplexFunction (KernelTestBounds g), (∀ k, ComplexDegreeBound (LocalUniformization g) B (q k)) ∧
      (∀ t, ∑ k ∈ range (B + 1), q k t * φ a (T t) ^ k = 0) ∧
      ∃ t, ∑ k ∈ range B, (k + 1) * q (k + 1) t * φ a (T t) ^ k ≠ 0 by
    obtain ⟨P, p0, p1, p2⟩ := h.alg a
    obtain ⟨R, r1, r2, ⟨k, hK2⟩, hR⟩ := exists_nonzero_coeffs_option_eval p0 p1 (show b ≤ B by omega)
    refine sector_and_auxiliary_inputs (fun c _ => complexDegreeBound_const_mul c) _ (show b ≤ B by omega)
      (q := fun k t => MvPolynomial.eval (fun p => Complex.exp (2 * π * Complex.I * signMatrix t p)) (R k))
      (fun k => complexDegreeBound_mono_degree ((degreeHyp _ (LocalUniformization g) 7 b 0 0).2.2.2.1 _ _ (R k) complexDegreeBound_exp_periodPoint (r1 k)) (by omega))
      (fun k l t => by rw [r2 k l, map_zero]) (fun t => ?_) ⟨k, not_forall.1 fun e => hK2 (base_witness_of_siegel_input e)⟩
    rw [hR, ← (HasPairedFlagTransfer t).2]
    exact p2 _ (HasPairedFlagTransfer t).1
  choose q hMulLe58 hMulLeSq2 hProdLe22 using q
  refine ⟨L, a2, a3, hImEq6 (initial_chain_degree_bound (by omega)) fun a => ⟨fun _ => (hAnalytic2 a).of_le le_top, fun j => ?_⟩,
    adj _ (LocalUniformization g) L 4 B ν _ q (by omega) (hInitialChain _ _ B (by omega) ((chartFunctions_length_le g).trans (by nlinarith))
      (((PfaffianCounting.A.function_span_algebra.1 _ _ _ 0).2.2.2.2.2.2.1 (chartFunctions_chain_and_analytic g).1).2.1 _ (by omega))) (fun u hu => (initial_chain_degree_bound hg u hu).1)
      (h.card.trans (by omega)) (fun a _ => (hAnalytic2 a).of_le le_top) hMulLe58 hMulLeSq2 (fun a => dense_ne_zero_of_analytic (ContDiff.sum fun k _ =>
        (contDiff_const.mul (contDiff_of_complexDegreeBound (chartFunctions_chain_and_analytic g).2 (hMulLe58 a _))).mul ((hAnalytic2 a).pow k)) (hProdLe22 a)) a1⟩
  rw [show complexPartial j (fun t => φ a (T t)) = _ from funext fun t => partial_comp_eq_sum_directional hTSmooth2 hFderivEq (h.hAnalytic2 a _ (HasPairedFlagTransfer t).1).differentiableAt j]
  exact complexDegreeBound_sum _ fun k => complexDegreeBound_mono_degree (complexDegreeBound_mul (complexDegreeBound_mono_list a2 ((smooth_and_partial_bound degreeHyp (complexDegreeBound_periodPoint k) (initial_chain_degree_bound hg)).2 j))
    (complex_degree_of_polynomial_comp degreeHyp (fun t => (HasPairedFlagTransfer t).1) a3 (h.extended_group_law_consequences a k))) (by omega)

def parameterFamily2 (g : ℕ) : IsSplitGadget g ⊕ (Fin g × Fin g) ⊕ Fin g → hasGraphSizeBound (KernelTestBounds g) :=
  Sum.elim leftParameter (Sum.elim (fun p => nu2 p.1 p.2) fun k => hIdem4 (k + 1))

theorem weighted_block_degree_and_abs_bound (l : IsSplitGadget g ⊕ (Fin g × Fin g) ⊕ Fin g) : parameterFamily2 g l ∈ W (LocalUniformization g) ^ (g + 1) ∧ ∀ t, |parameterFamily2 g l t| ≤ 4 ^ g := by
  have c : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  rcases l with p | p | k
  · exact ⟨PfaffianCounting.A.up (by omega) (pow_span_arctan_le_chart (scaled_arctan_mem_W_pow_one (.inl p))), fun t => (abs_scaledArctan_lt_one _).le.trans c⟩
  · exact ⟨PfaffianCounting.A.up (by omega) (pow_span_arctan_le_chart (nu_mem_W_pow_one p.1 p.2)), fun t => ((wittVariables t).le _ _).trans c⟩
  · exact ⟨PfaffianCounting.A.up (by omega) (pow_span_arctan_le_chart (exp_two_pi_mem (k + 1))), fun t => (abs_of_pos (cumProd_pos _ t)).trans_le
      ((cumProd_le_pow_four_mul (Nat.zero_le _) k.2 t).trans_eq (mul_one _))⟩

theorem extend_bounded_family (lin : GaloisAnnihilatorHeightBound) (degreeHyp : ComplexDegreeClosureRules) (h : BoundedThetaDifferentialSystem M b φ ψ δ G s) (hg : g + 14 ≤ b) (hn : levelBoundConstant g ≤ b) (hB : 16 * (b * b) ≤ B)
    (hB' : b ^ 8 ≤ B) (hTSmooth2 : ContDiff ℝ ω T) (HasPairedFlagTransfer : ∀ t, T t ∈ LevelFunction g ∧ T t + ψ (T t) = signMatrix t)
    (hFderivEq : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => signMatrix t k) t ξ • δ k (T t))
    (hDerivBound7 : ∀ t ξ, normalizedDeviationSum (T t) (fderiv ℝ T t ξ) ≤ (levelBoundConstant g : ℝ) ^ 7 * ∑ l, |fderiv ℝ (parameterFamily2 g l) t ξ|)
    (l1 : ∀ u ∈ LocalUniformization g, u ∈ L) (routing_lower_bound : ∀ a, ComplexDegreeBound L 1 fun t => φ a (T t)) (hBoundedPartials : HasBoundedPartials (3 * b) L) (hTowerZero : TowerZeroBound L 5 B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ a a', ComplexDegreeBound L' 4 fun t => G (T t) a a') ∧ HasBoundedPartials (4 * b) L' ∧ TowerZeroBound L' 9 B := by
  have b1 : 16 * b ≤ B := by nlinarith
  have hBLe : (b : ℝ) ≤ B := Nat.cast_le.2 (by omega)
  obtain ⟨C, hC⟩ : ∃ C : Point3 g → MatrixFamily g ℂ, C = fun v => G v * fromBlocks 1 (-sym (v + ψ v)) 0 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (KernelTestBounds g → ℝ) → MatrixFamily g ℂ, P = fun t => fromBlocks 1 (sym (signMatrix t)) 0 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (KernelTestBounds g → ℝ) → MatrixFamily g ℂ, N = fun t => fromBlocks 1 (-sym (signMatrix t)) 0 1 := ⟨_, rfl⟩
  have rowSchedule : ∀ i j, AdmissibleSubspaceSequence (fun _ => b) fun v => C v i j := hC ▸ h.rowSchedule
  have e0 : G = fun v => C v * fromBlocks 1 (sym (v + ψ v)) 0 1 := funext fun v => by
    rw [hC, Matrix.mul_assoc, blockShear_neg_mul_self, Matrix.mul_one]
  have e1 : ∀ t, G (T t) = C (T t) * P t := fun t => by simp only [hP, ← (HasPairedFlagTransfer t).2]; exact congrFun e0 _
  have e2 : ∀ t, C (T t) = G (T t) * N t := fun t => by simp only [hN, ← (HasPairedFlagTransfer t).2, hC]
  have hPDegree : ∀ i j, ComplexDegreeBound (LocalUniformization g) 3 fun t => P t i j := hP ▸ property_upper_block_entry (complexDegreeBound_const 3) (property_sym_entry complexDegreeBound_periodPoint)
  have hNDegree : ∀ i j, ComplexDegreeBound (LocalUniformization g) 3 fun t => N t i j := hN ▸ property_upper_block_entry (complexDegreeBound_const 3) fun i j => neg3 (property_sym_entry complexDegreeBound_periodPoint i j)
  have hDiffAt : ∀ t i j, DifferentiableAt ℂ (fun v => G v i j) (T t) := fun t i j => by
    rw [e0]
    simp only [Matrix.mul_apply]
    exact .fun_sum fun k _ => (rowSchedule i k _ (HasPairedFlagTransfer t).1).1.differentiableAt.fun_mul
      (property_upper_block_entry (P := fun f => DifferentiableAt ℂ f (T t)) differentiableAt_const
        (property_sym_entry (P := fun f => DifferentiableAt ℂ f (T t)) fun p => (differentiableAt_apply p _).fun_add (h.small p _ (HasPairedFlagTransfer t).1).1.differentiableAt) k j)
  have hAnalytic2 : ∀ i j, IsSmoothComplexFunction fun t => C (T t) i j := fun i j _ => (contDiff_analytic_comp (fun t => (rowSchedule i j _ (HasPairedFlagTransfer t).1).1) hTSmooth2).of_le le_top
  choose Ω hLinSpec three_le_two_pow_I_one using h.lin
  obtain ⟨O, hO⟩ : ∃ O : KernelTestBounds g → (KernelTestBounds g → ℝ) → MatrixFamily g ℂ, O = fun j t => P t *
    ((∑ k, complexPartial j (fun t => signMatrix t k) t • Ω k (T t)) * N t + of fun a a' => complexPartial j (fun t => N t a a') t) := ⟨_, rfl⟩
  have hODegree : ∀ j a a', ComplexDegreeBound L (3 * b) fun t => O j t a a' := fun j a a' => by
    rw [hO]
    refine complexDegreeBound_mono_degree (complexDegreeBound_matrix_mul (fun a a' => complexDegreeBound_mono_list l1 (hPDegree a a')) (D' := 3 + b + b + 3) (fun a a' => ?_) a a') (by omega)
    simp only [Matrix.add_apply, of_apply]
    refine complexDegreeBound_add (complexDegreeBound_matrix_mul (fun a a' => ?_) (fun a a' => complexDegreeBound_mono_list l1 (hNDegree a a')) a a')
      (complexDegreeBound_mono_degree (complexDegreeBound_mono_list l1 ((smooth_and_partial_bound degreeHyp (hNDegree a a') (initial_chain_degree_bound hg)).2 j)) (by omega))
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact complexDegreeBound_sum _ fun k => complexDegreeBound_mul (complexDegreeBound_mono_list l1 ((smooth_and_partial_bound degreeHyp (complexDegreeBound_periodPoint k) (initial_chain_degree_bound hg)).2 j))
      (complex_degree_of_polynomial_comp degreeHyp (fun t => (HasPairedFlagTransfer t).1) routing_lower_bound (hLinSpec k a a'))
  have hDerivMul : ∀ j t a a', complexPartial j (fun t => C (T t) a a') t = (C (T t) * O j t) a a' := fun j t a a' => by
    have k : (of fun a a' => fderiv ℝ (fun t => G (T t) a a') t (Pi.single j 1)) =
        G (T t) * ∑ k, complexPartial j (fun t => signMatrix t k) t • Ω k (T t) := Matrix.ext fun a a' => by
      refine (partial_comp_eq_sum_directional hTSmooth2 hFderivEq (hDiffAt t a a') j).trans ?_
      simp only [three_le_two_pow_I_one _ _ (HasPairedFlagTransfer t).1, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hO, ← Matrix.mul_assoc, ← e1, Matrix.mul_add, ← Matrix.mul_assoc, ← k]
    simp only [e2]
    exact fderiv_matrix_mul_apply (fun a a' => (fderiv_complex_comp_real (hDiffAt t a a') (hTSmooth2.differentiable (by simp) t) 0).1)
      (fun a a' => (contDiff_of_complexDegreeBound (chartFunctions_chain_and_analytic g).2 (hNDegree a a')).differentiable (by simp) t) a a'
  choose C' c1 c2 using fun t => exists_bounded_right_inverse_symplectic_shear (b := b) (Matrix.ext fun i j => sym_symm (T t + ψ (T t)) j i) (h.sp _ (HasPairedFlagTransfer t).1).1
    fun i j => (h.rowSchedule i j _ (HasPairedFlagTransfer t).1).2.1
  obtain ⟨L', a1, a2, a3, hImEq6⟩ := (degreeHyp _ L (4 * b) 0 0 0).2.2.2.2 _ fun (p : _ × _) t => C (T t) p.1 p.2
  have hKernel11 := card_upperPairs_le g
  have hOneLeB : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (by omega)
  have hBPowLe : (b : ℝ) ^ 8 ≤ B := by exact_mod_cast hB'
  refine ⟨L', a2, fun a a' => ?_, hImEq6 (hasBoundedPartials_mono hBoundedPartials (by omega)) fun p => ⟨hAnalytic2 _ _, fun j => ?_⟩,
    lin _ L L' 5 B _ _ (fun t => C (T t)) C' O (parameterFamily2 g) (by omega) (by omega) hTowerZero (hasBoundedPartials_mono hBoundedPartials (by omega))
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
      (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; nlinarith) hAnalytic2
      (fun j a a' => complexDegreeBound_mono_degree (hODegree j a a') (by omega)) hDerivMul
      (fun t => ⟨hC ▸ c1 t, fun a a' => ⟨(rowSchedule a a' _ (HasPairedFlagTransfer t).1).2.1.trans hBLe, (c2 t a a').trans ?_⟩⟩)
      (fun l => ⟨PfaffianCounting.A.up (by omega) (sub2 l1 (weighted_block_degree_and_abs_bound l).1), fun t => ((weighted_block_degree_and_abs_bound l).2 t).trans ?_⟩) (fun t ξ a a' => ?_) a1⟩
  · simp only [e1]
    exact complexDegreeBound_matrix_mul (fun a a' => a3 (a, a')) (fun a a' => complexDegreeBound_mono_list a2 (complexDegreeBound_mono_list l1 (hPDegree a a'))) a a'
  · rw [show complexPartial j (fun t => C (T t) p.1 p.2) = _ from funext fun t => hDerivMul j t _ _]
    exact complexDegreeBound_mono_degree (complexDegreeBound_matrix_mul (fun a a' => a3 (a, a')) (fun a a' => complexDegreeBound_mono_list a2 (hODegree j a a')) _ _) (by omega)
  · have k : 4 * g ^ 2 * b ≤ B := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 4 ≤ b by omega)
      (Nat.pow_le_pow_left (show g ≤ b by omega) 2))) (((show _ = b ^ 4 by ring).trans_le
        (Nat.pow_le_pow_right (by omega) (by norm_num))).trans hB')
    exact_mod_cast k
  · nlinarith [(towerConstant_bounds g).2.2.1, (Nat.cast_le (α := ℝ)).2 hn, mul_nonneg (g.cast_nonneg (α := ℝ)) (pow_pos (four_pos (α := ℝ)) g).le,
      pow_pos (four_pos (α := ℝ)) g]
  · rw [(fderiv_complex_comp_real (rowSchedule a a' _ (HasPairedFlagTransfer t).1).1.differentiableAt (hTSmooth2.differentiable (by simp) t) ξ).2]
    refine ((rowSchedule a a' _ (HasPairedFlagTransfer t).1).2.2 _).trans ((mul_le_mul_of_nonneg_left (hDerivBound7 t ξ) b.cast_nonneg).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.2 hn) 7) b.cast_nonneg).trans_eq (pow_succ' _ 7).symm).trans hBPowLe) (sum_nonneg fun _ _ => abs_nonneg _)

theorem bounds_of_slot_degree_le (h : slotDegree 3 (g + 8) ≤ b) : g + 14 ≤ b ∧ levelBoundConstant g ≤ b ∧ 16 * (b * b) ≤ E 1 b ∧ b ^ 8 ≤ E 1 b := by
  have h1 : g + 4 < 2 ^ (g + 4) := Nat.lt_two_pow_self
  have h2 : levelBoundConstant g ≤ b := le_trans (Nat.pow_le_pow_right two_pos ((Nat.pow_le_pow_left h1.le 2).trans
    ((pow_mul 2 _ 2).ge.trans (Nat.pow_le_pow_right two_pos
      (show (g + 4) * 2 ≤ 2 ^ (g + 4 + 4) by rw [pow_add 2 (g + 4)]; omega))))) h
  have h3 : ScaleAtLeast65536 b := le_trans (Nat.pow_le_pow_right two_pos (show 16 ≤ (g + 4) ^ 2 by nlinarith)) h2
  have h4 : (g + 4) ^ 2 < levelBoundConstant g := Nat.lt_two_pow_self
  have a : Le 0 b b := Le.pairSub le_rfl
  exact ⟨by nlinarith, h2, le_E_one_of_Le h3 (Le.mul Le.discriminant_estimates_le_bound (a.mul a)).mono, le_E_one_of_Le h3 (a.pow Le.discriminant_estimates_le_bound).mono⟩

end GraphParametrization
open GraphParametrization

theorem graph_parametrization_of_zero_bounds (hInitialChain : InitialChainZeroBound) (adj : AlgebraicExtensionZeroBound) (lin : GaloisAnnihilatorHeightBound) (cls : SchemeClassFromZeroBound) (degreeHyp : ComplexDegreeClosureRules) : ThreeCirclesBound := by
  rintro g M b hb ⟨ν, _, φ, ψ, δ, G, s, h⟩
  obtain ⟨n1, hSup, hSample, hPeriod⟩ := bounds_of_slot_degree_le hb
  generalize E 1 b = B at hSample hPeriod ⊢
  have b1 : 16 * b ≤ B := by nlinarith
  obtain ⟨T, hTSmooth2, HasPairedFlagTransfer, hSpec, hFderivEq, hDerivBound7⟩ := exists_analytic_solution_and_fderiv_bound h.small h.dual
  obtain ⟨L₁, a1, a2, a3, hImEq6⟩ := exists_bounded_family2 hInitialChain adj degreeHyp h n1 hSample hTSmooth2 HasPairedFlagTransfer hFderivEq
  obtain ⟨L₂, c1, c2, hL2Spec, hSlots⟩ := extend_bounded_family lin degreeHyp h n1 hSup hSample hPeriod hTSmooth2 HasPairedFlagTransfer hFderivEq (fun t ξ =>
    have k := fun l => Finset.single_le_sum (f := fun l => |fderiv ℝ (parameterFamily2 g l) t ξ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    hDerivBound7 t ξ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun p => k (.inl p)) (fun i j => k (.inr (.inl (i, j))))
      fun i => k (.inr (.inr i))) a1 a2 a3 hImEq6
  have g2 : ∀ i j, ComplexDegreeBound L₂ 4 fun t => (G (T t)).toBlocks₂₂ i j := fun i j => c2 _ _
  have sp := fun t => (h.sp _ (HasPairedFlagTransfer t).1).2
  obtain ⟨L₃, d1, d2, d3, hL3Spec⟩ := exists_extension_with_inverse adj degreeHyp (by omega) (show 4 * b ≤ B by omega)
    (complexDegreeBound_mono_degree (complexDegreeBound_det g2) (by rw [Fintype.card_fin]; omega)) (fun t => (sp t).2) hL2Spec hSlots
  obtain ⟨K, hK⟩ := cls _ L₃ 14 B (by omega) (by omega) (hasBoundedPartials_mono d3 (by omega)) fun κ _ _ n e S H P u1 hLeMul hU3 u4 hFinal =>
    (hL3Spec κ n e S H P u1 hLeMul hU3 u4 hFinal).trans ((PfaffianCounting.A.function_span_algebra.2.2 _ 14 S S).2.1 (by omega) le_rfl)
  have hKernel11 := card_upperPairs_le g
  refine ⟨KernelTestBounds g, inferInstance, inferInstance, L₃, K, fun t => Siegel2.AnalyticUniformization.sym (T t), fun t => if s (T t) = 0 then 1 else s (T t),
    by rw [Fintype.card_sum]; nlinarith, hK, continuous_matrix (property_sym_entry (P := Continuous) fun p =>
      (continuous_apply p).comp hTSmooth2.continuous), fun t t' e => ?_, fun t => ⟨⟨?_, posDef_of_symm_pos_quadratic ?_ fun m hm => ?_⟩, ?_⟩, hSpec,
    fun i j => ?_, fun c => ?_⟩
  · have e1 : T t = T t' := funext fun p => (sym_norm_le _ p.2).symm.trans ((congrFun₂ e _ _).trans (sym_norm_le _ p.2))
    have e2 : signMatrix t = signMatrix t' := by rw [← (HasPairedFlagTransfer t).2, ← (HasPairedFlagTransfer t').2, e1]
    exact eq_of_real_imag_coords_eq (fun p => by rw [← periodPoint_re, ← periodPoint_re, e2]) fun i j l =>
      (periodPoint_im t ⟨(i, j), l⟩).symm.trans (e2 ▸ periodPoint_im t' ⟨(i, j), l⟩)
  · exact Matrix.ext fun i j => sym_symm _ j i
  · exact Matrix.ext fun i j => congrArg Complex.im (sym_symm _ j i)
  · have hPos : (0 : ℝ) < levelBoundConstant g := by linarith [(towerConstant_bounds g).2.2.2]
    exact (mul_pos_iff_of_pos_left hPos).1 ((Finset.sum_nonneg fun i _ => mul_nonneg
      ((mul_pos_iff_of_pos_left hPos).1    (one_pos.trans ((HasPairedFlagTransfer t).1.1 i))).le (sq_nonneg _)).trans_lt ((HasPairedFlagTransfer t).1.2.2.1 m hm))
  · beta_reduce
    split_ifs with e
    exacts [one_ne_zero, e]
  · have e : ∀ t, Siegel2.AnalyticUniformization.sym (T t) i j = ((G (T t)).toBlocks₂₂.det)⁻¹ *
        ((G (T t)).toBlocks₁₂ * (G (T t)).toBlocks₂₂.adjugate) i j := fun t => by
      rw [(sp t).1, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ (sp t).2]
    simp only [e]
    exact complexDegreeBound_mono_degree (complexDegreeBound_mul d2 (complexDegreeBound_mono_list d1 (complexDegreeBound_matrix_mul (fun i j => c2 (.inl i) (.inr j)) (complexDegreeBound_adjugate g2) i j)))
      (by rw [Fintype.card_fin]; omega)
  · obtain ⟨a, k⟩ := h.bound_of_combined_polynomial_families c
    simp only [if_neg (k _ (HasPairedFlagTransfer _).1).1, ← (k _ (HasPairedFlagTransfer _).1).2]
    exact complexDegreeBound_mono_degree (complexDegreeBound_mono_list d1 (complexDegreeBound_mono_list c1 (a2 a))) (by omega)

end GrowthBounds
