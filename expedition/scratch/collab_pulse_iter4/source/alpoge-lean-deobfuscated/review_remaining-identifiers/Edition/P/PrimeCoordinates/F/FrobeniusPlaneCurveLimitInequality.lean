/- Reading edition
Proves continuity of squared norms of Frobenius-rescaled projective limits and their
invariance under Frobenius scaling. Combines these with integer approximations to derive
the line-sum inequality from a counting hypothesis.
-/

module
public import P.PrimeCoordinates.P.PlaneCurveHeightBoundData
public import P.Auxiliary.G.GradedJetMapOnProjectiveFiltrations
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2
public import P.PrimeCoordinates.P.ProjectiveLineFirstMomentsPart2
import P.Auxiliary.O.OppositeFiltrationsAndCellSplits
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace GradedEstimates2
open MetricCone LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
omit [Infinite K] in
private theorem frobenius_Q_eq_pow (f : ℕ) : (FrobeniusData.iterateFrobenius2 K p).Q f = (p : ℝ≥0) ^ f := Nat.cast_pow p f

theorem gram_support_fiber_opposite_eq_sum {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : Filtration2.IsOpposite n n')
    (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) (s : OnePoint K) : pairing2 (supportFiberLimit p N z s) n' = ∑ v ∈ N, pairing2 (z v) n' := by
  have hh := (hn.compatible_iff_inner_add_eq_zero _).1 (support_fiber_cancels_on_steps p N z s hn hk)
  have hsum : ∑ v ∈ N, pairing2 (z v) n' = -∑ v ∈ N, pairing2 (z v) n := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v hv => by linarith [(hn.compatible_iff_inner_add_eq_zero _).1 (hk v hv)]
  linarith [sum_gram_le_supportFiberLimit p N z s n, sum_gram_le_supportFiberLimit p N z s n']
theorem sq_norm_shifted_support_fiber_eq {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : Filtration2.IsOpposite n n')
    (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) (a : ℝ≥0) (s s' : OnePoint K) :
    norm2 (supportFiberLimit p N z s ⊞₂ a • n') ^ 2 = norm2 (supportFiberLimit p N z s' ⊞₂ a • n') ^ 2 := by
  rw [normOf_box_sq, normOf_box_sq, inner_smul_right2, inner_smul_right2, gram_support_fiber_opposite_eq_sum hn hk,
    gram_support_fiber_opposite_eq_sum hn hk, norm_supportFiberLimit_indep p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]
private theorem continuous_of_dist_le_sum {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (N : Finset ι) {F : (ι → X) → Y} (h : ∀ z z', dist (F z) (F z') ≤ ∑ v ∈ N, dist (z v) (z' v)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => h z z₀) ?_
  simpa using tendsto_finsetSum N fun v _ =>
    ((continuous_apply v).dist continuous_const).tendsto (f := fun z : ι → X => dist (z v) (z₀ v)) z₀
theorem continuous_sq_norm2 {X : Type*} [MetricSpace X] [MetricCone X] : Continuous fun x : X => norm2 x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2
theorem continuous_projective_support_limit (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F => projectiveLimit p N z :=
  continuous_of_dist_le_sum N fun z z' => (projective_limit_condition p N z).dist_le2 (projective_limit_condition p N z')
theorem continuous_genericFiber (s : OnePoint K) : Continuous fun ξ : FrobeniusProjectiveFiltration p M => ξ.eval2 s :=
  (LipschitzWith.of_dist_le_mul fun ξ η => by
    simpa using ProjectiveFiltration.dist_genericFiber_le ξ η s : LipschitzWith 1 fun ξ : FrobeniusProjectiveFiltration p M => ξ.eval2 s).continuous
theorem continuous_graded_jet_space (f : ℕ) (s : OnePoint K) (c : CellDecomposition M) : Continuous fun ξ : FrobeniusProjectiveFiltration p M => ξ.gradedJetSpace f s c :=
  (LipschitzWith.of_dist_le_mul fun ξ η => by
    simpa using ProjectiveFiltration.dist_gradedJetSpace_le ξ η f s c : LipschitzWith 1 fun ξ : FrobeniusProjectiveFiltration p M => ξ.gradedJetSpace f s c).continuous
theorem continuous_support_fiber_limit (N : Finset (OnePoint K)) (s : OnePoint K) : Continuous fun z : OnePoint K → M.F => supportFiberLimit p N z s :=
  continuous_of_dist_le_sum N fun z z' => dist_supportFiberLimit_le p N z z' s
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem continuous_prime_field_extension [Algebra (ZMod p) K] {y : T → OnePoint (ZMod p) → M.F} (h : ∀ t, Continuous (y · t)) :
    Continuous fun x => extendProjectiveFamily p (y x) := continuous_pi fun _ => h _
end Continuity

variable [Algebra (ZMod p) K]
def lhs (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) : ℝ :=
  ∑ j, norm2 (projectiveLimit p (primeFieldProjectivePoints p K) (parallelLineFamily z₀ z j)) ^ 2 + ∑ a, ∑ b, norm2 (projectiveLimit p (primeFieldProjectivePoints p K) (incidentLineFamily z a b)) ^ 2 -
    p * (norm2 z₀ ^ 2 + ∑ j, ∑ a, norm2 (z j a) ^ 2)
def rowJet (f : ℕ) (c : CellDecomposition M) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : M.F :=
  (projectiveLimit p (primeFieldProjectivePoints p K) (parallelLineFamily (((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z) z j)).gradedJetSpace f OnePoint.infty c
def rhs (f : ℕ) (c : CellDecomposition M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) : ℝ :=
  norm2 (supportFiberLimit p (primeFieldProjectivePoints p K) (extendProjectiveFamily p (rowJet f c z)) s ⊞₂ (p : ℝ≥0) • ((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z') ^ 2
theorem continuous_row_support_limit (z₀ : M.F) (j : OnePoint (ZMod p)) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => projectiveLimit p (primeFieldProjectivePoints p K) (parallelLineFamily z₀ z j) := by
  refine (continuous_projective_support_limit (p := p) _).comp (continuous_prime_field_extension
    (y := fun (z : OnePoint (ZMod p) → ZMod p → M.F) t => t.elim z₀ (z j)) fun t => ?_)
  induction t using OnePoint.rec with
  | infty => exact continuous_const
  | coe a => exact (continuous_apply a).comp (continuous_apply j)
theorem continuous_line_support_limit (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => projectiveLimit p (primeFieldProjectivePoints p K) (incidentLineFamily z a b) := by
  refine (continuous_projective_support_limit (p := p) _).comp (continuous_prime_field_extension
    (y := fun (z : OnePoint (ZMod p) → ZMod p → M.F) t => t.elim (z OnePoint.infty b) fun s : ZMod p => z s (a + s * b)) fun t => ?_)
  induction t using OnePoint.rec with
  | infty => exact (continuous_apply b).comp (continuous_apply _)
  | coe s => exact (continuous_apply (a + s * b)).comp (continuous_apply (s : OnePoint (ZMod p)))
theorem continuous_lhs (z₀ : M.F) : Continuous (lhs (p := p) z₀) :=
  ((continuous_finsetSum _ fun j _ => continuous_sq_norm2.comp (continuous_row_support_limit z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_sq_norm2.comp (continuous_line_support_limit a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun a _ => continuous_sq_norm2.comp ((continuous_apply a).comp (continuous_apply j)))))
theorem continuous_rhs (f : ℕ) (c : CellDecomposition M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have hj (j : OnePoint (ZMod p)) : Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => rowJet (K := K) f c z j :=
    (continuous_graded_jet_space f OnePoint.infty c).comp (continuous_row_support_limit _ j)
  have hg : Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => supportFiberLimit p (primeFieldProjectivePoints p K) (extendProjectiveFamily p (rowJet f c z)) s :=
    (continuous_support_fiber_limit _ s).comp (continuous_prime_field_extension (y := rowJet f c) hj)
  have := (continuous_sq_norm2 (X := TriBits M)).comp ((continuous_box (X := TriBits M)).comp
    (hg.prodMk (continuous_const (y := (p : ℝ≥0) • ((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z'))))
  exact this
theorem rhs_independent_of_point (f : ℕ) (c : CellDecomposition M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K) :
    rhs f c z s = rhs f c z s' := sq_norm_shifted_support_fiber_eq (c.of_equiv2.smul _) (fun _ _ => c.of_equiv2.compatible_smul_pair (ProjectiveFiltration.gradedJetSpace_cancels _ _ _ _) _) _ s s'

section GridBounded
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerStep (y t) R) (e : ℕ)
include hy
theorem scaled_fiber_eq_truncated_fiber (s : OnePoint K) : supportFiberLimit p (primeFieldProjectivePoints p K) (extendProjectiveFamily p fun t => ((FrobeniusData.iterateFrobenius2 K p).Q e)⁻¹ • y t) s =
    ((FrobeniusData.iterateFrobenius2 K p).Q e)⁻¹ • truncatedSupportFiber (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) R (invFrobeniusPow p e s) := by
  have hQ : (FrobeniusData.iterateFrobenius2 K p).Q e ≠ 0 := (FrobeniusData.qpow_pos _ e).ne'
  have h1 : supportFiberLimit p (primeFieldProjectivePoints p K) (fun v => (p : ℝ≥0) ^ e • extendProjectiveFamily p (fun t => ((FrobeniusData.iterateFrobenius2 K p).Q e)⁻¹ • y t) v)
      (invFrobeniusPow p e s) = (p : ℝ≥0) ^ e • supportFiberLimit p (primeFieldProjectivePoints p K) (extendProjectiveFamily p fun t => ((FrobeniusData.iterateFrobenius2 K p).Q e)⁻¹ • y t) s :=
    supportFiberLimit_prime_smul p _ s Finset.univ e
  have h2 : (fun v => (p : ℝ≥0) ^ e • extendProjectiveFamily p (fun t => ((FrobeniusData.iterateFrobenius2 K p).Q e)⁻¹ • y t) v) = extendProjectiveFamily p y := by
    funext v; simp only [extendProjectiveFamily, smul_smul, ← frobenius_Q_eq_pow (K := K) e, mul_inv_cancel₀ hQ, one_smul]
  rw [h2, supportFiberLimit_eq_truncated p (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) _ fun v _ => hy _] at h1
  rw [h1, ← frobenius_Q_eq_pow (K := K) e, smul_smul, inv_mul_cancel₀ hQ, one_smul]
theorem scaled_limit_eq_generated_filtration : projectiveLimit p (primeFieldProjectivePoints p K) (extendProjectiveFamily p fun t => ((FrobeniusData.iterateFrobenius2 K p).Q e)⁻¹ • y t) =
    ((FrobeniusData.iterateFrobenius2 K p).Q e)⁻¹ • (chartSupportData (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) R).supportFiltration.generatedFiltration (FrobeniusData.iterateFrobenius2 K p) e := by
  refine ProjectiveFiltration.ext_genericFiber _ _ fun s => ?_
  rw [generic_fiber_projective_limit, ProjectiveFiltration.eval_smul_of_ne_zero, SaturatedFiltration.genericFiber_generatedFiltration, scaled_fiber_eq_truncated_fiber hy e s]
  rfl
theorem norm_scaled_limit_eq_truncated_norm : norm2 (projectiveLimit p (primeFieldProjectivePoints p K) (extendProjectiveFamily p fun t => ((FrobeniusData.iterateFrobenius2 K p).Q e)⁻¹ • y t)) =
    ((FrobeniusData.iterateFrobenius2 K p).Q e)⁻¹ * norm2 (truncatedSupportFiber (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) R OnePoint.infty) := by
  rw [norm_projective_limit_eq_fiber p _ _ OnePoint.infty, scaled_fiber_eq_truncated_fiber hy e, normOf_smul]
  rfl
end GridBounded
omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem Q_succ_smul_eq (Λ : FrobeniusData K) (i : ℕ) (x : M.F) : Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • Λ.Q i • x := by
  simp [FrobeniusData.Q, smul_smul, pow_succ, mul_comm]
omit [Algebra (ZMod p) K] in
theorem graded_jet_space_add_level {Λ : FrobeniusData K} (ξ : ProjectiveFiltration Λ M) (f : ℕ) (s : OnePoint K) (c : CellDecomposition M) (i : ℕ) (c' : CellDecomposition M)
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.gradedJetSpace (f + i) s c' = ξ.gradedJetSpace f s c := by
  induction i generalizing c' with
  | zero =>
    exact ξ.gradedJetSpace_translate f s c c' 0 (by simp [hz, FrobeniusData.Q, Filtration2.translate_zero]) (by simp [hz', FrobeniusData.Q, Filtration2.translate_zero])
  | succ i ih =>
    rw [← add_assoc, ξ.gradedJetSpace_translate (f + i + 1) s ((c.smul (Λ.q ^ i)).smul Λ.q) c' 0
      (by rw [hz, Q_succ_smul_eq, Int.cast_zero, Filtration2.translate_zero]; rfl)
      (by rw [hz', Q_succ_smul_eq, Int.cast_zero, neg_zero, Filtration2.translate_zero]; rfl),
      ξ.gradedJetSpace_succ_smul, ih _ rfl rfl]
omit [Infinite K] [Algebra (ZMod p) K] in
private theorem inv_frobenius_scale_add (f i : ℕ) (x : M.F) :
    ((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • x = ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • (FrobeniusData.iterateFrobenius2 K p).Q i • x := by
  have hi : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [smul_smul, frobenius_Q_eq_pow, frobenius_Q_eq_pow, frobenius_Q_eq_pow, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ hi, mul_one]
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem row_data_smul (t : ℝ≥0) (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) :
    parallelLineFamily (t • z₀) (fun j a => t • z j a) j = extendProjectiveFamily p fun u => t • u.elim z₀ (z j) := by
  unfold parallelLineFamily; congr 1 with u; induction u using OnePoint.rec <;> rfl
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem line_data_smul (t : ℝ≥0) (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) :
    incidentLineFamily (fun j a => t • z j a) a b = extendProjectiveFamily p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a + s * b) := by
  unfold incidentLineFamily; congr 1 with u; induction u using OnePoint.rec <;> rfl
omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem row_data_integer_step (P : ProjectivePlaneFiltrationData p M) (j t : OnePoint (ZMod p)) : IsIntegerStep (t.elim P.c.z (P.z j)) P.c.R := by
  cases t using OnePoint.rec <;> first | exact P.c.int | exact P.int j _
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem incidentLine_component_isIntegerStep (P : ProjectivePlaneFiltrationData p M) (a b : ZMod p) (t : OnePoint (ZMod p)) :
    IsIntegerStep (t.elim (P.z OnePoint.infty b) fun s => P.z s (a + s * b)) P.c.R := by
  cases t using OnePoint.rec <;> exact P.int _ _
omit [Infinite K] in
private theorem parallelLine_rescaled_eq_extend {f i : ℕ} {c : CellDecomposition M} {P : ProjectivePlaneFiltrationData p M} (hz : P.c.z = (FrobeniusData.iterateFrobenius2 K p).Q i • c.z) (j) :
    parallelLineFamily (((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z) (fun j a => ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • P.z j a) j =
      extendProjectiveFamily p fun u => ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • u.elim P.c.z (P.z j) := by
  rw [inv_frobenius_scale_add f i c.z, ← hz, row_data_smul]
section ProjectivePlaneFiltrationData
variable {f i : ℕ} {c : CellDecomposition M} {P : ProjectivePlaneFiltrationData p M} (hz : P.c.z = (FrobeniusData.iterateFrobenius2 K p).Q i • c.z)
  (hz' : P.c.z' = (FrobeniusData.iterateFrobenius2 K p).Q i • c.z')
include hz in
theorem lhs_scaled_integer_data : lhs (((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z) (fun j a => ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • P.z j a) =
    (((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, norm2 (P.parallelLineFiber j) ^ 2 + ∑ a, ∑ b, norm2 (P.incidentLineFiber a b) ^ 2 -
      p * (norm2 P.c.z ^ 2 + ∑ j, ∑ a, norm2 (P.z j a) ^ 2)) := by
  have hs (j : OnePoint (ZMod p)) : norm2 (projectiveLimit p (primeFieldProjectivePoints p K) (parallelLineFamily (((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z)
      (fun j a => ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • P.z j a) j)) = ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ * norm2 (P.parallelLineFiber j) := by
    rw [parallelLine_rescaled_eq_extend hz j]; exact norm_scaled_limit_eq_truncated_norm (row_data_integer_step P j) (f + i)
  have ho (a b : ZMod p) : norm2 (projectiveLimit p (primeFieldProjectivePoints p K) (incidentLineFamily (fun j a => ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • P.z j a) a b)) =
      ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ * norm2 (P.incidentLineFiber a b) := by
    rw [line_data_smul]; exact norm_scaled_limit_eq_truncated_norm (incidentLine_component_isIntegerStep P a b) (f + i)
  have h0 : norm2 (((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z) = ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ * norm2 P.c.z := by
    rw [inv_frobenius_scale_add f i c.z, ← hz, normOf_smul]
  unfold lhs
  simp only [hs, ho, h0, normOf_smul, mul_pow, ← Finset.mul_sum]
  push_cast
  ring
include hz hz' in
theorem row_jet_scaled_integer_data (j : OnePoint (ZMod p)) : rowJet f c (fun j a => ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • P.z j a) j =
    ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • P.H j := by
  unfold rowJet; rw [parallelLine_rescaled_eq_extend hz j, scaled_limit_eq_generated_filtration (row_data_integer_step P j) (f + i),
    ← graded_jet_space_add_level _ f OnePoint.infty c i P.c hz hz', ProjectiveFiltration.gradedJetSpace_smul, SaturatedFiltration.gradedJetSpace_generatedFiltration]; rfl
include hz hz' in
theorem rhs_scaled_integer_data_infty (hH : ∀ j, IsIntegerStep (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a => ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * norm2 P.weightedBoxSum ^ 2 := by
  have hc : (p : ℝ≥0) • ((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z' = ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • (p : ℝ≥0) • P.c.z' := by
    rw [inv_frobenius_scale_add f i c.z', ← hz', smul_smul, smul_smul, mul_comm]
  unfold rhs; rw [funext (row_jet_scaled_integer_data (f := f) hz hz'), scaled_fiber_eq_truncated_fiber hH (f + i), hc, ← smul_box, normOf_smul, mul_pow]; rfl
end ProjectivePlaneFiltrationData

omit [Infinite K] [Algebra (ZMod p) K] in
theorem tendsto_rescaled_normalize_trunc (f A : ℕ) (x : M.F) : Tendsto (fun i => ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ •
    normalizeTrunc (p ^ (f + i) * (A + i)) ((FrobeniusData.iterateFrobenius2 K p).Q (f + i) • x)) atTop (𝓝 x) := by
  have hle (i : ℕ) : dist (((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • normalizeTrunc (p ^ (f + i) * (A + i)) ((FrobeniusData.iterateFrobenius2 K p).Q (f + i) • x)) x
      ≤ ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ * √(mass2 (UnitSubobject M)) + dist (x.truncate2 ((A : ℝ≥0) + i)) x := by
    have hQ : (FrobeniusData.iterateFrobenius2 K p).Q (f + i) ≠ 0 := (FrobeniusData.qpow_pos _ _).ne'
    have hR : ((p ^ (f + i) * (A + i) : ℕ) : ℝ≥0) = (FrobeniusData.iterateFrobenius2 K p).Q (f + i) * ((A : ℝ≥0) + i) := by
      rw [frobenius_Q_eq_pow]
      push_cast
      ring
    rw [normalizeTrunc, hR, Filtration2.truncate_smul hQ]
    set q := (FrobeniusData.iterateFrobenius2 K p).Q (f + i)
    set w := x.truncate2 ((A : ℝ≥0) + i)
    have hr : dist (q⁻¹ • (q • w).discretize 1 0 one_pos) w ≤ q⁻¹ * √(mass2 (UnitSubobject M)) := calc
      _ = dist (q⁻¹ • (q • w).discretize 1 0 one_pos) (q⁻¹ • q • w) := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
      _ ≤ _ := by
        rw [MetricCone.dist_smul_smul, dist_comm]
        gcongr
        exact (Filtration2.dist_discretize_le one_pos _).trans (one_mul _).le
    exact (dist_triangle _ w x).trans (by linarith)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hTendstoZero : Tendsto (fun i : ℕ => ((((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simp only [frobenius_Q_eq_pow, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun i => Nat.le_add_left i f) tendsto_id))
  have hc : Tendsto (fun i : ℕ => dist (x.truncate2 ((A : ℝ≥0) + i)) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((Filtration2.tendsto_truncate x).comp
      (tendsto_atTop_mono (fun i => le_add_self) tendsto_natCast_atTop_atTop))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  simpa using (hTendstoZero.mul_const √(mass2 (UnitSubobject M))).add hc
def approx (f : ℕ) (c : CellDecomposition M) (z : OnePoint (ZMod p) → ZMod p → M.F) (i : ℕ) : ProjectivePlaneFiltrationData p M where
  c := ⟨(c.smul (p ^ i)).z, (c.smul (p ^ i)).z', p ^ (f + i) * (c.R + i), (c.smul (p ^ i)).of_equiv2,
    (c.smul (p ^ i)).int.mono (Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left i f))
      (Nat.le_add_right c.R i))⟩
  z j a := normalizeTrunc (p ^ (f + i) * (c.R + i)) ((FrobeniusData.iterateFrobenius2 K p).Q (f + i) • z j a)
  int _ _ := boundedBy_rounded_truncation _ _
theorem lhs_le_rhs_of_integer_bound (count : ∀ P : ProjectivePlaneFiltrationData p M, ∑ j, norm2 (P.parallelLineFiber j) ^ 2 + ∑ a, ∑ b, norm2 (P.incidentLineFiber a b) ^ 2 -
      p * (norm2 P.c.z ^ 2 + ∑ j, ∑ a, norm2 (P.z j a) ^ 2) ≤ norm2 P.weightedBoxSum ^ 2)
    (hH : ∀ (P : ProjectivePlaneFiltrationData p M) j, IsIntegerStep (P.H j) ((p + 1) * P.c.R))
    (f : ℕ) (c : CellDecomposition M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    lhs (((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z) z ≤ rhs f c z s := by
  have hle (i : ℕ) : lhs (((FrobeniusData.iterateFrobenius2 K p).Q f)⁻¹ • c.z) (fun j a => ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • (approx f c z i).z j a)
      ≤ rhs f c (fun j a => ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • (approx f c z i).z j a) OnePoint.infty := by
    rw [lhs_scaled_integer_data (P := approx f c z i) rfl, rhs_scaled_integer_data_infty rfl rfl (hH _)]; exact mul_le_mul_of_nonneg_left (count _) (by positivity)
  have hw : Tendsto (fun i j a => ((FrobeniusData.iterateFrobenius2 K p).Q (f + i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => tendsto_rescaled_normalize_trunc f c.R (z j a)
  rw [rhs_independent_of_point f c z s OnePoint.infty]; exact le_of_tendsto_of_tendsto' (((continuous_lhs _).tendsto z).comp hw)
    (((continuous_rhs f c OnePoint.infty).tendsto z).comp hw) hle
end GradedEstimates2
end AuxiliaryTheory.PrimeCoordinates
