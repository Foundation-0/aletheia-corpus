/- Reading edition
Builds a bounded analytic structure on chart coordinates from theta-function quotients,
giving size bounds on coordinates, the quotient functions and the inverse Wronskian-type
determinant under growth hypotheses.
-/

import P.SpecialPoints.C.ChartMatrixSizeBounds
import P.SpecialPoints.P.PeriodDomainHeightComparisonStatements
import P.PureShimura.W.WronskianJacobianDeterminants

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.AnalyticChartBounds
open PureShimura2 PureShimura2.L Matrix Complex Filter Topology Metric
open PureShimura2.FunctionalTranscendence (base_scale_input)
open PureShimura2.FunctionalTranscendence.WronskianJacobian (mem_polynomialGrowth_of_eqOn)
variable {D : Datum2} (K : scaleFactor5.LocalAlgebraicChart D) {M b r : ℕ} (k : ℕ) (θ : Vec2 D.n ℝ → V r) (J : Fin (K.N + 1) → Fin r)

def LocalCompatibility2 : Vec2 D.n ℝ → ℂ := LinearGroup.chartJetDet K.toThetaCoordinateChange fun i x => θ x (J i)
def hOrderAux (y : Vec2 D.n ℝ) : V (r + 1) := Fin.cons (θ y (J 0) ^ (k * (K.N + 1) + 1) / LocalCompatibility2 K θ J y ^ k) fun i => θ y i / θ y (J 0)
def basisThreePointLimit (y : Vec2 D.n ℝ) : ℂ := θ y (J 0) * LocalCompatibility2 K θ J y ^ k
def chartComponentQuotient (i : Fin K.N) (v : Fin K.N → ℂ) : ℂ := θ (K.pt v) (J i.succ) / θ (K.pt v) (J 0)
def scaledCoordinateNormBound (b : ℕ) (y : Vec2 D.n ℝ) : ℝ := b * (1 + (‖y‖ + ‖hOrderAux K k θ J y‖))
theorem approxClosure.pow {N m e : ℕ} {s : HasLocalProductExpansion N} {F : (Fin N → ℂ) → ℂ} (a : approxClosure s m e F) (j : ℕ) : approxClosure s m (e + j) fun v => F v ^ j := by
  simpa using approxClosure.abelianProd (Finset.range j) a.1 fun _ => a
theorem quadratic_bounds_le_two_pow_triple {k N b : ℕ} (h : 1 ≤ b) (hFirstCoord2 : k ≤ b) (n : N ≤ b) : k * (N + 1) + 3 ≤ 2 ^ (3 * b) ∧ N + N + N * N + b ≤ 2 ^ (3 * b) ∧
    (b + 2) * b ≤ 2 ^ (3 * b) := by
  have a : (b + 1) ^ 3 ≤ 2 ^ (3 * b) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self 3
  have c := Nat.mul_le_mul hFirstCoord2 (Nat.add_le_add_right n 1)
  have d := Nat.mul_le_mul n n
  have e : (b + 1) ^ 3 = b * b * b + 3 * (b * b) + 3 * b + 1 := by ring
  rw [mul_add b] at c
  rw [add_mul]
  omega
theorem hNLe7 : K.N ≤ D.n := by
  have := rank_mul_le_left K.A K.B
  rw [K.exists_fourth_roots.1, rank_one, Fintype.card_fin] at this
  exact this.trans (rank_le_width _)
variable {k θ}
theorem isDedekindDomain_integralClosure (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (hb : 16 ≤ b) (n : D.n ≤ b) (hBasis14 : hgLe2 D K b) (hFirstCoord2 : k + 1 ≤ b) (coordForm : ∀ i, (θ · i) ∈ D.polynomialGrowthFunctions)
    (hMemField2 : LocalCompatibility2 K θ J ∈ D.polynomialGrowthFunctions) (nu : ∀ y ∈ D.X, ‖θ y‖ ≤ scale2 b ‖y‖ ∧ 1 ≤ scale2 b ‖y‖ * ‖θ y‖) : ∃ s : HasLocalProductExpansion K.N, s.b = b + 1 ∧
      (∀ F, F ∈ s.𝓗 ↔ (fun y => F (K.cd y)) ∈ D.polynomialGrowthFunctions) ∧ s.U = {v ∈ K.Ω | basisThreePointLimit K (k + 1) θ J (K.pt v) ≠ 0} ∧ s.Z = s.U ∧
      (∀ v, s.h v = basisThreePointLimit K (k + 1) θ J (K.pt v) ∧ s.X v = (scaledCoordinateNormBound K (k + 1) θ J b (K.pt v) ^ (b + 1)) ^ 2 ^ (3 * b + 3)) ∧
      (∀ p, approxClosure s 3 0 (· p)) ∧ (∀ i, approxClosure s 3 2 (chartComponentQuotient K θ J i)) ∧ (∀ v ∈ s.U, (base_scale_input (chartComponentQuotient K θ J) v).det ≠ 0) ∧
        approxClosure s 3 (4 * s.b) fun v => (base_scale_input (chartComponentQuotient K θ J) v).det⁻¹ := by
  obtain ⟨𝓗, h1, h2, h3, h4⟩ := hFinMod D K.toThetaCoordinateChange
  have N := (hNLe7 K).trans n
  have mem : ∀ f ∈ D.polynomialGrowthFunctions, (fun v => f (K.pt v)) ∈ 𝓗 := fun f m => (h1 _).2 (mem_polynomialGrowth_of_eqOn m fun y hy => by rw [(K.bij.2 y hy).2.1])
  have hAnalyticOnOmega : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F K.Ω := fun F m => ((h4 _).1 ((h1 F).1 m).1).congr K.op.1 fun v hWitness => by
    show F _ = F _; rw [(K.bij.1 v hWitness).2]
  have hSixteenLeB : (16 : ℝ) ≤ b := by exact_mod_cast hb
  have x1 : ∀ y, (b : ℝ) ≤ scaledCoordinateNormBound K (k + 1) θ J b y ∧ b * (1 + ‖y‖) ≤ scaledCoordinateNormBound K (k + 1) θ J b y ∧ ‖hOrderAux K (k + 1) θ J y‖ ≤ scaledCoordinateNormBound K (k + 1) θ J b y :=
    fun y => by
      have := norm_nonneg y; have := norm_nonneg (hOrderAux K (k + 1) θ J y)
      exact ⟨by rw [scaledCoordinateNormBound]; nlinarith, by rw [scaledCoordinateNormBound]; nlinarith, by rw [scaledCoordinateNormBound]; nlinarith⟩
  have hTensorPowBounds : ∀ y, scale2 b ‖y‖ * scaledCoordinateNormBound K (k + 1) θ J b y ≤ scaledCoordinateNormBound K (k + 1) θ J b y ^ (b + 1) ∧ (b : ℝ) ≤ scale2 b ‖y‖ := fun y => by
    have := norm_nonneg y
    exact ⟨by rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (x1 y).2.1 _) (by linarith [(x1 y).1]),
      le_trans (by nlinarith) (le_self_pow₀ (by nlinarith) (by omega))⟩
  have hTripleTensorPowLe : ∀ y, 3 * scale2 b ‖y‖ ≤ scaledCoordinateNormBound K (k + 1) θ J b y ^ (b + 1) := fun y => by nlinarith [(x1 y).1, (hTensorPowBounds y).1, (hTensorPowBounds y).2]
  have shiftedVertexProduct : ∀ p ∈ K.Ω, ∀ v ∈ closedBall p (3 / scaledCoordinateNormBound K (k + 1) θ J b (K.pt p) ^ (b + 1)),
      v ∈ K.Ω ∧ ‖K.pt v - K.pt p‖ ≤ 1 ∧ ‖v‖ ≤ b + 1 := fun p z v hWitness => by
    obtain ⟨g1, g2⟩ := hBasis14.shiftedVertexProduct _ (K.bij.1 p z).1
    rw [(K.bij.1 p z).2] at g1 g2
    have := (hTensorPowBounds (K.pt p)).2
    have d : dist v p ≤ (scale2 b ‖K.pt p‖)⁻¹ := le_trans hWitness (by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith [hTripleTensorPowLe (K.pt p)]) (by linarith), one_mul]; exact hTripleTensorPowLe _)
    exact ⟨(g2 v d).1, (g2 v d).2, norm_le_of_mem_closedBall (d.trans (inv_le_one_of_one_le₀ (by linarith))) |>.trans (by linarith)⟩
  let s : HasLocalProductExpansion K.N := ⟨𝓗, K.Ω, {v ∈ K.Ω | basisThreePointLimit K (k + 1) θ J (K.pt v) ≠ 0}, 1, fun v => scaledCoordinateNormBound K (k + 1) θ J b (K.pt v) ^ (b + 1), b + 1,
    K.op.1, hAnalyticOnOmega, h2, ⟨one_mem _, fun _ _ => one_ne_zero⟩, by omega, fun p z => ⟨by
      push_cast; linarith [hTripleTensorPowLe (K.pt p), (hTensorPowBounds (K.pt p)).2], fun v hWitness => (shiftedVertexProduct p z.1 v hWitness).1⟩⟩
  have T : ∀ i, approxClosure s 3 1 fun v => θ (K.pt v) i := fun i => .of_mem_and_local_norm_bound (mem _ (coordForm i)) fun p z v hWitness => by
    obtain ⟨a1, a2, -⟩ := shiftedVertexProduct p z.1 v hWitness
    obtain ⟨c1, c2, -⟩ := x1 (K.pt p)
    have := norm_le_insert' (K.pt v) (K.pt p)
    refine (norm_le_pi_norm _ i).trans ((nu _ (K.bij.1 v a1).1).1.trans ((pow_le_pow_left₀ (by positivity)
      (show _ ≤ scaledCoordinateNormBound K (k + 1) θ J b (K.pt p) ^ 2 by nlinarith) b).trans ?_))
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul _ (b + 1) 2)
  have co : ∀ q, approxClosure s 3 0 (· q) := fun q => .of_mem_and_local_norm_bound (h3 q) fun p z v hWitness => by
    rw [pow_zero, pow_one]
    exact (norm_le_pi_norm _ q).trans ((shiftedVertexProduct p z.1 v hWitness).2.2.trans (by exact_mod_cast (s.shiftedVertexProduct p z).1))
  have hMatrixFormula : ∀ v ∈ K.Ω, LocalCompatibility2 K θ J (K.pt v) = (of fun i => Fin.cons (θ (K.pt v) (J i)) fun p =>
      fderiv ℂ (fun w => θ (K.pt w) (J i)) v (Pi.single p 1) : Matrix (Fin (K.N + 1)) (Fin (K.N + 1)) ℂ).det := fun v hWitness => by
    rw [LocalCompatibility2, LinearGroup.chartJetDet, (K.bij.1 v hWitness).2]
  have W : approxClosure s 1 (b + 5) fun v => LocalCompatibility2 K θ J (K.pt v) := ((IsSpecialPoint.det (m := 2) (e := 2) (fun i => Fin.cases ((T (J i)).mono (by omega)
    one_le_two) fun p => (T (J i)).shiftDerivation p) (by omega) ((Fintype.card_fin _).trans_le (Nat.succ_le_succ N))).congr hMatrixFormula).mono one_le_two
      (by show 2 + (b + 1) + 2 ≤ _; omega)
  have T1 := fun i => (T i).mono (m' := 1) (e' := 3 * b) (by omega) (by omega)
  have a : approxClosure s 1 (3 * b) fun v => basisThreePointLimit K (k + 1) θ J (K.pt v) :=
    (((T (J 0)).mono (by omega) le_rfl).mul (W.pow (k + 1))).mono le_rfl (by omega)
  have hF : (fun v => basisThreePointLimit K (k + 1) θ J (K.pt v)) ∈ 𝓗 := mul_mem (mem _ (coordForm (J 0))) (pow_mem (mem _ hMemField2) (k + 1))
  have lo : ∀ p ∈ s.Z, 1 ≤ s.X p ^ 2 ^ (3 * b) * ‖basisThreePointLimit K (k + 1) θ J (K.pt p)‖ := fun p z => by
    have X := hTwoLeX2 z
    have n0 := left_ne_zero_of_mul z.2
    have n1 := right_ne_zero_of_mul z.2
    obtain ⟨c1, -, hNormBound⟩ := x1 (K.pt p)
    obtain ⟨d1, d2⟩ := hTensorPowBounds (K.pt p)
    have t : ‖θ (K.pt p)‖ ≤ scaledCoordinateNormBound K (k + 1) θ J b (K.pt p) * ‖θ (K.pt p) (J 0)‖ := (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith)
      (norm_nonneg _))).2 fun i => by
        rw [← div_le_iff₀ (norm_pos_iff.2 n0), ← norm_div]; exact (norm_le_pi_norm (hOrderAux K (k + 1) θ J (K.pt p)) i.succ).trans hNormBound
    have t1 : 1 ≤ s.X p * ‖θ (K.pt p) (J 0)‖ := (nu _ (K.bij.1 p z.1).1).2.trans ((mul_le_mul_of_nonneg_left t (by linarith)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right d1 (norm_nonneg _))))
    have w : ‖hOrderAux K (k + 1) θ J (K.pt p) 0‖ ≤ s.X p := (norm_le_pi_norm _ 0).trans (hNormBound.trans (le_trans (by nlinarith) d1))
    have e : θ (K.pt p) (J 0) ^ ((k + 1) * (K.N + 1) + 1 + 1) = hOrderAux K (k + 1) θ J (K.pt p) 0 * basisThreePointLimit K (k + 1) θ J (K.pt p) := by
      rw [hOrderAux, Fin.cons_zero, basisThreePointLimit, mul_left_comm, div_mul_cancel₀ _ n1, pow_succ']
    have u := one_le_pow₀ (n := (k + 1) * (K.N + 1) + 1 + 1) t1
    rw [mul_pow, ← norm_pow, e, norm_mul, ← mul_assoc] at u
    refine u.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left w (by positivity)).trans ?_) (norm_nonneg _))
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith) (quadratic_bounds_le_two_pow_triple (by omega) hFirstCoord2 N).1
  have hIndexedEstimate := fun i => closure_step hF a lo (mem _ (coordForm i)) (T1 i)
  have hBaseEstimate := closure_step hF a lo (mem _ hMemField2) (W.mono le_rfl (by omega))
  have hPowerEstimate := closure_step hF a lo (pow_mem (mem _ hMemField2) (k + 1)) ((W.pow (k + 1)).mono le_rfl (by omega))
  have hi := exists_local_analytic_inverse hF a lo
  have hDetFormula : ∀ v ∈ (restrictNonzero hF a lo).U, LocalCompatibility2 K θ J (K.pt v) = θ (K.pt v) (J 0) ^ (K.N + 1) * (base_scale_input (chartComponentQuotient K θ J) v).det := fun v hWitness =>
    (hMatrixFormula v hWitness.1).trans (FunctionalTranscendence.det_jacobian_eq_pow_mul (hAnalyticOnOmega _ (mem _ (coordForm (J 0))) v hWitness.1) (fun i => hAnalyticOnOmega _ (mem _ (coordForm (J i.succ))) v hWitness.1)
      (left_ne_zero_of_mul hWitness.2) rfl fun _ => rfl)
  have nz : ∀ v ∈ (restrictNonzero hF a lo).U, θ (K.pt v) (J 0) ≠ 0 ∧ LocalCompatibility2 K θ J (K.pt v) ≠ 0 := fun v hWitness =>
    ⟨left_ne_zero_of_mul hWitness.2, ne_zero_pow k.succ_ne_zero (right_ne_zero_of_mul hWitness.2)⟩
  refine ⟨restrictNonzero hF a lo, rfl, h1, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun q => closure_step hF a lo (h3 q) ((co q).mono (by omega) (by omega)),
    fun i => (((hIndexedEstimate (J i.succ)).mul hPowerEstimate).mul hi).congr fun v hWitness => ?_, fun v hWitness => right_ne_zero_of_mul (hDetFormula v hWitness ▸ (nz v hWitness).2),
    (((((hIndexedEstimate (J 0)).pow (K.N + 2)).mul (hBaseEstimate.pow k)).mul hi).mono le_rfl (by show _ ≤ 4 * (b + 1); omega)).congr fun v hWitness => ?_⟩
  · obtain ⟨n0, n1⟩ := nz v hWitness
    simp only [chartComponentQuotient, basisThreePointLimit, Pi.pow_apply]; field_simp
  · obtain ⟨n0, n1⟩ := nz v hWitness
    have := hDetFormula v hWitness
    refine inv_eq_of_mul_eq_one_right ?_
    simp only [basisThreePointLimit]; field_simp
    rw [pow_succ (LocalCompatibility2 K θ J _), this]; ring

end PureShimuraBounds2.HeightSizeComparisons.AnalyticChartBounds
