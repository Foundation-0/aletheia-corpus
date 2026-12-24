/- Reading edition
Computes upper and lower block projections of stacked matrices and block decompositions of
quadratic combinations, then transfers transcendence degree bounds from congruence data to
curves in the mixed space.
-/

import P.Shimura.S.SiegelLocalAlgebraicCharts
import P.PureShimura.A.AdjointEigenspacesAndAnalyticCharts

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.G
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura2 PureShimura2.AdjointCharts PureShimura2.negStep MixedShimura3.A MixedDatum
open Siegel2 (CoordinateFamily SymplecticIndex periodGraphInclusion partitionEntropy HasTranscendenceDegreeAtMost)
open Siegel2.AnalyticUniformization (sym)
open HermitianTransfer.AnalyticFrames (EntrywiseAnalyticAt)

theorem exists_polynomial_ratio (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) {D : Datum2} {y : ℂ → Vec2 D.n ℝ} {Q : ℂ → SquareMatrix D.n ℂ} (ar : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ D.X)
    (cl : ∀ t ∈ ball (0 : ℂ) 1, PureShimura2.G.CongruentLevel D (y t) (Q t)) (j) : ∃ p q : MvPolynomial _ ℂ, eval (partitionEntropy Q 0) p ≠ 0 ∧
      ∀ t ∈ ball (0 : ℂ) 1, eval (partitionEntropy Q t) p * D.co D.y₀ (y t) j = eval (partitionEntropy Q t) q := by
  have h0 := basepoint_mem_domain D
  have z0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have k := fun t ht => ((ch D).1 _ h0).2 _ (ar t ht)
  let T : SquareMatrix D.n ℂ → Vec2 D.n ℂ →ₗ[ℂ] SquareMatrix D.n ℂ × Vec2 D.n ℂ := fun A =>
    (LinearMap.mulRight ℂ (D.bracket2 D.y₀ * A) ∘ₗ adLinear D.L ℂ).prod (1 - D.pm D.y₀).mulVecLin
  obtain ⟨S, hS⟩ := (T (Q 0)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ξ h => by
    have a1 : ad D.L ℂ ξ * (D.bracket2 D.y₀ * Q 0) = 0 := congrArg Prod.fst h
    have a2 : (1 - D.pm D.y₀) *ᵥ ξ = 0 := congrArg Prod.snd h
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at a2
    obtain ⟨-, u, hu⟩ := cl 0 z0
    refine inj h0 a2.symm fun v hWitness => ?_
    rw [← (positive_and_zero_proj_exp_ad (eigen_neg_I_of_negative_proj_fixed h0 (k 0 z0).1) hWitness).1, ← positive_proj_eq_self_of_eigen_I ((change_support_weight_bound idealUnit h0 (k 0 z0).1 (k 0 z0).2.1).1 v hWitness), ← hu,
      ← mulVec_mulVec, mulVec_mulVec _ (D.bracket2 D.y₀), mulVec_mulVec _ (ad D.L ℂ ξ), a1, zero_mulVec])
  choose M hM using fun i j => exists_poly_eval_eq_affine_map (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (ad D.L ℂ (Pi.single j 1) * D.bracket2 D.y₀)) (S (0, (1 - D.pm D.y₀) *ᵥ Pi.single j 1) i)
  choose r hr using fun i => exists_poly_eval_eq_affine_map (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (1 - D.bracket2 D.y₀ - D.pm D.y₀)) 0
  have hEvalMapMatrixEq : ∀ t, (eval (partitionEntropy Q t)).mapMatrix (Matrix.of M) = LinearMap.toMatrix' (S ∘ₗ T (Q t)) := fun t => by
    ext i j
    refine (hM i j (Q t)).trans ?_
    change S (_ * Q t, 0) i + _ = _
    rw [← Pi.add_apply (S _), ← map_add, Prod.mk_add_mk, add_zero, zero_add, mul_assoc, LinearMap.toMatrix'_apply]
    rfl
  refine ⟨(Matrix.of M).det, ((Matrix.of M).adjugate *ᵥ r) j, ?_, fun t ht => ?_⟩
  · rw [RingHom.map_det, hEvalMapMatrixEq, hS, LinearMap.toMatrix'_id, det_one]
    exact one_ne_zero
  · have w := eigen_neg_I_of_negative_proj_fixed h0 (k t ht).1
    have e1 : T (Q t) (D.co D.y₀ (y t)) = ((1 - D.bracket2 D.y₀ - D.pm D.y₀) * Q t, 0) := by
      refine Prod.ext (ext_iff_mulVec.2 fun u => ?_) ?_
      · have := positive_and_zero_proj_exp_ad w ((change_support_weight_bound idealUnit h0 (k t ht).1 (k t ht).2.1).2 _ (eigen_I_of_complement_mul_eq_zero (ar t ht) (cl t ht).1 u))
        rw [mulVec_mulVec _ (D.e2 _), (e2_neg_mul_self h0 w).2, one_mulVec] at this
        change (ad D.L ℂ _ * (_ * _)) *ᵥ u = _
        rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this.1, this.2]
      · change (1 - D.pm D.y₀) *ᵥ _ = 0
        rw [sub_mulVec, one_mulVec, (k t ht).1, sub_self]
    have e2 : eval (partitionEntropy Q t) ∘ r = (eval (partitionEntropy Q t)).mapMatrix (Matrix.of M) *ᵥ D.co D.y₀ (y t) := by
      rw [hEvalMapMatrixEq, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, e1]
      exact funext fun i => (hr i (Q t)).trans (add_zero _)
    have e3 := (eval (partitionEntropy Q t)).map_mulVec (Matrix.of M).adjugate r j
    rw [e2, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      ← RingHom.map_det] at e3
    exact e3.symm

def projectionMatrix (G : ℕ) : Matrix (Fin G) (SymplecticIndex G) ℂ := fromCols 1 0
theorem hi_mul_fromRows {G : ℕ} (S T : CoordinateFamily G) : projectionMatrix G * fromRows S T = S := by simp [projectionMatrix, fromCols_mul_fromRows]
theorem lo_mul_fromRows {G : ℕ} (S T : CoordinateFamily G) : lo G * fromRows S T = T := by simp [lo, fromCols_mul_fromRows]
section
variable {N N' : Type} [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
theorem congruentLevel_blocks {p : Matrix N N ℂ} {p' : Matrix N' N' ℂ} {Q} (h : CongruentLevel (fromBlocks p 0 0 p') (fromBlocks 1 0 0 0) Q) :
    ((1 - p) * Q.toBlocks₁₁ = 0 ∧ ∃ u, Q.toBlocks₁₁ * u = p) ∧ (1 - p') * Q.toBlocks₂₂ = 0 ∧ ∃ u, Q.toBlocks₂₂ * u = p' := by
  obtain ⟨⟨h1, u, h2⟩, h3⟩ := h
  rw [← fromBlocks_toBlocks Q] at h1 h2 h3
  rw [← fromBlocks_toBlocks u] at h2
  rw [one_sub_fromBlocks, ← fromBlocks_zero] at h1
  simp only [fromBlocks_multiply, fromBlocks_inj, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero,
    zero_add] at h1 h2 h3
  simp only [h3.2.1, ← h3.2.2.1, Matrix.zero_mul, add_zero, zero_add] at h2
  exact ⟨⟨h1.1, _, h2.1⟩, h1.2.2.2, _, h2.2.2.2⟩
omit [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N'] in
theorem quadratic_fromBlocks {m : ℕ} (q : _ → Matrix N N ℂ) (q' : _ → Matrix N' N' ℂ) (z : Fin m → ℂ) :
    quadraticCombination (fun a => fromBlocks (q a) 0 0 (q' a)) z = fromBlocks (quadraticCombination q z) 0 0 (quadraticCombination q' z) := by
  ext (i | i) (k | k) <;> simp [quadraticCombination, Matrix.sum_apply]
end
variable {g r L M : ℕ} {B : MixedDatum g}
def blockPeriod (x : B.P r) : Matrix (SymplecticIndex (g + r) ⊕ Fin B.D.n) (SymplecticIndex (g + r) ⊕ Fin B.D.n) ℂ := fromBlocks (periodGraphInclusion x.1 * lo (g + r)) 0 0 (B.D.bracket2 x.2)

theorem transcendence_of_congruent_curve (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) {z : ℂ → B.P r} {Q} {n : ℕ} (m : ∀ t ∈ ball (0 : ℂ) 1, (z t).2 ∈ B.D.X) (holomorphic : Siegel2.IsHolomorphicAtIdentity fun t => lexKey (z t))
    (ho : Siegel2.IsHolomorphicAtIdentity (partitionEntropy Q)) (cl : ∀ t ∈ ball (0 : ℂ) 1, CongruentLevel (blockPeriod (z t)) (fromBlocks 1 0 0 0) (Q t)) (rk : HasTranscendenceDegreeAtMost n (partitionEntropy Q)) :
    HasTranscendenceDegreeAtMost n fun t => lexKey (z t) := by
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  suffices ∀ j, ∃ p q : MvPolynomial _ ℂ, eval (partitionEntropy Q 0) p ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) 1, eval (partitionEntropy Q t) p * lexKey (z t) j = eval (partitionEntropy Q t) q from
    (a.G.f.hScaleSum _ _ n _ _ ho holomorphic rk).2 fun j => (this j).elim fun p ⟨q, h1, h2⟩ => ⟨.C p * .X - .C q, ⟨0, z0, fun e => h1 (by
      simpa [Polynomial.coeff_C] using congrArg (·.coeff 1) e)⟩, fun t u => by simp [h2 t u]⟩
  rintro (j | j)
  · obtain ⟨u, hu⟩ := (congruentLevel_blocks (cl 0 z0)).1.2
    let K := MvPolynomial ((SymplecticIndex (g + r) ⊕ Fin B.D.n) × (SymplecticIndex (g + r) ⊕ Fin B.D.n)) ℂ
    let P := fun A : Matrix (Fin (g + r)) (SymplecticIndex (g + r)) ℂ => A.map (C : ℂ → K) *
      (of fun i k => MvPolynomial.X (.inl i, .inl k) : Siegel2.MatrixFamily (g + r) K) * (u * periodGraphInclusion (0 : CoordinateFamily (g + r))).map (C : ℂ → K)
    have e : ∀ t A, (eval (partitionEntropy Q t)).mapMatrix (P A) = A * (Q t).toBlocks₁₁ * (u * periodGraphInclusion (0 : CoordinateFamily (g + r))) := fun t A => by
      rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
      congr 1
      exacts [congrArg₂ _ (Matrix.ext fun _ _ => eval_C _) (Matrix.ext fun _ _ => eval_X _), Matrix.ext fun _ _ => eval_C _]
    refine ⟨(P (lo (g + r))).det, (P (projectionMatrix (g + r)) * (P (lo (g + r))).adjugate) j.1 j.2, ?_, fun t ht => ?_⟩
    · rw [RingHom.map_det, e, Matrix.mul_assoc, ← Matrix.mul_assoc _ u, hu, Matrix.mul_assoc, lo_mul_periodGraph, lo_mul_periodGraph_mul, det_one]
      exact one_ne_zero
    · have c := (congruentLevel_blocks (cl t ht)).1.1
      rw [sub_mul, one_mul, sub_eq_zero] at c
      have c' : (eval (partitionEntropy Q t)).mapMatrix (P (projectionMatrix (g + r))) = (z t).1 * (eval (partitionEntropy Q t)).mapMatrix (P (lo (g + r))) := by
        rw [e, e, ← Matrix.mul_assoc (z t).1, ← Matrix.mul_assoc (z t).1]
        conv_lhs => rw [c, ← Matrix.mul_assoc, ← Matrix.mul_assoc (projectionMatrix (g + r)), ← Matrix.mul_assoc (projectionMatrix (g + r)), periodGraphInclusion, hi_mul_fromRows, Matrix.mul_assoc]
      refine Eq.symm (congrFun (congrFun (show (eval (partitionEntropy Q t)).mapMatrix _ = eval (partitionEntropy Q t) (P (lo (g + r))).det • (z t).1 from ?_) j.1) j.2)
      rw [map_mul, c', RingHom.map_adjugate, mul_assoc, mul_adjugate, RingHom.map_det, mul_smul_comm, mul_one]
  · obtain ⟨p, q, h⟩ := exists_polynomial_ratio x.ch x.aut (Q := fun t => (Q t).toBlocks₂₂) m (fun t u => (congruentLevel_blocks (cl t u)).2) j
    exact ⟨rename (Prod.map .inr .inr) p, rename (Prod.map .inr .inr) q, by simp only [eval_rename]; exact h⟩

theorem analytic_charts_of_domain_properties (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (routing_lower_bound : SpecialLocalParametrization) (G : UniformizingFamily B r L M) {l : B.L r} {y} (left_combined_of_linear_input : TorsionMatrixCompatibility l y) :
    ∃ (q : _ → FunctionalTranscendence.MatrixFamily G.interp ℂ) (η : FunctionalTranscendence.Point3 G.interp → Fin (hFinMod l y) → ℂ) (R : FunctionalTranscendence.Point3 G.interp → FunctionalTranscendence.MatrixFamily G.interp ℂ),
      (∀ w, fromBlocks 1 0 0 0 * quadraticCombination q w = quadraticCombination q w * fromBlocks 1 0 0 0) ∧ (∀ z ∈ B.X r, ∀ w, (1 - blockPeriod z) * quadraticCombination q w = 0 → z ∈ pairedLocus l y) ∧
      ∀ v ∈ G.interp.X, G.point2 v ∈ pairedLocus l y → (AnalyticAt ℂ η v ∧ EntrywiseAnalyticAt R v) ∧ (1 - blockPeriod (G.point2 v)) * quadraticCombination q (η v) = 0 ∧
        quadraticCombination q (η v) * R v * blockPeriod (G.point2 v) = blockPeriod (G.point2 v) := by
  obtain ⟨⟨Ω, Φ, op, -, m0, e0, im, hAnalytic3, hAux, Ξ, b, h⟩, -⟩ := routing_lower_bound g r B l y left_combined_of_linear_input
  generalize hFinMod l y = m at *
  have hSubset : pairedLocus l y ⊆ B.X r := fun z u => ⟨u.1.1, ((B.levelPowerOperator_prod.2.1 _ _).1 u.2.1).2⟩
  have hImLe := hSubset (im.le ⟨0, m0, e0⟩)
  have o := hImLe.2
  have hUnit := (a.l.hMFourth g r _ hImLe.1).1.isUnit
  generalize MixedShimura2.periodBasisMatrix y.1 = F at h hUnit
  let Λ₀ := (Fintype.linearCombination ℂ (M := Fin (g + r) → Fin (g + r) → ℂ) Ξ).prod (Fintype.linearCombination ℂ b)
  replace h : ∀ w, ∀ z ∈ B.X r, (w ∈ Ω ∧ Φ w = z) ↔ (∃ k : CoordinateFamily (g + r), k.det ≠ 0 ∧ periodGraphInclusion z.1 * k = F * fromRows (1 : CoordinateFamily (g + r)) (of (Λ₀ w).1)) ∧
    B.D.co y.2 z.2 = (Λ₀ w).2 := h
  obtain ⟨Λ, hΛ⟩ := Λ₀.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun w e => hAux 0 m0
    ((HasDerivAt.unique ((hAnalytic3 0 m0).differentiableAt.hasFDerivAt.hasLineDerivAt w) ((hasDerivAt_const _ (lexKey y)).congr_of_eventuallyEq
      (.of_forall fun t => congrArg lexKey ((h _ y hImLe).2 (by
        simpa only [map_add, map_smul, e, smul_zero, add_zero] using (h 0 y hImLe).1 ⟨m0, e0⟩)).2))).trans (map_zero _).symm))
  have pm : ∀ w, B.D.pm y.2 *ᵥ (Λ₀ w).2 = (Λ₀ w).2 := fun w => by
    obtain ⟨t, t1, t0⟩ := (((((continuous_id.smul continuous_const).tendsto' (0 : ℂ) _ (zero_smul _ w)).eventually (op.mem_nhds m0)).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    replace t1 : t • w ∈ Ω := t1
    have u := hSubset (im.le ⟨_, t1, rfl⟩)
    have := (((x.ch B.D).1 _ o).2 _ u.2).1
    rw [((h _ _ u).1 ⟨t1, rfl⟩).2, map_smul, Prod.smul_snd, mulVec_smul] at this
    exact smul_right_injective _ t0 this
  obtain ⟨q, eq⟩ : ∃ q, ∀ w, quadraticCombination q w = fromBlocks (F * fromRows (1 : CoordinateFamily (g + r)) (of (Λ₀ w).1) * lo (g + r)) 0 0 (B.D.e2 (Λ₀ w).2 * B.D.bracket2 y.2) :=
    ⟨_, fun w => (quadratic_fromBlocks (fun a => a.2.elim (a.1.elim (F * fromRows (1 : CoordinateFamily (g + r)) (0 : CoordinateFamily (g + r)) * lo (g + r)) fun i => F * fromRows (0 : CoordinateFamily (g + r)) (Ξ i) * lo (g + r)) fun _ => 0)
      (fun a => a.1.elim (a.2.elim (B.D.bracket2 y.2) fun _ => 0) fun i => a.2.elim (ad B.D.L ℂ (b i) * B.D.bracket2 y.2) fun j =>
        (2 : ℂ)⁻¹ • (ad B.D.L ℂ (b i) * ad B.D.L ℂ (b j) * B.D.bracket2 y.2)) w).trans (by
      rw [show of (Λ₀ w).1 = ∑ i, w i • Ξ i from rfl, show fromRows (1 : CoordinateFamily (g + r)) (∑ i, w i • Ξ i) =
        fromRows 1 0 + ∑ i, w i • fromRows 0 (Ξ i) by ext (i | i) k <;> simp [Matrix.sum_apply],
        show (Λ₀ w).2 = ∑ i, w i • b i from rfl, Datum2.e2, PureShimura2.L.ad_sum, sq, Finset.sum_mul_sum]
      simp only [quadraticCombination, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, one_mul, mul_one, one_smul, smul_zero,
        Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, ad_smul, smul_mul_smul_comm, add_mul, Finset.sum_mul, Finset.smul_sum,
        add_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [smul_mul_assoc, smul_smul, mul_comm (2 : ℂ)⁻¹, zero_add, mul_comm (w _) (w _)])⟩
  let A := fun v : FunctionalTranscendence.Point3 G.interp => F⁻¹ * periodGraphInclusion (G.point2 v).1
  refine ⟨q, fun v => Λ (of.symm (lo (g + r) * A v * (projectionMatrix (g + r) * A v)⁻¹), B.D.co y.2 (G.point2 v).2), fun v => fromBlocks (periodGraphInclusion (0 : CoordinateFamily (g + r)) * (projectionMatrix (g + r) * A v) * lo (g + r)) 0 0
    (B.D.e2 (-B.D.co y.2 (G.point2 v).2)), fun w => by rw [eq, fromBlocks_diag_mul, fromBlocks_diag_mul, one_mul, mul_one, zero_mul, mul_zero],
    fun z hz w e => im.le ⟨w, (h w z hz).2 ?_⟩, fun v hWitness u => ?_⟩
  · rw [eq, blockPeriod, one_sub_fromBlocks, fromBlocks_diag_mul, ← fromBlocks_zero, fromBlocks_inj, sub_mul, one_mul, sub_eq_zero] at e
    obtain ⟨p, t, -⟩ := ((x.ch B.D).1 _ o).2 _ hz.2
    have e1 := congrArg (· * periodGraphInclusion (0 : CoordinateFamily (g + r))) e.1.symm
    simp only [Matrix.mul_assoc, lo_mul_periodGraph, Matrix.mul_one] at e1
    refine ⟨⟨_, (isUnit_det_of_left_inverse (B := projectionMatrix (g + r) * (F⁻¹ * periodGraphInclusion z.1)) ?_).ne_zero, e1⟩, neg_add_eq_zero.1 ?_⟩
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, e1, nonsing_inv_mul_cancel_left _ _ hUnit, hi_mul_fromRows]
    have p2 : B.D.pm y.2 *ᵥ (-B.D.co y.2 z.2 + (Λ₀ w).2) = -B.D.co y.2 z.2 + (Λ₀ w).2 := by rw [mulVec_add, mulVec_neg, p, pm]
    refine inj o p2 fun v hWitness => ?_
    have k := (change_support_weight_bound x.aut o p t).2 _ (eigen_I_of_complement_mul_eq_zero hz.2 e.2.2.2 v)
    rw [← mulVec_mulVec, positive_proj_eq_self_of_eigen_I hWitness, mulVec_mulVec, ← exp_add_of_eigen o (eigen_neg_I_of_negative_proj_fixed o p).neg2 (eigen_neg_I_of_negative_proj_fixed o (pm w))] at k
    rw [← (positive_and_zero_proj_exp_ad (eigen_neg_I_of_negative_proj_fixed o p2) hWitness).2, sub_mulVec, sub_mulVec, one_mulVec, positive_proj_eq_self_of_eigen_I k, k.pm rfl, sub_self, sub_zero]
  obtain ⟨w, hw⟩ := im.ge u
  obtain ⟨⟨k, -, e1⟩, e2⟩ := (h w _ (hSubset u)).1 hw
  have e3 : A v * k = fromRows (1 : CoordinateFamily (g + r)) (of (Λ₀ w).1) := by rw [Matrix.mul_assoc, e1, nonsing_inv_mul_cancel_left _ _ hUnit]
  have hInvMul : projectionMatrix (g + r) * A v * k = 1 := by rw [Matrix.mul_assoc, e3, hi_mul_fromRows]
  have hAnalytic : EntrywiseAnalyticAt A v := (EntrywiseAnalyticAt.const _).mul fun i k => i.rec (fun i => Siegel2.AnalyticUniformization.analyticAt_sym_apply (analyticAt_comp_right _ v) i k) fun _ => analyticAt_const
  have ac : AnalyticAt ℂ (fun v => B.D.co y.2 (G.point2 v).2) v := analyticAt_comp_precomp _ (analyticAt_coord_comp_chart x.ch x.aut x.relfinrank_bounds_of_orbit_card G.c o hWitness.2)
  have hy := (hSubset u).2
  obtain ⟨p, t, -⟩ := ((x.ch B.D).1 _ o).2 _ hy
  refine ⟨⟨((LinearMap.toContinuousLinearMap Λ).analyticAt _).comp ((((EntrywiseAnalyticAt.const (lo (g + r))).mul hAnalytic).mul (((EntrywiseAnalyticAt.const _).mul hAnalytic).inv2
    (isUnit_det_of_right_inverse hInvMul).ne_zero)).stack.prod ac), ?_⟩, ?_⟩
  · rintro (i | i) (k | k)
    exacts [((EntrywiseAnalyticAt.const _).mul ((EntrywiseAnalyticAt.const _).mul hAnalytic)).mul (EntrywiseAnalyticAt.const _) i k, analyticAt_const, analyticAt_const, analyticAt_exp_ad_entry ac.neg i k]
  beta_reduce
  rw [inv_eq_right_inv hInvMul, Matrix.mul_assoc (lo (g + r)), e3, lo_mul_fromRows, show Λ (of.symm (of (Λ₀ w).1), _) = w from (congrArg (fun s => Λ (_, s)) e2).trans
    (LinearMap.congr_fun hΛ w), eq, ← e1, ← e2, blockPeriod, one_sub_fromBlocks, fromBlocks_diag_mul, fromBlocks_diag_mul, fromBlocks_diag_mul, ← fromBlocks_zero, fromBlocks_inj, fromBlocks_inj]
  refine ⟨⟨by simp only [sub_mul, one_mul, Matrix.mul_assoc, lo_mul_periodGraph_mul, sub_self], rfl, rfl, ext_iff_mulVec.2 fun u => ?_⟩, ?_, rfl, rfl,
    ext_iff_mulVec.2 fun u => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, positive_proj_eq_self_of_eigen_I ((change_support_weight_bound x.aut o p t).1 _ (proj_mulVec_eigen_I o u)), sub_self, zero_mulVec]
  · generalize projectionMatrix (g + r) * A v = k' at hInvMul
    simp only [Matrix.mul_assoc, lo_mul_periodGraph_mul]
    rw [← Matrix.mul_assoc k, mul_eq_one_comm.1 hInvMul, Matrix.one_mul]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, positive_proj_eq_self_of_eigen_I ((change_support_weight_bound x.aut o p t).2 _ (proj_mulVec_eigen_I hy u)), mulVec_mulVec,
      (e2_neg_mul_self o (eigen_neg_I_of_negative_proj_fixed o p)).2, one_mulVec]
end MixedShimura3.G
