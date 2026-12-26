/- Reading edition
Defines analytic parametrisations of coordinate values near rational points with bounded
derivatives, and derives them from integral spanning vectors and nondegenerate local
coordinate charts.
-/

import P.PureShimura.R.RationalSpecializationMatrices
import P.PureShimura.I.InverseDerivativeNormBounds
import P.PureShimura.A.AutomorphismsAndHolomorphicCharts
import P.PureShimura.K.KillingProjectionsAndAnalyticLines

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix Complex Metric PureShimura2.L PureShimura2.Z.Lattice5
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.SubdataAndModularForms (hMem8)
open Siegel2.F (embed2)
variable {D : Datum2}

def bigN {κ : Type} (θ : Vec2 D.n ℝ → κ → ℂ) (V : RationalSubspace D.n) (y : Vec2 D.n ℝ) (e : ℕ) (W : ℝ) (Y : ℕ) : Prop :=
  ∃ (m : ℕ) (I : Fin (e + 1) → κ) (Ψ : (Fin m → ℂ) → Fin e → ℂ), m ≤ D.n ∧ DifferentiableOn ℂ Ψ (ball 0 W⁻¹) ∧
    (∀ z ∈ ball (0 : Fin m → ℂ) W⁻¹, ‖Ψ z‖ ≤ 3) ∧ (∀ τ, ∃ c, fderiv ℂ Ψ 0 c = τ ∧ ‖c‖ ≤ W * ‖τ‖) ∧
    ∀ (ν : Fin m → ℕ) (Q : ℕ), 0 < Q → (fun l => (ν l : ℂ) / Q) ∈ ball (0 : Fin m → ℂ) W⁻¹ → ∃ (α : SquareMatrix D.n ℚ) (N : ℕ),
      (N : ℝ) ≤ ((Q ^ Y * W) ^ 2) ^ D.n ∧ IsIntegralHom2 D N α ∧ realMatrix α *ᵥ y - y ∈ project2 V ∧
        Siegel2.NonzeroScalarProportional (θ (realMatrix α *ᵥ y) ∘ I) (Fin.cons 1 (Ψ fun l => (ν l : ℂ) / Q))

theorem IsIntegralHom2.hZero5 {N : ℕ} {α : SquareMatrix D.n ℚ} (h : IsIntegralHom2 D N α) : hasFamilySizeWithAdvice D (realMatrix α) := by
  have := h.det.isUnit.map (Rat.castHom ℝ)
  rw [RingHom.map_det] at this
  exact ⟨⟨this, realMatrix_mul_ad_eq_ad_mul h.hom⟩, h.hom.2⟩
theorem exists_coordinates_bound {n m : ℕ} {V : RationalSubspace n} {a : Fin m → Vec2 n ℤ} {E : ℝ} (hKPow : 1 ≤ E) (minorDet3 : m ≤ n) (b : ∀ l i, |(a l i : ℝ)| ≤ E)
    (li : LinearIndependent ℚ fun l => matrixCentralizer (a l)) (sp : V ≤ Submodule.span ℚ (Set.range fun l => matrixCentralizer (a l))) {μ : Fin m → ℕ}
    (hMuPos2 : ∀ l, 0 < μ l) {ξ : Vec2 n ℂ} (h : ξ ∈ degreeBlock V) : ∃ w : Fin m → ℂ, (∑ l, (w l * μ l) • fun i => (a l i : ℂ)) = ξ ∧
      ‖w‖ ≤ n * (n.factorial * E ^ n) * ‖ξ‖ := by
  have le : degreeBlock V ≤ Submodule.span ℂ (Set.range fun l i => (a l i : ℂ)) := Submodule.span_le.2 (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (sp hx)
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => r l, funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer, Finset.sum_apply]⟩)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (le h)
  refine ⟨fun l => c l / μ l, Finset.sum_congr rfl fun l _ => by rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (hMuPos2 l).ne')],
    le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).2 fun l => ?_) ((norm_coeffs_le_of_linear_independent a hKPow b li c).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.2 minorDet3) (mul_le_mul (Nat.cast_le.2 (Nat.factorial_le minorDet3)) (pow_le_pow_right₀ hKPow minorDet3) (by positivity)
        (by positivity)) (by positivity) (by positivity)) (norm_nonneg _)))⟩
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (Nat.one_le_cast.2 (hMuPos2 l))).trans (norm_le_pi_norm c l)

open Polynomial in
theorem exists_big_bound (c : ThetaCoordinateChange D) : ∃ k : ℕ, ∀ (κ : Type) [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) V y (E : ℝ) (Y m : ℕ) (a : Fin m → Vec2 D.n ℤ),
    2 ≤ E → D.TorsionMatrixCompatibility V y → 1 + ‖y‖ ≤ E → Y + 1 ≤ E → m ≤ D.n →
    (∀ l, matrixCentralizer (a l) ∈ V ∧ (∀ i, |(a l i : ℝ)| ≤ E) ∧ ∃ G q μ, PolynomialCertificate D (a l) Y G q μ) → LinearIndependent ℚ (fun l => matrixCentralizer (a l)) →
    V ≤ Submodule.span ℚ (Set.range fun l => matrixCentralizer (a l)) → (∀ t, hasFamilySizeWithAdvice D t → t *ᵥ D.y₀ = y → ∃ (i₀ : κ) (I : Fin c.N → κ),
      AnalyticOnNhd ℂ (fun v => embed2 θ i₀ (t *ᵥ c.pt v) ∘ I) (ball (c.cd D.y₀) E⁻¹) ∧
      (∀ v ∈ ball (c.cd D.y₀) E⁻¹, θ (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖embed2 θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      E⁻¹ ≤ ‖(fderiv ℂ (fun v => embed2 θ i₀ (t *ᵥ c.pt v) ∘ I) (c.cd D.y₀)).det‖) → bigN θ V y (D.hFinMod V y) (E ^ k) Y := by
  obtain ⟨Φ, T, ε, K, ε0, K0, hParamBound, hK0Bound, hUnionProp, hParamSpec⟩ := exists_theta_chart c
  obtain ⟨S, hS⟩ := EntrywiseAnalyticAt.P.exists_entry_bound_by_orbit (D := D)
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin D.n × Fin c.N => ‖c.B p.1 p.2‖
  obtain ⟨k, hk⟩ := exists_pow_bound_polynomial (4 * X ^ 2 + 2 * (C (D.n : ℝ) * (C |S| * X) * (C (D.n : ℝ) * (C (D.n : ℝ) * (2 * X ^ 2) + 1) ^ D.n * (C |S| * X))) *
    (4 * X ^ 2) * (C ε⁻¹ + C K * X) + C (D.n : ℝ) * (C (D.n.factorial : ℝ) * X ^ D.n) * (C (D.n : ℝ) * (C |S| * X) * (C (c.N : ℝ) * C |B| *
      (X * (C (c.N : ℝ) * (C (c.N.factorial : ℝ) * (6 * X) ^ c.N) * C (D.n : ℝ))))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun κ _ θ V y E Y m a E2 h hSubspace hSpan minorDet3 ha li sp hu => ?_⟩
  replace hk := hk E E2
  have hKPow : 1 ≤ E := one_le_two.trans E2
  have hEPos : 0 < E := one_pos.trans_le hKPow
  have hEPowPos : 0 < E ^ k := pow_pos hEPos k
  generalize E ^ k = W at hk hEPowPos ⊢
  obtain ⟨g, g', hZero5, ra', e, hg⟩ := exists_inverse_pair_moving_base h.1
  have e' := mul_eq_one_comm.1 e
  have gb : ∀ i j, ‖g.map ofReal i j‖ ≤ |S| * E ∧ ‖g'.map ofReal i j‖ ≤ |S| * E := fun i j => by
    have s := hS g hZero5.1 i j
    have t := mul_le_mul (le_abs_self S) hSubspace (by positivity) (abs_nonneg S)
    rw [hg, inv_eq_right_inv e] at s
    exact ⟨(norm_real _).trans_le (s.1.trans t), (norm_real _).trans_le (s.2.trans t)⟩
  choose G q μ hc using fun l => (ha l).2.2
  have hT : ((Y : ℝ) + 1) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by positivity) hSpan 2
  obtain ⟨P, hPBound, hLowerAux⟩ := gradedFamily_sum (V := V) (y := y) (fun l => gradedFamily_entry (hc l) hT l) Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hPBound hLowerAux
  have hProdBound := (StructuralData.const (by positivity) fun i j => (gb i j).2).mul ((hPBound.mono (K' := (D.n * (2 * E ^ 2) + 1) ^ D.n)
    ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) m).trans (pow_le_pow_right₀
      (le_add_of_nonneg_left (by positivity)) minorDet3))).mul (StructuralData.const (by positivity) fun i j => (gb i j).1))
  have eA : ∀ w : Fin m → ℂ, g'.map ofReal * ((∑ l, (w l * μ l) • ad D.L ℂ fun i => (a l i : ℂ)) * g.map ofReal) =
      ad D.L ℂ (g'.map ofReal *ᵥ ∑ l, (w l * μ l) • fun i => (a l i : ℂ)) := fun w => by
    rw [harm.ad_mulVec_eq_conj (map_ofReal ra'.1).2 (map_ofReal_mul_eq_one2 e'), ad_sum, mul_assoc]
    simp only [ad_smul]
  simp only [one_mul, zero_mul, mul_zero, zero_add, add_zero, map_ofReal_mul_eq_one2 e', eA] at hProdBound
  have hRBound := hProdBound.rowSchedule.1
  generalize D.n * (|S| * E) * (D.n * (D.n * (2 * E ^ 2) + 1) ^ D.n * (|S| * E)) = R at hProdBound hk hRBound
  obtain ⟨i₀, I₀, u1, hAnalytic, hMonodromy⟩ := hu g hZero5 hg
  obtain ⟨U, hU⟩ : ∃ U, U = fun v => embed2 θ i₀ (g *ᵥ c.pt v) ∘ I₀ := ⟨_, rfl⟩
  rw [← hU] at u1 hMonodromy
  have ub : ∀ v ∈ ball (c.cd D.y₀) E⁻¹, ‖U v‖ ≤ 3 := fun v hvBall => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i => by
    rw [hU]; exact (norm_le_pi_norm (embed2 θ i₀ (g *ᵥ c.pt v)) (I₀ i)).trans (hAnalytic v hvBall).2
  have t1 : 0 ≤ E ^ 2 := by positivity
  have t2 : 0 ≤ 2 * R * (4 * E ^ 2) * ε⁻¹ := by positivity
  have hProdNonneg2 : 0 ≤ K * (2 * R * (4 * E ^ 2)) * E := by positivity
  obtain ⟨J, hJDef⟩ : ∃ J : ℝ, J = D.n * (|S| * E) * (c.N * |B| * (E * (c.N * (c.N.factorial * (6 * E) ^ c.N)))) := ⟨_, rfl⟩
  have hJNonneg : 0 ≤ J := by rw [hJDef]; positivity
  have hProdNonneg : 0 ≤ D.n * (D.n.factorial * E ^ D.n) * (J * D.n) := by positivity
  replace hk : 4 * E ^ 2 + 2 * R * (4 * E ^ 2) * ε⁻¹ + K * (2 * R * (4 * E ^ 2)) * E + D.n * (D.n.factorial * E ^ D.n) * (J * D.n) ≤ W :=
    le_of_eq_of_le (by rw [hJDef]; ring) hk
  obtain ⟨c1, c2, hcBound⟩ := composeLeft hProdBound (by positivity) ε0 K0 hParamBound hK0Bound (inv_pos.2 hEPos) u1.differentiableOn hEPowPos (by rw [inv_inv]; linarith only [hk, t2, hProdNonneg2, hProdNonneg])
    (by rw [div_inv_eq_mul]; linarith only [hk, t1, hProdNonneg2, hProdNonneg]) (by rw [div_inv_eq_mul, inv_inv]; linarith only [hk, t1, t2, hProdNonneg])
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Vec2 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ, ∀ ξ, fderiv ℂ U (c.cd D.y₀) (T (g'.map ofReal *ᵥ ξ)) = Λ ξ :=
    ⟨(fderiv ℂ U (c.cd D.y₀)).toLinearMap ∘ₗ T ∘ₗ (g'.map ofReal).mulVecLin, fun _ => rfl⟩
  simp only [(hUnionProp _).1, hΛ] at hcBound
  have lb : ∀ ξ ∈ D.slice V y, ‖ξ‖ ≤ J * ‖Λ ξ‖ := fun ξ ⟨_, x, hx⟩ => by
    have p1 : D.pm y *ᵥ ξ = ξ := by rw [← hx]; exact LinearGroup.Ab.projection_idempotent2 h.1 x
    have p2 := LinearGroup.Ab.automorphism_comm_projection ra'.1 y
    rw [← hg, mulVec_mulVec, e', one_mulVec, hg] at p2
    have hInverseEq : g.map ofReal *ᵥ c.B *ᵥ T (g'.map ofReal *ᵥ ξ) = ξ := by
      rw [(hUnionProp _).2, mulVec_mulVec ξ, ← p2, ← mulVec_mulVec, p1, mulVec_mulVec, map_ofReal_mul_eq_one2 e, one_mulVec]
    have hNormB := norm_mulVec_le_card_mul (by positivity) (fun i j => (gb i j).1) (c.B *ᵥ T (g'.map ofReal *ᵥ ξ))
    have hNormBound := norm_mulVec_le_card_mul (abs_nonneg B) (fun i j => (hB (i, j)).trans (le_abs_self B)) (T (g'.map ofReal *ᵥ ξ))
    have hNormU := norm_le_of_det_fderiv_bound hKPow u1.differentiableOn ub hMonodromy (T (g'.map ofReal *ᵥ ξ))
    rw [hInverseEq, Fintype.card_fin] at hNormB
    rw [Fintype.card_fin] at hNormBound
    rw [hΛ] at hNormU
    exact (hNormB.trans (mul_le_mul_of_nonneg_left (hNormBound.trans (mul_le_mul_of_nonneg_left hNormU (by positivity))) (by positivity))).trans_eq
      (by rw [hJDef]; ring)
  obtain ⟨I', hI⟩ := exists_coords_with_norm_bound _ (finrank_slice_eq_periodCoordinate h) Λ fun ξ m z => norm_le_zero_iff.1 ((lb ξ m).trans_eq (by rw [z, norm_zero, mul_zero]))
  have en : (D.hFinMod V y : ℝ) ≤ D.n := Nat.cast_le.2 ((finrank_slice_eq_periodCoordinate h).symm.trans_le ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)))
  refine ⟨m, Fin.cons i₀ (I₀ ∘ I'), fun z => U (Φ (toFun2 (g'.map ofReal * (P z * g.map ofReal)))) ∘ I', minorDet3,
    differentiableOn_pi.2 fun i => differentiableOn_pi.1 c2 (I' i), fun z hz => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i =>
      (norm_le_pi_norm _ (I' i)).trans (ub _ (c1 z hz).2.2), fun τ => ?_, fun ν Q hQ hz => ?_⟩
  · obtain ⟨ξ, x1, hScaledCLe, hXiSpec⟩ := hI τ
    obtain ⟨w, hWidthBound, hwSpec⟩ := exists_coordinates_bound hKPow minorDet3 (fun l => (ha l).2.1) li sp (fun l => (hc l).sz.1) x1.1
    have d := ((ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (I' i) : (Fin c.N → ℂ) →L[ℂ] ℂ)).hasFDerivAt.comp 0
      (c2.differentiableAt (ball_mem_nhds _ (inv_pos.2 hEPowPos))).hasFDerivAt).fderiv
    refine ⟨w, (congrArg (· w) d).trans ((congrArg (· ∘ I') ((hcBound w).trans (congrArg Λ hWidthBound))).trans hScaledCLe), hwSpec.trans
      ((mul_le_mul_of_nonneg_left ((lb ξ x1).trans (mul_le_mul_of_nonneg_left (hXiSpec.trans (mul_le_mul_of_nonneg_right en
        (norm_nonneg τ))) hJNonneg)) (by positivity)).trans ?_)⟩
    rw [← mul_assoc J, ← mul_assoc _ (J * _)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk, t1, t2, hProdNonneg2]) (norm_nonneg τ)
  obtain ⟨hTraceBounds, hZSpec, hZRest⟩ := c1 _ hz
  obtain ⟨α, N, n1, hSupMax, sampleDegrees, hPeriod⟩ := hLowerAux _ _ fun l => scaledMatrix_mem_derivSpace (hc l) hT h (ha l).1 (ν l) hQ
    ((norm_le_pi_norm (fun l => (ν l : ℂ) / Q) l).trans_lt hTraceBounds)
  have hMapEq : (g' * (realMatrix α * g)).map ofReal = g'.map ofReal * (P (fun l => (ν l : ℂ) / Q) * g.map ofReal) := by
    rw [map_ofReal_mul8, map_ofReal_mul8, ← sampleDegrees, show (realMatrix α).map ofReal = hMem8 α from Matrix.ext fun i j => ofReal_ratCast _]
  have p := congrArg (g *ᵥ ·) (hParamSpec _ (familySize_mul ra' (familySize_mul hSupMax.hZero5 hZero5)) (by rwa [hMapEq]))
  beta_reduce at p
  rw [hMapEq, mulVec_mulVec, ← mul_assoc g, e, one_mul, ← mulVec_mulVec D.y₀, hg] at p
  have nz := (hAnalytic _ hZRest).1
  have hOneLeQPow : (1 : ℝ) ≤ Q ^ Y := one_le_pow₀ (Nat.one_le_cast.2 hQ)
  refine ⟨α, N, n1.trans ((pow_le_pow_right₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeQPow (one_le_pow₀ hKPow))) minorDet3).trans
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (by linarith only [hk, t1, t2, hProdNonneg2, hProdNonneg]) (by positivity)) 2) _)), hSupMax, hPeriod y (by rw [sub_self]; exact zero_mem _), ?_⟩
  rw [hU, ← p]
  exact ⟨_, inv_ne_zero nz, funext (Fin.cases (inv_mul_cancel₀ nz).symm fun i => div_eq_inv_mul _ _)⟩

end PureShimura2.GeometricPointStabilizers.bigN
