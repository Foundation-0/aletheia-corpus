/- Reading edition
Tracks explicit Ackermann-type bounds through row schedules for coordinate changes,
perturbed grids, reduction and stabilizer inputs, deducing an explicitly bounded schedule
for producing separating forms.
-/

import P.SpecialPoints.Q.QuantitativeDoubleCosetConditions
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.P.PowerBoundsForNaturalPolynomials
import P.PureShimura.S.SeparatingFormsFromAuxiliaryInputs

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix Complex Metric PureShimura2.L PureShimura2.Z.Lattice5
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.SubdataAndModularForms (hMem8)
open Siegel2.F (embed2)
local notation "natPolynomialX" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
variable {D : Datum2}
theorem coord_change_schedule_bound {scaleFactor20 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 scaleFactor20) (c : ThetaCoordinateChange D) (_ : D.n ≤ scaleFactor20) (_ : c.N ≤ scaleFactor20) (hbMem : PureShimuraBounds2.EffectiveBounds3.boundedChartWitnesses D scaleFactor20 c) (hS : ∀ g, hasFamilySizeWithAdvice D g → ∀ i j,
    |g i j| ≤ scaleFactor20 * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ scaleFactor20 * (1 + ‖g *ᵥ D.y₀‖)) (hB : ∀ i j, ‖c.B i j‖ ≤ scaleFactor20) :
    ∃ k ≤ PureShimuraBounds2.A 30 scaleFactor20, PureShimuraBounds2.Setup6.rowSchedule (fun _ : True => exists_big_bound c) k := by
  obtain ⟨Φ, T, ε0, K0, hPhiSpec, hK0Bound, hUnionProp, hParamSpec⟩ := hbMem
  have : scaleFactor20 ≤ scaleFactor20 := le_rfl
  obtain ⟨k, k1_2, hk⟩ := PureShimuraBounds2.Setup6.exists_aeval_power_bound (4 * natPolynomialX ^ 2 + 2 * (D.n * (scaleFactor20 * natPolynomialX) * (D.n * (D.n * (2 * natPolynomialX ^ 2) + 1) ^ D.n * (scaleFactor20 * natPolynomialX))) *
    (4 * natPolynomialX ^ 2) * (scaleFactor20 + scaleFactor20 * natPolynomialX) + D.n * (D.n.factorial * natPolynomialX ^ D.n) * (D.n * (scaleFactor20 * natPolynomialX) * (c.N * scaleFactor20 *
      (natPolynomialX * (c.N * (c.N.factorial * (6 * natPolynomialX) ^ c.N) * D.n)))))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hk
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at k1_2
  refine ⟨k, k1_2.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods), fun κ _ θ V y E Y m a E2 h theta_mem_projective_cone hSpan minorDet3 ha li sp hu => ?_⟩
  replace hk := hk E E2
  have hKPow : 1 ≤ E := one_le_two.trans E2
  have hEPos : 0 < E := one_pos.trans_le hKPow
  have generatedLieSubmodule : 0 < E ^ k := pow_pos hEPos k
  generalize E ^ k = W at hk generatedLieSubmodule ⊢
  obtain ⟨g, g', hZero5, ra', e, hg⟩ := exists_inverse_pair_moving_base h.1
  have e' := mul_eq_one_comm.1 e
  have gb : ∀ i j, ‖g.map ofReal i j‖ ≤ (scaleFactor20 : ℝ) * E ∧ ‖g'.map ofReal i j‖ ≤ (scaleFactor20 : ℝ) * E := fun i j => by
    have s := hS g hZero5 i j
    have t := mul_le_mul (le_refl (scaleFactor20 : ℝ)) theta_mem_projective_cone (by positivity) K0.le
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
  have hRowSched := hProdBound.rowSchedule.1
  generalize D.n * ((scaleFactor20 : ℝ) * E) * (D.n * (D.n * (2 * E ^ 2) + 1) ^ D.n * ((scaleFactor20 : ℝ) * E)) = R at hProdBound hk hRowSched
  obtain ⟨i₀, I₀, u1, hAnalytic, hMonodromy⟩ := hu g hZero5 hg
  obtain ⟨U, hU⟩ : ∃ U, U = fun v => embed2 θ i₀ (g *ᵥ c.pt v) ∘ I₀ := ⟨_, rfl⟩
  rw [← hU] at u1 hMonodromy
  have ub : ∀ v ∈ ball (c.cd D.y₀) E⁻¹, ‖U v‖ ≤ 3 := fun v hvBall => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i => by
    rw [hU]; exact (norm_le_pi_norm (embed2 θ i₀ (g *ᵥ c.pt v)) (I₀ i)).trans (hAnalytic v hvBall).2
  have t1 : 0 ≤ E ^ 2 := by positivity
  have t2 : 0 ≤ 2 * R * (4 * E ^ 2) * (scaleFactor20 : ℝ)⁻¹⁻¹ := by positivity
  have hNonneg : 0 ≤ (scaleFactor20 : ℝ) * (2 * R * (4 * E ^ 2)) * E := by positivity
  obtain ⟨J, hJDef⟩ : ∃ J : ℝ, J = D.n * ((scaleFactor20 : ℝ) * E) * (c.N * (scaleFactor20 : ℝ) * (E * (c.N * (c.N.factorial * (6 * E) ^ c.N)))) := ⟨_, rfl⟩
  have hJNonneg : 0 ≤ J := by rw [hJDef]; positivity
  have hProdNonneg2 : 0 ≤ D.n * (D.n.factorial * E ^ D.n) * (J * D.n) := by positivity
  replace hk : 4 * E ^ 2 + 2 * R * (4 * E ^ 2) * (scaleFactor20 : ℝ)⁻¹⁻¹ + (scaleFactor20 : ℝ) * (2 * R * (4 * E ^ 2)) * E + D.n * (D.n.factorial * E ^ D.n) * (J * D.n) ≤ W :=
    le_of_eq_of_le (by rw [hJDef, inv_inv]; ring) hk
  obtain ⟨c1, c2, hcBound⟩ := composeLeft hProdBound (by positivity) ε0 K0 hPhiSpec hK0Bound (inv_pos.2 hEPos) u1.differentiableOn generatedLieSubmodule (by rw [inv_inv]; linarith only [hk, t2, hNonneg, hProdNonneg2])
    (by rw [div_inv_eq_mul]; linarith only [hk, t1, hNonneg, hProdNonneg2]) (by rw [div_inv_eq_mul, inv_inv]; linarith only [hk, t1, t2, hProdNonneg2])
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Vec2 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ, ∀ ξ, fderiv ℂ U (c.cd D.y₀) (T (g'.map ofReal *ᵥ ξ)) = Λ ξ :=
    ⟨(fderiv ℂ U (c.cd D.y₀)).toLinearMap ∘ₗ T ∘ₗ (g'.map ofReal).mulVecLin, fun _ => rfl⟩
  simp only [(hUnionProp _).1, hΛ] at hcBound
  have lb : ∀ ξ ∈ D.slice V y, ‖ξ‖ ≤ J * ‖Λ ξ‖ := fun ξ ⟨_, x, hx⟩ => by
    have p1 : D.pm y *ᵥ ξ = ξ := by rw [← hx]; exact LinearGroup.Ab.projection_idempotent2 h.1 x
    have p2 := LinearGroup.Ab.automorphism_comm_projection ra'.1 y
    rw [← hg, mulVec_mulVec, e', one_mulVec, hg] at p2
    have hStep16 : g.map ofReal *ᵥ c.B *ᵥ T (g'.map ofReal *ᵥ ξ) = ξ := by
      rw [(hUnionProp _).2, mulVec_mulVec ξ, ← p2, ← mulVec_mulVec, p1, mulVec_mulVec, map_ofReal_mul_eq_one2 e, one_mulVec]
    have hNormB := norm_mulVec_le_card_mul (by positivity) (fun i j => (gb i j).1) (c.B *ᵥ T (g'.map ofReal *ᵥ ξ))
    have hNormT := norm_mulVec_le_card_mul K0.le hB (T (g'.map ofReal *ᵥ ξ))
    have hNormU := norm_le_of_det_fderiv_bound hKPow u1.differentiableOn ub hMonodromy (T (g'.map ofReal *ᵥ ξ))
    rw [hStep16, Fintype.card_fin] at hNormB
    rw [Fintype.card_fin] at hNormT
    rw [hΛ] at hNormU
    exact (hNormB.trans (mul_le_mul_of_nonneg_left (hNormT.trans (mul_le_mul_of_nonneg_left hNormU (by positivity))) (by positivity))).trans_eq
      (by rw [hJDef]; ring)
  obtain ⟨I', hI⟩ := exists_coords_with_norm_bound _ (finrank_slice_eq_periodCoordinate h) Λ fun ξ m z => norm_le_zero_iff.1 ((lb ξ m).trans_eq (by rw [z, norm_zero, mul_zero]))
  have en : (D.hFinMod V y : ℝ) ≤ D.n := Nat.cast_le.2 ((finrank_slice_eq_periodCoordinate h).symm.trans_le ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)))
  refine ⟨m, Fin.cons i₀ (I₀ ∘ I'), fun z => U (Φ (toFun2 (g'.map ofReal * (P z * g.map ofReal)))) ∘ I', minorDet3,
    differentiableOn_pi.2 fun i => differentiableOn_pi.1 c2 (I' i), fun z hz => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i =>
      (norm_le_pi_norm _ (I' i)).trans (ub _ (c1 z hz).2.2), fun τ => ?_, fun ν Q hQPos19 hz => ?_⟩
  · obtain ⟨ξ, x1, scaled_C_zero_add_beta_le_C_zero_aux, hXiSpec⟩ := hI τ
    obtain ⟨w, hWidthBound, hwSpec⟩ := exists_coordinates_bound hKPow minorDet3 (fun l => (ha l).2.1) li sp (fun l => (hc l).sz.1) x1.1
    have d := ((ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (I' i) : (Fin c.N → ℂ) →L[ℂ] ℂ)).hasFDerivAt.comp 0
      (c2.differentiableAt (ball_mem_nhds _ (inv_pos.2 generatedLieSubmodule))).hasFDerivAt).fderiv
    refine ⟨w, (congrArg (· w) d).trans ((congrArg (· ∘ I') ((hcBound w).trans (congrArg Λ hWidthBound))).trans scaled_C_zero_add_beta_le_C_zero_aux), hwSpec.trans
      ((mul_le_mul_of_nonneg_left ((lb ξ x1).trans (mul_le_mul_of_nonneg_left (hXiSpec.trans (mul_le_mul_of_nonneg_right en
        (norm_nonneg τ))) hJNonneg)) (by positivity)).trans ?_)⟩
    rw [← mul_assoc J, ← mul_assoc _ (J * _)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk, t1, t2, hNonneg]) (norm_nonneg τ)
  obtain ⟨hOneLeZ2, hZSpec, hZRest⟩ := c1 _ hz
  obtain ⟨α, N, n1, neg_one_zpow_mul_self3, hSubLe7, hPeriod2⟩ := hLowerAux _ _ fun l => scaledMatrix_mem_derivSpace (hc l) hT h (ha l).1 (ν l) hQPos19
    ((norm_le_pi_norm (fun l => (ν l : ℂ) / Q) l).trans_lt hOneLeZ2)
  have hMapEq : (g' * (realMatrix α * g)).map ofReal = g'.map ofReal * (P (fun l => (ν l : ℂ) / Q) * g.map ofReal) := by
    rw [map_ofReal_mul8, map_ofReal_mul8, ← hSubLe7, show (realMatrix α).map ofReal = hMem8 α from Matrix.ext fun i j => ofReal_ratCast _]
  have p := congrArg (g *ᵥ ·) (hParamSpec _ (familySize_mul ra' (familySize_mul neg_one_zpow_mul_self3.hZero5 hZero5)) (by rwa [hMapEq]))
  beta_reduce at p
  rw [hMapEq, mulVec_mulVec, ← mul_assoc g, e, one_mul, ← mulVec_mulVec D.y₀, hg] at p
  have nz := (hAnalytic _ hZRest).1
  have hPowLe14 : (1 : ℝ) ≤ Q ^ Y := one_le_pow₀ (Nat.one_le_cast.2 hQPos19)
  refine ⟨α, N, n1.trans ((pow_le_pow_right₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hPowLe14 (one_le_pow₀ hKPow))) minorDet3).trans
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (by linarith only [hk, t1, t2, hNonneg, hProdNonneg2]) (by positivity)) 2) _)), neg_one_zpow_mul_self3, hPeriod2 y (by rw [sub_self]; exact zero_mem _), ?_⟩
  rw [hU, ← p]
  exact ⟨_, inv_ne_zero nz, funext (Fin.cases (inv_mul_cancel₀ nz).symm fun i => div_eq_inv_mul _ _)⟩
end PureShimura2.GeometricPointStabilizers.bigN
namespace PureShimura2.GeometricPointStabilizers.bigN
open MvPolynomial Metric
set_option maxSynthPendingDepth 3
theorem schedule_transfer_perturbed {m c : ℕ} (inducedMap : PureShimuraBounds2.Setup6.rowSchedule (fun h : PerturbedGridNonvanishing => h m) c) : PureShimuraBounds2.Setup6.rowSchedule (fun h : PerturbedGridNonvanishing => homogeneous_eq_zero_of_grid_vanishing h m) c := by
  refine fun e j Q W Ψ Φ hWLe3 d b r h hQ z => eq_zero_of_dehomogenized h fun τ => ?_
  have generatedLieSubmodule : 0 < W := one_pos.trans_le hWLe3
  have hQPos19 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQ
  have hPowLe14 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQPos19.ne'
  choose ρ r1 r2 using r
  have ev : ∀ w : Fin m → ℂ, eval ((Q : ℂ) • w) (hSegment (Fin.cons 1 (Ψ 0)) (fun l => (Q : ℂ)⁻¹ • Fin.cons 0 (fderiv ℂ Ψ 0 (Pi.single l 1))) Φ) =
      eval (Fin.cons 1 (Ψ 0 + fderiv ℂ Ψ 0 w)) Φ := fun w => by
    rw [eval_affineSubst]
    refine congrArg (eval · Φ) (_root_.funext (Fin.cases (by simp [Finset.sum_apply]) fun i => ?_))
    have e1 : ∀ l, ((Q : ℂ) • w) l * (Q : ℂ)⁻¹ = w l := fun l => by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ hPowLe14, one_mul]
    have e2 : fderiv ℂ Ψ 0 w = ∑ l, w l • fderiv ℂ Ψ 0 (Pi.single l 1) := by
      rw [(congrArg (fderiv ℂ Ψ 0) (pi_eq_sum_univ' w)).trans (map_sum _ _ _)]
      exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
    simp only [smul_smul, e1]
    simp only [e2, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_succ]
  have nz : ∀ ν : Fin m → Fin (j + 1), ‖fun l => ((ν l : ℕ) : ℂ) / Q‖ ≤ j / Q := fun ν =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.lt_succ_iff.1 (ν l).2)) hQPos19.le
  have hKPow : 1 ≤ Real.exp ((j + 2) ^ c) := Real.one_le_exp (by positivity)
  have hJCastNonneg : (0 : ℝ) ≤ j := j.cast_nonneg
  have mem : ∀ ν : Fin m → Fin (j + 1), (fun l => ((ν l : ℕ) : ℂ) / Q) ∈ ball (0 : Fin m → ℂ) W⁻¹ := fun ν =>
    mem_ball_zero_iff.2 ((nz ν).trans_lt (by
      rw [div_lt_iff₀ hQPos19, inv_mul_eq_div, lt_div_iff₀ generatedLieSubmodule]
      refine lt_of_lt_of_le ?_ ((le_mul_of_one_le_right (by positivity) hKPow).trans hQ)
      have a1 : W ≤ 12 * W ^ 3 := by linarith [le_self_pow₀ hWLe3 three_ne_zero]
      have a2 : (j : ℝ) < (j + 1) ^ 2 := by linarith [sq_nonneg (j : ℝ)]
      rw [mul_comm]
      exact mul_lt_mul' a1 a2 hJCastNonneg (by positivity)))
  have P0 := inducedMap j (fun ν => (Q : ℂ) • ((fun l => ((ν l : ℕ) : ℂ) / Q) +
    ρ (Ψ (fun l => ((ν l : ℕ) : ℂ) / Q) - Ψ 0 - fderiv ℂ Ψ 0 fun l => ((ν l : ℕ) : ℂ) / Q))) _ (fun ν i => ?_)
      ((totalDegree_affineSubst_le _ _ Φ).trans h.totalDegree_le) fun ν => (ev _).trans (by
        rw [map_add, r1, add_sub_cancel, add_sub_cancel]; exact z _ (mem ν))
  · have := ev (ρ (τ - Ψ 0))
    rw [P0, map_zero, r1, add_sub_cancel] at this
    exact this.symm
  have s := norm_taylor_remainder_le (inv_pos.2 generatedLieSubmodule) d b (mem ν)
  rw [sub_zero, div_inv_eq_mul] at s
  have s2 := ((norm_le_pi_norm _ i).trans (r2 _)).trans (mul_le_mul_of_nonneg_left (s.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (nz ν) generatedLieSubmodule.le) 2) (by norm_num))) generatedLieSubmodule.le)
  rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, mul_div_cancel₀ _ hPowLe14, add_sub_cancel_left, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left s2 hQPos19.le).trans ?_
  rw [show Q * (W * (4 * 3 * (j / Q * W) ^ 2)) = 12 * W ^ 3 * j ^ 2 / Q by field_simp <;> ring, Real.exp_neg, div_le_iff₀ hQPos19,
    inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJCastNonneg (by linarith) 2) (by positivity))
    (Real.exp_pos _).le) hQ
end PureShimura2.GeometricPointStabilizers.bigN
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix MvPolynomial Metric
local notation "natPolynomialX" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
variable {D : Datum2}
theorem perturbed_grid_schedule_bound {scaleFactor20 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 scaleFactor20) (inducedMap : ∀ e, PureShimuraBounds2.Setup6.rowSchedule (fun h : PerturbedGridNonvanishing => h e) (2 * e + 3)) (k₀ : ℕ) (_ : k₀ ≤ scaleFactor20) (_ : D.n ≤ scaleFactor20) :
    ∃ c ≤ PureShimuraBounds2.A 30 scaleFactor20, PureShimuraBounds2.Setup6.rowSchedule (fun h : PerturbedGridNonvanishing => exists_indices_of_orbit_vanishing (D := D) h k₀) c := by
  have h0 := fun m => schedule_transfer_perturbed (inducedMap m)
  obtain ⟨c, k1_2, hc⟩ := PureShimuraBounds2.Setup6.exists_aeval_power_bound (k₀ + D.n * (2 * (natPolynomialX * (12 + 3 * natPolynomialX + 2 * natPolynomialX + natPolynomialX ^ (2 * D.n + 3) + 1) + natPolynomialX)))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hc
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at k1_2
  refine ⟨c, k1_2.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods), fun κ θ V y e X W Y hTwoLeX2 hPeriods hWLe3 hRestrict ⟨m, I, Ψ, minorDet3, d, b, r, p⟩ => ⟨I, fun j Φ hΦ z => ?_⟩⟩
  have hJCastNonneg : (0 : ℝ) ≤ j := j.cast_nonneg
  have hjAddTwoLeXAddJ : (j : ℝ) + 2 ≤ X + j := by linarith
  replace hPeriods : Y ≤ X + j := by linarith
  replace hRestrict : W ≤ Real.exp (X + j) := hRestrict.trans (Real.exp_le_exp.2 (by linarith))
  replace hc := hc (X + j) (by linarith)
  generalize X + j = Z at hjAddTwoLeXAddJ hPeriods hRestrict hc z
  have hZNonneg : 0 ≤ Z := by linarith
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have l1 : 12 * W ^ 3 * (j + 1) ^ 2 * Real.exp ((j + 2) ^ (2 * m + 3)) ≤ Real.exp (12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    refine mul_le_mul (mul_le_mul (mul_le_mul (ex 12) ((pow_le_pow_left₀ (by linarith) hRestrict 3).trans_eq (Real.exp_nat_mul Z 3).symm)
      (by positivity) (by positivity)) ((pow_le_pow_left₀ (by positivity) (le_trans (by linarith) (ex Z)) 2).trans_eq
        (Real.exp_nat_mul Z 2).symm) (by positivity) (by positivity)) (Real.exp_le_exp.2 ((pow_le_pow_left₀ (by positivity) hjAddTwoLeXAddJ _).trans
          (pow_le_pow_right₀ (by linarith) (by omega)))) (by positivity) (by positivity)
  have u0 : 0 ≤ 12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3) := by positivity
  generalize 12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3) = u at l1 u0 hc
  have hCeilExpLeExpAddOne : (⌈Real.exp u⌉₊ : ℝ) ≤ Real.exp (u + 1) := by
    have a1 := Nat.ceil_lt_add_one (Real.exp_pos u).le
    have a2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos u).le
    rw [Real.exp_add]
    linarith [Real.one_le_exp u0]
  refine h0 m e j ⌈Real.exp u⌉₊ W Ψ Φ hWLe3 d b r hΦ (l1.trans (Nat.le_ceil _)) fun ν hν => ?_
  obtain ⟨α, N, n1, neg_one_zpow_mul_self3, hSubLe7, s, -, hPeriod2⟩ := p ν _ (Nat.ceil_pos.2 (Real.exp_pos u)) hν
  rw [hPeriod2, eval_smul_homogeneous7 hΦ, z α N neg_one_zpow_mul_self3 (le_trans ?_ (Real.exp_le_exp.2 hc)) hSubLe7, mul_zero]
  have hCeilExpPowMulWLe : (⌈Real.exp u⌉₊ : ℝ) ^ Y * W ≤ Real.exp (Z * (u + 1) + Z) := by
    rw [Real.exp_add]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hCeilExpLeExpAddOne Y).trans ((Real.exp_nat_mul _ Y).symm.trans_le (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hPeriods (by positivity))))) hRestrict (by linarith) (by positivity)
  rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (ex _) (n1.trans (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) hCeilExpPowMulWLe 2).trans_eq
    (Real.exp_nat_mul _ 2).symm) _)) (by positivity) (by positivity)
end PureShimura2.GeometricPointStabilizers.bigN
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix MvPolynomial PureShimura2.L PureShimura2.LinearGroup
set_option maxSynthPendingDepth 3
variable {D : Datum2}
theorem combine_reduction_stabilizer_schedules {c₁ c₂ : ℕ} (h1 : PureShimuraBounds2.Setup6.rowSchedule (fun h : reductionStabilizerBound => h D) c₁) (h2 : PureShimuraBounds2.Setup6.rowSchedule (fun h : uniformPointStabilizerBound => h D) c₂) :
    PureShimuraBounds2.Setup6.witnessRelation (fun h : uniformPointStabilizerBound => exists_basis_certificates (D := D) h) c₁ c₂ := by
  refine fun V y B o sp => right_independent_of_basis_change (fun t => matrixCentralizer t ∈ V ∧ (∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧
    ∃ G q μ, PolynomialCertificate D t (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) fun x hx => by_contra fun n => ?_
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  have e : ∀ w, eval w (hSegment (0 : Unit → ℚ) (fun i _ => f fun j => if i = j then 1 else 0) (X ())) = f w := fun w => by
    rw [eval_affineSubst, eval_X, zero_add, Finset.sum_apply]
    exact (f.pi_apply_eq_sum_univ w).symm
  obtain ⟨t, p, p1, p2, hStep16, hTSpec⟩ := h1 V y B 1 _ o sp ((totalDegree_affineSubst_le _ _ _).trans (totalDegree_X _).le) ⟨x, hx, (e x).trans_ne f1⟩
  have s : ∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ) := fun i => (hTSpec i).trans_eq (by push_cast; ring)
  exact hStep16 ((e _).trans (f2.le (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨t, ⟨p2.1, s, (h2 p p1.1 t _ (p2.2 _ p2.1 (ad_mulVec_self _))).1 s⟩, rfl⟩))))
end PureShimura2.GeometricPointStabilizers.bigN
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix Filter PureShimura2.L PureShimura2.H
open Module (finrank)
local notation "natPolynomialX" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
def IsGenericPair {D : Datum2} (C : D.ThetaFamilyData) (k k₁ b : ℕ) : Prop := ∀ y V (B : ℕ) (X : ℝ), ‖y‖ ≤ b * (1 + X) → D.TorsionMatrixCompatibility V y → D.PrimePowerOrbitLocalSpec V B → 2 ≤ X → B ≤ X →
  Real.exp (-X) ≤ thetaMonomialSum D (C.θ 3) (C.𝒯 3) y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ bigN (C.θ 3) V y (D.hFinMod V y) (Real.exp (X ^ k₁) ^ k) Y
theorem separating_forms_schedule_bound {scaleFactor20 : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 scaleFactor20) (idealUnit : Siegel2.F.domainAutomorphismProperties) (inducedMap : ∀ e, PureShimuraBounds2.Setup6.rowSchedule (fun h : PerturbedGridNonvanishing => h e) (2 * e + 3)) {S : Scheme2} {D : Datum2} {k k₁ wronskianProductTerm : ℕ} (_ : k ≤ scaleFactor20)
    (_ : k₁ ≤ scaleFactor20) (k1_2 : 1 ≤ k₁) (down2 : D.n ≤ scaleFactor20) (proj2 : (killingMatrix2 D.L ℤ).det.natAbs ^ 2 ≤ scaleFactor20) (_ : (S.C D).r 3 ≤ scaleFactor20) (zero_add_shift_eq_mixed_add_zero : PureShimuraBounds2.ValuationMatrixBounds.ReductionFromThetaNorm wronskianProductTerm (S.C D))
    (h1 : IsGenericPair (S.C D) k k₁ wronskianProductTerm) : ∃ c ≤ PureShimuraBounds2.A 40 scaleFactor20, PureShimuraBounds2.Setup6.rowSchedule (fun h : SeparatingFormsExist2 S => h D) c := by
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨c₁, _, h2⟩ := perturbed_grid_schedule_bound (D := D) exists_model_with_given_periods inducedMap _ proj2 down2
  obtain ⟨e, e1, he⟩ := PureShimuraBounds2.Setup6.exists_aeval_power_bound (((k + 1) * ((S.C D).r 3 * (natPolynomialX * natPolynomialX) + natPolynomialX) ^ k₁ + natPolynomialX) ^ c₁)
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at e1
  refine ⟨e, e1.trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods), fun y F η V B hi ho o d => ?_⟩
  obtain ⟨γ, hγ, r⟩ := zero_add_shift_eq_mixed_add_zero y hi.1 _ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ho.1)) (depth idealUnit hi ho)
  have g := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence hγ
  obtain ⟨o', ws', md'⟩ := PrimeFiltrationFamily.translateWitt canonical_heights_holds3 lie_domain_transport_by_isomorphism2 g o
  have hOrder := ho.1
  have d0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hBNonneg : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨X₀, hX⟩ : ∃ X₀ : ℝ, X₀ = finrank ℚ F + η + B + 2 := ⟨_, rfl⟩
  have hTwoLeX2 : 2 ≤ X₀ := by linarith
  have hProdNonneg : 0 ≤ ((S.C D).r 3 : ℝ) * (X₀ * X₀) := by positivity
  have r1 : ((S.C D).r 3 : ℝ) * (finrank ℚ F * η) ≤ (S.C D).r 3 * (X₀ * X₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) hOrder (by linarith)) (Nat.cast_nonneg _)
  obtain ⟨Y, theta_mem_projective_cone, hYBound⟩ := h1 _ _ B ((S.C D).r 3 * (X₀ * X₀) + X₀) (r.trans (mul_le_mul_of_nonneg_left (by linarith) wronskianProductTerm.cast_nonneg)) o' (PrimeFiltrationFamily.projection_level_map_aut g d) (by linarith) (by linarith) (by
    rw [Z.Lattice5.ratioSum_congruence_invariant b hi.1 hγ]
    exact (Real.exp_le_exp.2 (by linarith)).trans (depth idealUnit hi ho))
  rw [md'] at hYBound
  have hTwoLePow : 2 ≤ ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have mono : ∀ j : ℕ, ((k + 1) * ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ + j) ^ c₁ ≤ (finrank ℚ F + η + B + j + 2) ^ e := fun j => by
    have hJCastNonneg : (0 : ℝ) ≤ j := j.cast_nonneg
    refine le_trans ?_ (he _ (by linarith))
    have a1 : X₀ ≤ finrank ℚ F + η + B + j + 2 := by linarith
    have a2 : (j : ℝ) ≤ finrank ℚ F + η + B + j + 2 := by linarith
    generalize (finrank ℚ F + η + B + j + 2 : ℝ) = X₁ at a1 a2
    have a3 : 0 ≤ X₁ := by linarith
    gcongr
  generalize ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ = Z at theta_mem_projective_cone hYBound hTwoLePow mono
  have hKZNonneg : 0 ≤ k * Z := by positivity
  obtain ⟨I, hI⟩ := h2 _ _ _ _ _ ((k + 1) * Z) _ Y (by linarith) (by linarith) (one_le_pow₀ (Real.one_le_exp (by linarith)))
    ((Real.exp_nat_mul Z k).symm.trans_le (Real.exp_le_exp.2 (by linarith))) hYBound
  refine ⟨I, fun j Φ hΦ z => hI j Φ hΦ fun α N hZero5 n m => ?_⟩
  obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := ws'.ge ⟨hZero5.hom.2 _ o'.1, m⟩
  replace scaled_C_zero_add_beta_le_C_zero_aux : act2 γ x = realMatrix α *ᵥ act2 γ y := scaled_C_zero_add_beta_le_C_zero_aux
  have hConjMem := (IsIntegralHom2.castMap2 (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (inv_mem hγ))).mul (hZero5.mul (IsIntegralHom2.castMap2 g))
  rw [one_mul, mul_one] at hConjMem
  have ex : W.reindexRat (castMap2 γ⁻¹ * (α * castMap2 γ)) y = x := by
    show realMatrix (castMap2 γ⁻¹ * (α * castMap2 γ)) *ᵥ y = x
    rw [ratMatrixToReal_mul, ratMatrixToReal_mul, ← mulVec_mulVec, ← mulVec_mulVec, PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast, PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast, ← scaled_C_zero_add_beta_le_C_zero_aux, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]
  have hOneLeZ2 := z _ _ hConjMem.hom hConjMem.down2 (((Real.log_le_iff_le_exp (Nat.cast_pos.2 hConjMem.down2.1)).2 n).trans (mono j)) (by rwa [ex])
  obtain ⟨s, -, hSepEq⟩ := (b.sep x x1.1 _ (PrimeFiltrationFamily.arithmetic_action_mem_domain g x1.1)).2 ⟨γ, hγ, rfl⟩
  rw [ex] at hOneLeZ2
  rw [← scaled_C_zero_add_beta_le_C_zero_aux, hSepEq]
  exact (eval_smul_homogeneous7 hΦ s ((S.C D).θ 3 x ∘ I)).trans (by rw [hOneLeZ2, mul_zero])
end PureShimura2.GeometricPointStabilizers.bigN
