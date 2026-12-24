/- Reading edition
Shows points along a bounded chart stay equivalent on the half radius ball, deduces a
chain bound, and obtains a level fifteen congruence bound using the Killing matrix
adjugate.
-/

import P.SpecialPoints.S.ScheduledMatrixGrowthBounds
import P.PureShimura.P.PeriodDomainEquivalence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.encodedChartWitness
open Matrix Complex PureShimura2.Datum2 PureShimura2.H Filter Topology Metric PureShimuraBounds2.H PureShimuraBounds2.H.G
open PureShimuraBounds2.K (Sc levelPowerOperator le_affineLineGrading_of_le)
open Siegel2.uniformHeightOrSubspace (Control RelChain IsShortProduct chain_zero_iff chain_succ_iff chain_one_iff)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
open PureShimura2.N (isAutomorphismMatrix)
open PureShimura2.L (hgZero2)
variable {s : Sc} {D : Datum2}
theorem eqv_on_half_ball {c : ℕ} (h : domainShapeConst D c) : ∀ (g : ActionDatum) (R : pairConsistencyIndicator D g) (a : SubmoduleReindexing g), a.IsAnalyticDisc → ∀ t ∈ closedBall a.c (a.R / 2), ∀ j,
    Eqv D (2 ^ c) (R.pt j (a.β a.c)) (R.pt j (a.β t)) := fun g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact eqv_of_le (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.hAnalytic2 j).comp ha.2.1 ha.2.2) t b)
theorem chainBound_of_ballEquivalence {c : ℕ} (u : domainShapeConst D c) : frobeniusPrimeConst D c := fun g R k a ha => by
  have h := eqv_on_half_ball u
  refine ⟨?_, fun Γ A m γ hA ⟨L, hL, hLCond, hγ⟩ => ?_⟩
  · induction k with
    | zero => exact fun b hb => chain_zero_iff.1 hb ▸ ⟨ha, by rw [zero_add, mul_one]; exact h g R a ha⟩
    | succ k ih =>
      intro b' hb
      obtain ⟨b, hb, h1, h2, h3, -, h5⟩ := chain_succ_iff.1 hb
      have r := h1.1
      have hCenterMemHalfBall : b'.c ∈ closedBall b.c (b.R / 2) := by
        rw [mem_closedBall_iff_norm, norm_sub_rev]
        linarith [min_le_left b.R b'.R]
      refine ⟨h2, fun t ht j => ?_⟩
      have := (ih b hb).2 _ hCenterMemHalfBall j
      rw [h5 ⟨closedBall_subset_ball (half_lt_self r) hCenterMemHalfBall, mem_ball_self h2.1⟩] at this
      rw [Nat.mul_succ, pow_add]
      exact eqv_trans2 (by positivity) (by positivity) this (h g R b' h2 t ht j)
  have key : RelChain IntegralAdjoints (L.length * (k + 1) + 1) a (a.modularAction L.prod.1) := by
    clear hL hγ
    induction L with
    | nil =>
      rw [List.length_nil, zero_mul, zero_add]
      exact chain_one_iff.2 (integralAdjoints_of_eqOn ha rfl rfl fun t _ => (action_one7 _).symm)
    | cons δ L ih =>
      have h3 := ((hA δ (hLCond δ List.mem_cons_self)).trans (chain_action (ih fun x hx => hLCond x (List.mem_cons_of_mem _ hx))
        δ.1)).trans (chain_one_iff.2 (integralAdjoints_of_eqOn (b := a.modularAction (δ.1 * L.prod.1)) (analytic_disc_action (analytic_disc_action ha _) _) rfl rfl fun t ht =>
          (action_mul13 _ _ (ha.2.2 ht)).symm))
      rw [List.prod_cons, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact key.mono_of_refl (by gcongr) (integralAdjoints_of_eqOn (analytic_disc_action ha _) rfl rfl fun _ _ => rfl)
end PureShimura2.FinitenessEstimates.encodedChartWitness

namespace PureShimura2.FinitenessEstimates.Ab
open Matrix PureShimura2.L PureShimura2.Datum2 PureShimura2.LinearGroup.EffectiveHeightBounds4 Filter PureShimuraBounds2.H.G
open PureShimuraBounds2.K (Sc levelPowerOperator le_affineLineGrading_of_le)
open PureShimura2.PrimeFiltrationFamily (int_cast_mulVec_rat)
open Siegel2 (intMatrixToReal2)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt)
open Siegel2.uniformHeightOrSubspace.G (bound_mono8 coeff_degree_bound_mul isLinearApproach_add isLinearApproach_neg entryBound_transpose entryBound_intCast_iff exists_pow_bound_const_mul abs_trace_le_card_mul_bound transpose_eq_of_posSemidef trace_mul_pos trace_pairing_symm2 shiftedVertexProduct commutator_bound_of_quadratic dvdEntries_mul_left
  dvdEntries_mul_right)
variable {s : Sc} {D : Datum2}
theorem congruence_bound_at_level15 (traceOrthogonalCenter : Z s D) : ExponentVector s 15 (periodConst D) := by
  have := traceOrthogonalCenter.dim_le_initial_scale
  let W := (killingMatrix2 D.L ℤ).det • (killingMatrix2 D.L ℤ).adjugate
  have he := ((((matrixGrowthAtLevel.coord3 (s := s) (w := fun (p : SquareMatrix D.n ℝ × SquareMatrix D.n ℝ) B => Control B p.1 ∧ Control B p.2) fun _ _ => And.left).mul19
    (.const (C := toReal2 W) traceOrthogonalCenter.w)).mul19 (matrixGrowthAtLevel.coord3 fun _ _ => And.right).translateWitt).mul19 (.const traceOrthogonalCenter.tensor2.1)).up 3
  unfold matrixGrowthAtLevel PureShimuraBounds2.H.MainReduction3 at he
  have := levelPowerOperator.affineLineGrading (s := s) (j := 3)
  generalize s.affineLineGrading 3 = e at *
  obtain ⟨c, _, hc⟩ := dominanceTransferBound s ((D.n * D.n : ℕ) * ((D.n * D.n).factorial * ((D.n : ℝ) + 1) ^ (D.n * D.n)))
    (D.n * D.n * ((D.n * D.n).factorial * (D.n + 1) ^ (D.n * D.n))) (2 + e * (D.n * D.n))
  have δ0 : 0 < ((killingMatrix2 D.L ℤ).det : ℝ) ^ 2 := sq_pos_iff.2 ((Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℝ) D.mem))
  have hKillingDet : toReal2 W * killingMatrix2 D.L ℝ = ((killingMatrix2 D.L ℤ).det : ℝ) ^ 2 • 1 := (castReal_mul W (killingMatrix2 D.L ℤ)).symm.trans (by
    rw [smul_mul_assoc, adjugate_mul, sq, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← castReal_one]
    exact (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _).trans (congrArg _ (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _)))
  have hTraceForm : ∀ a b, ((a * W * bᵀ * killingMatrix2 D.L ℤ).trace : ℤ) = shiftedVertexProduct (toReal2 W) (killingMatrix2 D.L ℝ) (toReal2 a) (toReal2 b) := fun a b => by
    rw [← int_to_real_trace]
    change (toReal2 _).trace = _
    rw [castReal_mul, castReal_mul, castReal_mul]
    rfl
  refine ⟨c, ⟨le_affineLineGrading_of_le s _ _⟩, fun U y N v n x B o p hB hN hx li st => ?_⟩
  have hH := PrimeFiltrationFamily.twisted_killing_posDef o.1
  have hAdComm := trace_formula hKillingDet o.1
  have c0 : Commute (ad D.L ℝ y) (toReal2 v) := sub_eq_zero.1 ((diffOp_self_eq_zero_iff p o y).2 o.2.2)
  have c1 : twistMatrix D.L y * toReal2 v = toReal2 v * twistMatrix D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  let φ : Module.End ℝ (SquareMatrix D.n ℝ) := LinearMap.mulRight ℝ (toReal2 v) - LinearMap.mulLeft ℝ (toReal2 v)
  have hφ : ∀ z, φ (toReal2 z) = toReal2 (z * v - v * z) := fun z => by rw [castReal_sub, castReal_mul, castReal_mul]; rfl
  let gramMatrix2 : Matrix (Fin n) (Fin n) ℤ := of fun i j => (x i * W * (x j)ᵀ * killingMatrix2 D.L ℤ).trace
  let commGramMatrix : Matrix (Fin n) (Fin n) ℤ := of fun i j => ((x i * v - v * x i) * W * (x j * v - v * x j)ᵀ * killingMatrix2 D.L ℤ).trace
  have := Siegel2.uniformHeightOrSubspace.hLiftCongr _ (shiftedVertexProduct (toReal2 W) (killingMatrix2 D.L ℝ)) (LinearMap.mulRight ℝ (twistMatrix D.L y) ∘ₗ LinearMap.mulLeft ℝ (twistMatrix D.L y)) φ n
    (fun i => toReal2 (x i)) (N ^ 2) ((Int.castRingHom ℝ).mapMatrix gramMatrix2) ((Int.castRingHom ℝ).mapMatrix commGramMatrix)
    (fun u w => (hAdComm u w).trans ((congrArg _ (trace_pairing_symm2 (transpose_eq_of_posSemidef hH.inv.posSemidef) (hyPolar o.1) _ _)).trans (hAdComm w u).symm))
    (fun u hu => (mul_pos δ0 (trace_mul_pos hH.inv hH hu)).trans_eq (hAdComm u u).symm)
    (LinearMap.ext fun z => by
      change twistMatrix D.L y * (z * toReal2 v - toReal2 v * z) * twistMatrix D.L y =
        twistMatrix D.L y * z * twistMatrix D.L y * toReal2 v - toReal2 v * (twistMatrix D.L y * z * twistMatrix D.L y)
      linear_combination (norm := noncomm_ring) -(twistMatrix D.L y * z * c1) - c1 * z * twistMatrix D.L y)
    (fun u => (hAdComm _ _).trans_le ((mul_le_mul_of_nonneg_left ((commutator_bound_of_quadratic hH (projection_zero_of_neg_eigenvector p) (transpose_mul_killingForm_comm p o) (projection_mul_identity p o)).1 u) δ0.le).trans_eq
      ((mul_left_comm _ _ _).trans (congrArg _ (hAdComm u u).symm)))) li
    (fun i => realSpan_range_eq x ▸ involution_conj_mem_realSpan o.1 st (intCast_mem_realSpan ⟨i, rfl⟩)) (fun i j => ⟨hTraceForm _ _, by rw [hφ, hφ]; exact hTraceForm _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · exact Or.inl fun z hz => sub_eq_zero.1 (realSpan_map_mem_of_generators φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) z hz)
  have e' : (((Int.castRingHom ℝ).mapMatrix gramMatrix2).adjugate * (Int.castRingHom ℝ).mapMatrix commGramMatrix).trace =
      ((gramMatrix2.adjugate * commGramMatrix).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e'] at h1 h2
  refine Or.inr ⟨(gramMatrix2.adjugate * commGramMatrix).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn : n ≤ D.n * D.n := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin] at this
    have hOneLePow : 1 ≤ B ^ e := one_le_pow₀ (by linarith)
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix gramMatrix2 i j| ≤ ((D.n : ℝ) + 1) * B ^ e := fun i j => by
      have := abs_trace_le_card_mul_bound (he (toReal2 (x i), toReal2 (x j)) B hB ⟨entryBound_intCast_iff.2 (hx i), entryBound_intCast_iff.2 (hx j)⟩)
      rw [Pi.one_apply, abs_one, Fintype.card_fin] at this
      exact ((congrArg abs (hTraceForm (x i) (x j))).trans_le this).trans (by linarith)
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((D.n : ℝ) + 1) * B ^ e := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left D.n.cast_nonneg) hOneLePow
    calc _ ≤ ((D.n * D.n : ℕ) : ℝ) * B ^ 2 * ((D.n * D.n).factorial * (((D.n : ℝ) + 1) * B ^ e) ^ (D.n * D.n)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · have t : ∀ {m} {A : SquareMatrix m ℤ}, placeDividesInt l A → (l : ℤ) ∣ A.trace := fun h => Finset.dvd_sum fun q _ => h q q
    exact Int.natCast_dvd.1 (t (dvdEntries_mul_left _ fun i j =>
      t (dvdEntries_mul_right (dvdEntries_mul_right (dvdEntries_mul_right (commutator_dvd_of_commute (hl i)) W) (x j * v - v * x j)ᵀ) (killingMatrix2 D.L ℤ))))
end PureShimura2.FinitenessEstimates.Ab
