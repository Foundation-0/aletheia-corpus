/- Reading edition
Develops entrywise norm bounds for matrices over ultrametric fields and adelic components,
including products, scalings and units, and uses them to control denominators,
Frobenius-fixed twisted iterates and separability assembly lemmas.
-/

import P.PureShimura.P.ParabolicReductionForNonSemisimpleElements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
open IsNilpotent (exp)
section
variable {n : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] {r s : ℝ} {A B : SquareMatrix n F}
def centralizerAlgebra (r : ℝ) (A : SquareMatrix n F) : Prop := ∀ i j, ‖A i j‖ ≤ r
theorem centralizerAlgebra.mul (h : centralizerAlgebra r A) (h' : centralizerAlgebra s B) (hr : 0 ≤ r) (hs : 0 ≤ s) : centralizerAlgebra (r * s) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i k) (h' k j) (norm_nonneg _) hr)
theorem centralizerAlgebra.mul_vec_eq_of_cm_fixed_torsion (h : centralizerAlgebra r A) (hr : 0 ≤ r) (v : Vec2 n F) : ‖A *ᵥ v‖ ≤ r * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      fun k _ => (norm_mul _ _).trans_le (mul_le_mul (h i k) (norm_le_pi_norm v k) (norm_nonneg _) hr)
theorem norm_sub_le_max6 (a b : F) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)
theorem centralizerAlgebra.first_joint_of_inputs (h : centralizerAlgebra 1 A) (h' : centralizerAlgebra 1 B) (e : B * A = 1) (v : Vec2 n F) : ‖A *ᵥ v‖ = ‖v‖ :=
  ((h.mul_vec_eq_of_cm_fixed_torsion one_pos.le v).trans_eq (one_mul _)).antisymm (by
    have := h'.mul_vec_eq_of_cm_fixed_torsion one_pos.le (A *ᵥ v)
    rwa [mulVec_mulVec, e, one_mulVec, one_mul] at this)
omit [IsUltrametricDist F] in
theorem centralizerAlgebra.smul (h : centralizerAlgebra r A) (c : F) : centralizerAlgebra (‖c‖ * r) (c • A) := fun i j =>
  (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h i j) (norm_nonneg c))
omit [IsUltrametricDist F] in
theorem exists_pos_entrywiseBounded (A : SquareMatrix n F) : ∃ r, 0 < r ∧ centralizerAlgebra r A := ⟨∑ i, ∑ j, ‖A i j‖ + 1, by positivity, fun i j =>
  ((Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
    (f := fun i => ∑ j, ‖A i j‖) (fun _ _ => by positivity) (Finset.mem_univ i))).trans (le_add_of_nonneg_right one_pos.le)⟩
theorem exists_bound_exp_nilpotent [CharZero F] (h : IsNilpotent A) : ∃ r, 0 ≤ r ∧ ∀ t : F, ‖t‖ ≤ 1 → centralizerAlgebra r (exp (t • A)) := by
  obtain ⟨m, hm⟩ := h
  choose r hrZeroCond hr using fun i : ℕ => exists_pos_entrywiseBounded ((i.factorial : ℚ)⁻¹ • A ^ i)
  have h0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range m) => (hrZeroCond i).le
  refine ⟨_, h0, fun t ht a b => ?_⟩
  rw [IsNilpotent.exp_eq_sum (k := m) (by rw [smul_pow, hm, smul_zero]), Matrix.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun i hi => ?_
  rw [smul_pow, smul_comm]
  exact ((hr i).smul _ a b).trans ((mul_le_of_le_one_left (hrZeroCond i).le ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) ht))).trans
    (Finset.single_le_sum (fun i _ => (hrZeroCond i).le) hi))
end
theorem small (l : ℕ) [Fact l.Prime] (r : ℝ) : ∃ m : ℕ, ‖((l ^ m : ℕ) : ℚ_[l])‖ * r ≤ 1 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt r (Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt : (1 : ℝ) < l)
  refine ⟨m, ?_⟩
  rw [Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow]
  exact inv_mul_le_one_of_le₀ hm.le (by positivity)
section
variable {p n : ℕ}
def localMatrixProj (q : PrimesAwayFromP p) : SquareMatrix n (HasBoundedProjectiveCoords p) →+* SquareMatrix n ℚ_[q.1.1] := (Pi.evalRingHom (fun q : PrimesAwayFromP p => ℚ_[q.1.1]) q).mapMatrix
theorem componentBounded_iff_entrywiseBounded {q : PrimesAwayFromP p} {r : ℝ} {a : SquareMatrix n (HasBoundedProjectiveCoords p)} : densityProperty q r a ↔ centralizerAlgebra r (localMatrixProj q a) := Iff.rfl
theorem matrix_ext_of_local {a b : SquareMatrix n (HasBoundedProjectiveCoords p)} (h : ∀ q, localMatrixProj q a = localMatrixProj q b) : a = b :=
  Matrix.ext fun i j => funext fun q => congrFun (congrFun (h q) i) j
theorem boundedDenominator_of_scaled_entries {N : ℕ} {a a' : SquareMatrix n (HasBoundedProjectiveCoords p)} (h0 : 0 < N) (e : a * a' = 1)
    (h : ∀ q : PrimesAwayFromP p, centralizerAlgebra 1 ((N : ℚ_[q.1.1]) • localMatrixProj q a) ∧ centralizerAlgebra 1 ((N : ℚ_[q.1.1]) • localMatrixProj q a')) : hasDenominatorBound N a :=
  ⟨h0, .of_mul_eq_one _ e, boundedOne_iff_forall_prime.2 fun q => (h q).1, boundedOne_iff_forall_prime.2 fun q => by rw [inv_eq_right_inv e]; exact (h q).2⟩
theorem isAutomorphism_component {Lt : LieLattice2 n} {a : SquareMatrix n (HasBoundedProjectiveCoords p)} (h : Lie.isAutomorphismMatrix Lt a) (q : PrimesAwayFromP p) : Lie.isAutomorphismMatrix Lt (localMatrixProj q a) :=
  ⟨h.1.map _, hasHomogeneousRepresentation_map4 h.2 _⟩
theorem entrywiseBounded_one_natCast_smul {q : PrimesAwayFromP p} {A : SquareMatrix n ℚ_[q.1.1]} (h : centralizerAlgebra 1 A) (N : ℕ) : centralizerAlgebra 1 ((N : ℚ_[q.1.1]) • A) := fun i j =>
  (h.smul _ i j).trans ((mul_one _).trans_le (norm_natCast_le_one5 q N))
variable {D : Datum2} [Fact p.Prime]
theorem pow_mem_auxiliarySet {a : SquareMatrix D.n (HasBoundedProjectiveCoords p)} (h : a ∈ LinearGroup D p) (k : ℕ) : a ^ k ∈ LinearGroup D p :=
  Nat.rec (pow_zero a ▸ K.mem_gen_of_mem_closure K.one_mem6) (fun k ih => pow_succ a k ▸ K.gen_mul_mem ih h) k
theorem bounded_of_mem_levelSet_three {k : SquareMatrix D.n (HasBoundedProjectiveCoords p)} (h3 : 3 < p) (h : k ∈ levelCongruenceSet D p 3) : hasDenominatorBound 1 k :=
  boundedDenominator_of_scaled_entries one_pos (K.gen_mul_inv h3 h.1) fun q => ⟨entrywiseBounded_one_natCast_smul (entry_bound_one_of_mem_levelSet h q).1 1, entrywiseBounded_one_natCast_smul (entry_bound_one_of_mem_levelSet h q).2 1⟩
theorem ExpansionTermIndex.bounded_descent_of_flatness {C : D.ThetaFamilyData} {e : Environment D C p} {P : CoordinateFamily e} {b γ} (h : ExpansionTermIndex P b γ) : P.withinBounds :=
  let ⟨_, _, _, _, _, _, _, a, _⟩ := h.2.1
  a.2.1
end

theorem gamma_components_separable_of_inputs (grp : compatibleLevelsExist) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (red : AdaptedPolynomialBasis) (rat : RationalImageAndCanonicalHeightBound) (mem_ideal_of_weightedHomogeneous : PigeonholeLatticeCollision) : FrobeniusComponentsSemisimple := fun D C g selectionMatrix => by
  obtain ⟨c1, h1, grp⟩ := grp D C g selectionMatrix
  obtain ⟨c2, -, inner_frame_apply_eq_matrix_sum⟩ := inner_frame_apply_eq_matrix_sum D C g selectionMatrix
  obtain ⟨finiteness_branch_of_auxiliary_results, -, red⟩ := red D C g selectionMatrix
  obtain ⟨slotLabels, -, rat⟩ := rat D C g selectionMatrix
  obtain ⟨widthFactor, -, mem_ideal_of_weightedHomogeneous⟩ := mem_ideal_of_weightedHomogeneous D C g selectionMatrix
  refine ⟨c1 + c2 + finiteness_branch_of_auxiliary_results + slotLabels + widthFactor + 3, by omega, fun p _ e eg hc P b γ bs q => by_contra fun exists_bezout_on_zero_locus => ?_⟩
  obtain ⟨-, sub, -, -, tau⟩ := grp p e eg (by omega)
  replace inner_frame_apply_eq_matrix_sum := fun a h => isAutomorphism_component ((inner_frame_apply_eq_matrix_sum p e eg (by omega)).2 a h).1 q
  have hStep16 : 3 < p := by omega
  have hBaseSpec8 := bs.2.2.2.1
  have u : (killingMatrix2 D.L ℚ).det ≠ 0 := L.killing_det_ne_zero D.mem
  obtain ⟨s, z, h, hFirstCond, hSum, hCoordGrading, e1, hChartCond, hStepCond, hCubic, hEstimate, -⟩ := exists_jacobson_morozov_decomposition u (inner_frame_apply_eq_matrix_sum γ hBaseSpec8.1)
  obtain ⟨τ, hTauMem, hTauCond, hTauAux⟩ := tau q h hFirstCond
  obtain ⟨hTauData, hRateAux⟩ := K.gen_mul_inv_and_inv_mem hStep16 (sub hTauMem)
  have hTauPowMulInvPow : ∀ j : ℕ, τ ^ j * τ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute τ τ⁻¹ from hTauData.trans (mul_eq_one_comm.1 hTauData).symm).mul_pow, hTauData, one_pow]
  have hGammaPowMulInvPow : ∀ j : ℕ, γ ^ j * γ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute γ γ⁻¹ from (K.gen_mul_inv hStep16 hBaseSpec8.1).trans (K.gen_inv_mul hStep16 hBaseSpec8.1).symm).mul_pow, K.gen_mul_inv hStep16 hBaseSpec8.1, one_pow]
  obtain ⟨l, hLNeZero, l1, hTauEigenvector⟩ : ∃ l : ℚ_[q.1.1], l ≠ 0 ∧ ‖l‖ < 1 ∧ localMatrixProj q τ *ᵥ z = l • z := by
    have h0 : (q.1.1 : ℚ_[q.1.1]) ≠ 0 := Nat.cast_ne_zero.2 q.1.2.ne_zero
    exact ⟨_, zpow_ne_zero _ h0, (norm_zpow _ _).trans_lt (zpow_lt_one₀ (norm_pos_iff.2 h0) Padic.norm_p_lt_one (by omega)),
      hTauAux z 2 (by exact_mod_cast hSum)⟩
  have hTauPowEigenvector : ∀ j : ℕ, localMatrixProj q (τ ^ j) *ᵥ z = l ^ j • z := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, map_mul, ← mulVec_mulVec, hTauEigenvector, mulVec_smul, ih, smul_smul, pow_succ']
  have hTauCommute : Commute (localMatrixProj q τ) s := matrix_eq_of_eq_on_eigenvectors hFirstCond fun i x a => by
    have : ad D.L _ h *ᵥ s *ᵥ x = (i : ℚ_[q.1.1]) • s *ᵥ x := by rw [mulVec_mulVec, ← hChartCond.eq, ← mulVec_mulVec, a, mulVec_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, show localMatrixProj q τ *ᵥ x = _ from hTauAux x i a, show localMatrixProj q τ *ᵥ s *ᵥ x = _ from hTauAux _ i this,
      mulVec_smul]
  have hExpMulExp : ∀ t t' : ℚ_[q.1.1], exp (t • ad D.L _ z) * exp (t' • ad D.L _ z) = exp ((t + t') • ad D.L _ z) := fun t t' => by
    rw [add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl _).smul_left t).smul_right t') (hCoordGrading.smul t) (hCoordGrading.smul t')]
  have hGammaPowDecomp : ∀ k : ℕ, localMatrixProj q (γ ^ k) = s ^ k * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) := fun k => by
    rw [map_pow, e1, (FiniteGrowthAlgebra.evalSup.commute_exp hStepCond).mul_pow]
    congr 1
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, ← hExpMulExp, one_smul]
  have hConjugateGammaPow : ∀ j k : ℕ, localMatrixProj q (τ ^ j * γ ^ k * τ⁻¹ ^ j) = localMatrixProj q (γ ^ k) * exp ((k * l ^ j - k) • ad D.L _ z) := fun j k => by
    have : localMatrixProj q (τ ^ j) * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) = exp ((k * l ^ j) • ad D.L _ z) * localMatrixProj q (τ ^ j) :=
      UnipotentWeightBounds.mul_exp_eq_exp_mul_of_intertwines (by rw [Matrix.mul_smul, (inner_frame_apply_eq_matrix_sum _ (pow_mem_auxiliarySet (sub hTauMem) j)).2, hTauPowEigenvector, L.ad_smul, mul_smul, Matrix.smul_mul (k : ℚ_[q.1.1])])
        (hCoordGrading.smul _) (hCoordGrading.smul _)
    rw [map_mul, map_mul, hGammaPowDecomp, ← Matrix.mul_assoc, show localMatrixProj q (τ ^ j) * s ^ k = s ^ k * localMatrixProj q (τ ^ j) from
      map_pow (localMatrixProj q) τ j ▸ (hTauCommute.pow_pow j k).eq, Matrix.mul_assoc (s ^ k), this, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, hTauPowMulInvPow,
      map_one, Matrix.mul_one, Matrix.mul_assoc, hExpMulExp, add_sub_cancel]
  obtain ⟨r, hrZeroCond, hr⟩ := exists_bound_exp_nilpotent hCoordGrading
  obtain ⟨m, hm⟩ := small q.1.1 r
  have down2 : ∀ j k : ℕ, hasDenominatorBound (q.1.1 ^ m) (τ ^ j * γ ^ k * τ⁻¹ ^ j) := fun j k => by
    have e2 : τ ^ j * γ ^ k * τ⁻¹ ^ j * (τ ^ j * γ⁻¹ ^ k * τ⁻¹ ^ j) = 1 :=
      (map_mul (powAct (hTauPowMulInvPow j) (mul_eq_one_comm.1 (hTauPowMulInvPow j))) _ _).symm.trans (by rw [hGammaPowMulInvPow, map_one])
    refine boundedDenominator_of_scaled_entries (pow_pos q.1.2.pos m) e2 fun q' => ?_
    have hLeftPow := componentBounded_iff_entrywiseBounded.1 ((entry_bound_one_of_mem_levelSet hBaseSpec8 q').1.pow k)
    have hRightPow := componentBounded_iff_entrywiseBounded.1 ((entry_bound_one_of_mem_levelSet hBaseSpec8 q').2.pow k)
    by_cases a : q' = q
    · subst a
      have t1 : ‖(k * l ^ j - k : ℚ_[q'.1.1])‖ ≤ 1 := (norm_sub_le_max6 _ _).trans (max_le
        ((norm_mul _ _).trans_le (mul_le_one₀ (norm_natCast_le_one5 _ k) (norm_nonneg _) ((norm_pow _ _).trans_le
          (pow_le_one₀ (norm_nonneg _) l1.le)))) (norm_natCast_le_one5 _ k))
      have hMappedEq := congrArg (localMatrixProj q') e2
      rw [map_mul, map_one, hConjugateGammaPow] at hMappedEq
      rw [hConjugateGammaPow, ← left_inv_eq_right_inv (b := exp (-(k * l ^ j - k) • ad D.L _ z) * localMatrixProj q' (γ⁻¹ ^ k)) (by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (localMatrixProj q' _), ← map_mul, mul_eq_one_comm.1 (hGammaPowMulInvPow k), map_one, Matrix.one_mul, hExpMulExp,
          neg_add_cancel, zero_smul, IsNilpotent.exp_zero]) hMappedEq]
      exact ⟨fun a b => ((hLeftPow.mul (hr _ t1) one_pos.le hrZeroCond).smul _ a b).trans (by rwa [one_mul]),
        fun a b => (((hr _ ((norm_neg _).trans_le t1)).mul hRightPow hrZeroCond one_pos.le).smul _ a b).trans (by rwa [mul_one])⟩
    · have t1 : localMatrixProj q' τ = 1 := hTauCond q' a
      have t2 : localMatrixProj q' τ⁻¹ = 1 := by rw [← Matrix.one_mul (localMatrixProj q' _), ← t1, ← map_mul, hTauData, map_one, t1]
      simp only [map_mul, map_pow (localMatrixProj q') τ, map_pow (localMatrixProj q') τ⁻¹, t1, t2, one_pow, Matrix.one_mul, Matrix.mul_one]
      exact ⟨entrywiseBounded_one_natCast_smul hLeftPow _, entrywiseBounded_one_natCast_smul hRightPow _⟩
  obtain ⟨B, mem_ideal_of_weightedHomogeneous⟩ := mem_ideal_of_weightedHomogeneous p e eg (by omega) (q.1.1 ^ m) 3 1
  obtain ⟨i, -, j, -, ne, κ, hKappaMem5, hKappaLeft, hKappaRight2, -⟩ := mem_ideal_of_weightedHomogeneous γ 1 ℕ (Finset.range (B + 1)) (fun _ => P) (fun j => τ⁻¹ ^ j)
    ⟨three_pos, dvd_rfl, K.finiteness_branch_of_auxiliary_results hStep16⟩ (by simp) (K.mem_gen_of_mem_closure K.one_mem6) fun i _ => ⟨(rat p e eg (by omega) P b γ bs).1,
      by rw [mulRight_one]; exact ((red p e eg (by omega)).1 P bs.bounded_descent_of_flatness).1, pow_mem_auxiliarySet hRateAux i, fun k => by rw [inv_eq_left_inv (hTauPowMulInvPow i)]; exact down2 i k,
      by rw [inv_eq_left_inv (hTauPowMulInvPow i), Matrix.mul_one, hTauPowMulInvPow]; exact bounded_of_mem_levelSet_three hStep16 K.one_mem_levelSet⟩
  have f := congrArg (fun x => ‖localMatrixProj q (τ ^ i) *ᵥ x‖) (mulVec_eq_self_of_commute_ad u (inner_frame_apply_eq_matrix_sum _ (sub hKappaLeft)) (hEstimate _ (Commute.map hKappaRight2 (localMatrixProj q))))
  simp only [inv_eq_left_inv (hTauPowMulInvPow j)] at f
  rw [mulVec_mulVec, ← map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hTauPowMulInvPow, Matrix.one_mul, map_mul, ← mulVec_mulVec,
    centralizerAlgebra.first_joint_of_inputs (componentBounded_iff_entrywiseBounded.1 (entry_bound_one_of_mem_levelSet hKappaMem5 q).1) (componentBounded_iff_entrywiseBounded.1 (entry_bound_one_of_mem_levelSet hKappaMem5 q).2) (by rw [← map_mul, K.gen_inv_mul hStep16 hKappaMem5.1, map_one]), hTauPowEigenvector, hTauPowEigenvector, norm_smul,
    norm_smul, norm_pow, norm_pow] at f
  exact ne (pow_right_injective₀ (norm_pos_iff.2 hLNeZero) l1.ne (mul_right_cancel₀ (norm_ne_zero_iff.2 (mt hCubic exists_bezout_on_zero_locus)) f)).symm

section
variable {p : ℕ} {e : Loc p} {b h : SquareMatrix e.s.N e.K}
theorem map_pow_of_sigma_fixed (σb : b.map e.σ = b) (N : ℕ) : (b ^ N).map e.σ = b ^ N := (map_pow e.σ.mapMatrix b N).trans (congrArg (· ^ N) σb)
theorem map_inv_of_sigma_fixed (u : IsUnit b) (σb : b.map e.σ = b) : b⁻¹.map e.σ = b⁻¹ := (map_inv' u e.σ.toRingHom).trans (congrArg _ σb)
theorem twistedIterate_eq_pow_mul (σb : b.map e.σ = b) (hSlot2 : h.map e.σ = h) (N : ℕ) : e.iteratedTwist b N h = b ^ N * h := by
  induction N with
  | zero => rw [pow_zero, Matrix.one_mul]; rfl
  | succ N ih => rw [Loc.iteratedTwist, ih, Matrix.map_mul, map_pow_of_sigma_fixed σb, hSlot2, pow_succ', Matrix.mul_assoc]
theorem Loc.sameIntegralCoset.left {h'} (x : e.sameIntegralCoset h h') (g) : e.sameIntegralCoset (g * h) (g * h') := let ⟨k, a, b⟩ := x
  ⟨k, a, by rw [b, Matrix.mul_assoc]⟩
theorem exists_sizeAtMost [hp : Fact p.Prime] (h : SquareMatrix e.s.N e.K) : ∃ N, e.SizeAtMost2 N h := by
  obtain ⟨N, hN⟩ := exists_valuation_pow_bound (p := p) e.v.ν (e.C h)
  refine ⟨N, fun i j => (e.hMemIff14 _).2 (show e.v.ν ((p : ℂ) ^ N * e.C h i j) ≤ 1 from ?_)⟩
  rw [map_mul, map_pow, e.v.hp.2, inv_pow]
  exact inv_mul_le_one_of_le₀ (hN i j) (by positivity)
end
theorem commute_inv_of_isUnit {n : ℕ} {R : Type} [CommRing R] {g x : SquareMatrix n R} (u : IsUnit g) (h : Commute g x) : Commute g⁻¹ x := by
  obtain ⟨g, rfl⟩ := u
  rw [← Matrix.coe_units_inv]
  exact h.units_inv_left

theorem frobenius_twist_separable_of_inputs (para : infiniteCosetsOfNonSemisimple) (hBaseFact : HasModel2) (grp : compatibleLevelsExist) (red : AdaptedPolynomialBasis) (formRelation_main_properties : tubeRelationProperties) (galoisConjugation_of_inputs : galoisConjugationProperties) (rat : RationalImageAndCanonicalHeightBound) (mem_ideal_of_weightedHomogeneous : PigeonholeBound) : FrobeniusTwistSemisimple :=
    fun D C g selectionMatrix => by
  obtain ⟨c0, -, para⟩ := para g.toTaggedSlotIndex
  obtain ⟨c1, -, grp⟩ := grp D C g selectionMatrix
  obtain ⟨c2, -, red⟩ := red D C g selectionMatrix
  obtain ⟨finiteness_branch_of_auxiliary_results, -, formRelation_main_properties⟩ := formRelation_main_properties D C g selectionMatrix
  obtain ⟨slotLabels, -, galoisConjugation_of_inputs⟩ := galoisConjugation_of_inputs D C g selectionMatrix
  obtain ⟨widthFactor, -, rat⟩ := rat D C g selectionMatrix
  obtain ⟨translateBound, -, mem_ideal_of_weightedHomogeneous⟩ := mem_ideal_of_weightedHomogeneous D C g selectionMatrix
  obtain ⟨boxBound, -, hBaseFact⟩ := hBaseFact D C g selectionMatrix
  refine ⟨c0 + c1 + c2 + finiteness_branch_of_auxiliary_results + slotLabels + widthFactor + translateBound + boxBound + 3, by omega, fun p _ e eg hc P b γ bs => ?_⟩
  obtain ⟨gp, sub, down2, -⟩ := grp p e eg (by omega)
  have gi := gp _ (.inl (.inr rfl))
  obtain ⟨-, r2, -⟩ := red p e eg (by omega)
  obtain ⟨n1, hRelationAux⟩ := formRelation_main_properties p e eg (by omega)
  obtain ⟨Y, hBaseFact⟩ := hBaseFact p e eg (by omega)
  replace rat := (rat p e eg (by omega) P b γ bs).2.1
  replace galoisConjugation_of_inputs := galoisConjugation_of_inputs p e eg (by omega) 1
  rw [pow_one, pow_one] at galoisConjugation_of_inputs
  obtain ⟨-, ⟨h₀, -, -, -, m0⟩, σb, hBaseSpec8, powAct, wn⟩ := bs
  have hStep16 : 3 < p := by omega
  have σ := e.hH.1
  have hγ := mem_good_of_mem_levelSet (e := e) hBaseSpec8
  have hRelationSymm : ∀ {P Q : CoordinateFamily e}, FormAlgebra P Q → FormAlgebra Q P := fun a => (n1 _ _ a).1
  have tr : ∀ {P Q T : CoordinateFamily e}, FormAlgebra P Q → FormAlgebra Q T → FormAlgebra P T := fun a b => (n1 _ _ a).2.1 _ (.inl b)
  have hk : ∀ {P Q : CoordinateFamily e} {η}, η ∈ e.hImageMem4 → FormAlgebra P Q → FormAlgebra (P.rightMulA η) (Q.rightMulA η) := fun m a => (n1 _ _ a).2.2.1 _ m
  have fr : ∀ {P Q : CoordinateFamily e} g, FormAlgebra P Q → FormAlgebra (P.survives g) (Q.survives g) := fun g a => (n1 _ _ a).2.2.2.1 g
  suffices ∀ η j, HasLocalProductExpansion P η j → η * γ = γ * η → ∀ x, x = b ∨ x = j → tripleNormLimit x from
    ⟨this 1 1 ⟨gi.1, one_mem _, by rw [mulRight_one, mulLeft_one2]; exact (hRelationAux _ _ _ m0).1⟩ (by simp) b (.inl rfl),
      fun η j pp => this η j pp.1 pp.2.1 j (.inr rfl)⟩
  intro η j s k x hx
  obtain ⟨hRatCond, hRatAux, hJCommuteB, -⟩ := (rat η j s).2 k
  have hCommuteX : ∀ g, Commute g b → Commute g j → Commute g x := fun g a a' => hx.elim (· ▸ a) (· ▸ a')
  have hBCommuteX := hCommuteX b (.refl b) hJCommuteB.symm
  by_contra exists_bezout_on_zero_locus
  obtain ⟨h, hh⟩ := para p e.toLoc (congrArg DominatesLogIterates.toTaggedSlotIndex eg) (by omega) x b j (hx.elim (· ▸ (mem_full_and_reduction_of_factorization wn).1) (· ▸ s.2.1))
    (hx.elim (· ▸ σb) (· ▸ hRatAux)) σb hRatAux hBCommuteX (hCommuteX j hJCommuteB (.refl j)) (mem_full_and_reduction_of_factorization wn).2 hRatCond exists_bezout_on_zero_locus
  choose N hN using fun i => exists_sizeAtMost (h₀⁻¹ * h i)
  choose Q y using fun i => hBaseFact.ex (N i) P h₀ b (h i) m0 (hh i).2.1 (hN i)
  choose h' hqMem3 s1 using fun i => hBaseFact.mk' _ _ _ _ _ _ m0 (y i)
  choose Q' countable_algebraicClosure_rat using fun i => (hqMem3 i).2.elim fun _ a => a.elim fun _ a => (galoisConjugation_of_inputs (Q i)).1 _ _ _ a.1
  have fx : ∀ i, FormAlgebra (Q' i) ((Q i).rightMulA γ) := fun i => hBaseFact.uniq _ _ _ _ _ _ _ (hBaseFact.powAct _ _ _ _ _ _ (y i) powAct (countable_algebraicClosure_rat i))
    (hBaseFact.hk _ _ _ _ γ hγ (y i)) (hk hγ (hRelationAux _ _ _ m0).1) ⟨1, one_mem _, by rw [(hh i).1, Matrix.mul_one]⟩
  have st : ∀ i, FormAlgebra ((Q i).rightMulA η) ((Q i).survives j) := fun i => hBaseFact.uniq _ _ _ _ _ _ _ (hBaseFact.hk _ _ _ _ η s.1 (y i))
    (hBaseFact.fr _ _ _ _ j s.2.1 (y i)) s.2.2 (hh i).2.2.1
  have hQGamma : ∀ i, slashAction2 (Q i) γ := fun i => by
    obtain ⟨_, _, _, _, -, -, -, y', u, u', E, m, l, q⟩ := countable_algebraicClosure_rat i
    exact ⟨hBaseSpec8.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 ((r2 _ _).2 (fx i).1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  obtain ⟨M, hM⟩ := (down2 η (sub s.1)).1
  obtain ⟨i, -, i', -, ne, κ, -, hKappaMem5, hKappaLeft2, hKappaRight, hProductBound⟩ := mem_ideal_of_weightedHomogeneous p e eg (by omega) 3 M γ η ℕ (Finset.range ((3 * M * p) ^ translateBound + 1)) Q
    (fun _ => 1) ⟨three_pos, dvd_rfl, K.finiteness_branch_of_auxiliary_results hStep16⟩ (by simp) (sub s.1) fun i _ => ⟨hQGamma i, ((r2 _ _).2 ((st i).1.eventual_base_mem (Q i).E)).1,
      sub gi.1, by rw [inv_one, Matrix.one_mul, Matrix.mul_one]; exact bounded_of_mem_levelSet_three hStep16 hBaseSpec8,
      by rwa [inv_one, Matrix.one_mul, Matrix.mul_one]⟩
  generalize 1 * κ * (1 : SquareMatrix D.n (HasBoundedProjectiveCoords p))⁻¹ = κ at hKappaMem5 hKappaLeft2 hKappaRight hProductBound
  have ex : ∀ a ∈ e.hImageMem4, IntegralChangeOfBasis ((Q i).rightMulA a) (Q i') → ∃! g, g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ ∧ FormAlgebra ((Q i).rightMulA a) ((Q i').survives g) := fun a m r =>
    let ⟨_, m', _⟩ := (hRelationAux _ _ _ (hqMem3 i)).2.2.1 a m
    ((hRelationAux _ _ _ m').2.2.2.2.1 _ _ _ (hqMem3 i')).2 r
  obtain ⟨g, ⟨g1, g2⟩, hGRelation⟩ := ex κ hKappaMem5 hProductBound
  obtain ⟨h3, hKappaMem, hKappaRelation⟩ := (hRelationAux _ _ _ (hqMem3 i)).2.2.1 κ hKappaMem5
  obtain ⟨e1, hGCommuteJ⟩ := ((hRelationAux _ _ _ hKappaMem).2.2.2.2.1 _ _ _ ((hRelationAux _ _ _ (hqMem3 i')).2.2.2.1 g g1)).1 g2
  have hGFixed : g.map e.σ = g := by
    have a := (((galoisConjugation_of_inputs _).2 _ (((galoisConjugation_of_inputs _).2 _ (countable_algebraicClosure_rat i)).2.1 κ hKappaMem5)).1 _ _ (((galoisConjugation_of_inputs _).2 _ (countable_algebraicClosure_rat i')).2.2.1 g)).2.2 g2
    have a' := hk (gi.2 _ hγ).2.1 (tr (tr (hRelationSymm (hk hKappaMem5 (fx i))) a) (fr _ (fx i')))
    rw [mulRight_mulRight, mulRight_mulRight, ← Matrix.mul_assoc, ← hKappaLeft2, Matrix.mul_assoc, K.gen_mul_inv hStep16 hBaseSpec8.1, Matrix.mul_one,
      show (((Q i').rightMulA γ).survives _).rightMulA γ⁻¹ = (((Q i').rightMulA γ).rightMulA γ⁻¹).survives _ from rfl, mulRight_mulRight, K.gen_mul_inv hStep16 hBaseSpec8.1, mulRight_one] at a'
    exact hGRelation _ ⟨map_mem_group2 two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) g1, a'⟩
  have gj : Commute g j := by
    have a := tr (hk s.1 g2) (fr g (st i'))
    have a' := tr (hk hKappaMem5 (st i)) (fr j g2)
    rw [mulRight_mulRight, mulLeft_mulLeft] at a a'
    rw [← hKappaRight] at a'
    exact (ex _ ((gi.2 _ hKappaMem5).2.2 _ s.1) (a.1.eventual_base_mem (Q i').E)).unique ⟨mul_mem g1 s.2.1, a⟩ ⟨mul_mem s.2.1 g1, a'⟩
  have hGCommuteX := hCommuteX g (((congrArg (· * g) e1).trans (by rw [hGFixed, Matrix.mul_assoc, (inv_mem_and_mul_inv σ g1).2.2, Matrix.mul_one])).symm) gj
  have bN := fun N => pow_mem (mem_full_and_reduction_of_factorization wn).1 N
  have hInvPowRelation := ((((s1 i).trans hKappaRelation).trans hGCommuteJ).trans ((s1 i').symm.left g)).left (b ^ N i)⁻¹
  rw [twistedIterate_eq_pow_mul σb (hh i).1, twistedIterate_eq_pow_mul σb (hh i').1, ← Matrix.mul_assoc, (inv_mem_and_mul_inv σ (bN _)).2.2, Matrix.one_mul, ← Matrix.mul_assoc g,
    ← Matrix.mul_assoc] at hInvPowRelation
  have t1 := mul_mem (inv_mem_and_mul_inv σ (bN (N i))).1 (mul_mem g1 (bN (N i')))
  have t2 : ((b ^ N i)⁻¹ * (g * b ^ N i')).map e.σ = (b ^ N i)⁻¹ * (g * b ^ N i') := by
    rw [Matrix.map_mul, Matrix.map_mul, hGFixed, map_pow_of_sigma_fixed σb, map_inv_of_sigma_fixed (isUnit_of_mem_group σ (bN _)) (map_pow_of_sigma_fixed σb _)]
  have hMulCommute := (commute_inv_of_isUnit (isUnit_of_mem_group σ (bN (N i))) (hBCommuteX.pow_left _)).mul_left (hGCommuteX.mul_left (hBCommuteX.pow_left (N i')))
  rcases ne.lt_or_gt with lt | lt
  · exact (hh i).2.2.2 i' lt _ t1 t2 hMulCommute hInvPowRelation
  · have := (hInvPowRelation.left ((b ^ N i)⁻¹ * (g * b ^ N i'))⁻¹).symm
    rw [← Matrix.mul_assoc, (inv_mem_and_mul_inv σ t1).2.2, Matrix.one_mul] at this
    exact (hh i').2.2.2 i lt _ (inv_mem_and_mul_inv σ t1).1 (map_inv_of_sigma_fixed (isUnit_of_mem_group σ t1) t2) (commute_inv_of_isUnit (isUnit_of_mem_group σ t1) hMulCommute) this

end PureShimura2.LatticeModel
