/- Reading edition
Bounds norms of powers and ℓ-adic exponentials of nilpotent matrices and uses density of
congruence images to produce a cocharacter-like element acting by ℓ-power scalars on
weight spaces.
-/

import P.PureShimura.P.PadicStabilizerIndexCounting

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix PureShimura2.L PureShimura2.GeometricPointStabilizers PureShimura2.E PureShimura2.E.Estimates31 PureShimura2.Top.U Module PureShimura2.LinearGroup IsUltrametricDist Filter Topology
open PureShimura2.E.TorsionApproximation hiding ad_map_ringHom mapMatrix_mulVec
open scoped PureShimura2.E.TorsionApproximation Nat
open W (AdmissibleExtension reindexRat isIrreducibleDatum)
open Transfer4 (Lower2)
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {g g' A : SquareMatrix n ℚ_[l]} {η : ℝ}
theorem norm_mul_sub_one_lt (e : η ≤ 1) (a : ‖g - 1‖ < η) (b : ‖g' - 1‖ < η) : ‖g * g' - 1‖ < η := by
  rw [show g * g' - 1 = g * (g' - 1) + (g - 1) by noncomm_ring]
  exact (norm_add_le_max _ _).trans_lt (max_lt ((norm_mul_le_of_norm_le_one (exists_inverse_norm_le_one (a.trans_le e)).choose_spec.2.1 _).trans_lt b) a)
theorem exists_inverse_near_one (e : η ≤ 1) (a : ‖g - 1‖ < η) : ∃ g', g * g' = 1 ∧ ‖g‖ ≤ 1 ∧ ‖g'‖ ≤ 1 ∧ ‖g' - 1‖ < η := by
  obtain ⟨g', i, b, c⟩ := exists_inverse_norm_le_one (a.trans_le e)
  refine ⟨g', i, b, c, ?_⟩
  rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
  exact (hProd5 c _).trans_lt a
theorem padicCast_inv_eq {β : SquareMatrix n ℚ} (d : β.det ≠ 0) (i : ratMatrixCastHom ℚ_[l] β * g = 1) : ratMatrixCastHom ℚ_[l] β⁻¹ = g := by
  rw [← mul_one (ratMatrixCastHom _ β⁻¹), ← i, ← mul_assoc, ← map_mul, nonsing_inv_mul _ d.isUnit, map_one, one_mul]
theorem norm_pow_le2 {R : ℝ} (h : ‖g‖ ≤ R) (k : ℕ) : ‖g ^ k‖ ≤ R ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact quintic_arith_bound
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih h (norm_nonneg _) ((norm_nonneg _).trans ih))
abbrev ExponentVector (A : SquareMatrix n ℚ_[l]) (s : ℚ_[l]) : SquareMatrix n ℚ_[l] := IsNilpotent.exp (s • A)
theorem ex_add (h : IsNilpotent A) (s t : ℚ_[l]) : ExponentVector A s * ExponentVector A t = ExponentVector A (s + t) := by
  rw [ExponentVector, ExponentVector, ExponentVector, add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t) (h.smul s) (h.smul t)]
theorem ex_zero : ExponentVector A 0 = 1 := by rw [ExponentVector, zero_smul, IsNilpotent.exp_zero]
theorem exp_spec (h : IsNilpotent A) : (∀ s v, A *ᵥ v = 0 → ExponentVector A s *ᵥ v = v) ∧ ∃ c : ℕ,
    (∀ s, ‖s‖ ≤ ‖(l : ℚ_[l])‖ ^ c → ‖ExponentVector A s - 1‖ < 1) ∧ ∀ (B : ℕ) s, ‖s‖ ≤ l ^ B → ‖ExponentVector A s‖ ≤ l ^ (c * (B + 1)) := by
  obtain ⟨N, z⟩ := h
  have e : ∀ s, ExponentVector A s = ∑ i ∈ Finset.range (N + 1), s ^ i • (i ! : ℚ)⁻¹ • A ^ i := fun s => by
    rw [ExponentVector, IsNilpotent.exp_eq_sum (k := N + 1) (by rw [smul_pow, pow_succ A, z, zero_mul, smul_zero])]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_pow, smul_comm]
  have hContinuous : Continuous (ExponentVector A) := by
    rw [show ExponentVector A = _ from funext e]
    exact continuous_finset_sum _ fun i _ => (continuous_pow i).smul continuous_const
  obtain ⟨r, hRadiusPos, b⟩ := Metric.continuousAt_iff.1 (hContinuous.continuousAt (x := 0)) 1 one_pos
  obtain ⟨c, hc⟩ := eventually_atTop.1 (eventually_norm_pow_mul_lt (l := l) 1 hRadiusPos)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ i ∈ Finset.range (N + 1), ‖(i ! : ℚ)⁻¹ • A ^ i‖) (LAdicBoundedSubgroup.one_lt_prime_real2 (l := l))
  have l1 := (LAdicBoundedSubgroup.one_lt_prime_real2 (l := l)).le
  refine ⟨fun s v q => ?_, c + k + N, fun s q => ?_, fun B s q => ?_⟩
  · rw [e, Finset.sum_range_succ', add_mulVec, sum_mulVec, Finset.sum_eq_zero fun i _ => by
      rw [pow_succ A, ← smul_mul_assoc, ← smul_mul_assoc, ← mulVec_mulVec, q, mulVec_zero]]
    simp
  · rw [← ex_zero (A := A), ← dist_eq_norm]
    exact b ((dist_zero_right s).trans_lt (q.trans_lt ((mul_one _).symm.trans_lt (hc _ (by omega)))))
  · rw [e]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i u => (norm_smul_le _ _).trans ((mul_le_mul
      ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) q i)) ((Finset.single_le_sum (f := fun i => ‖(i ! : ℚ)⁻¹ • A ^ i‖)
        (fun _ _ => norm_nonneg _) u).trans hk.le) (norm_nonneg _) (by positivity)).trans ?_)
    rw [← pow_mul, ← pow_add]
    have := Finset.mem_range.1 u
    exact pow_le_pow_right₀ l1 (by nlinarith [Nat.mul_le_mul_left B (Nat.le_of_lt_succ this)])
theorem exists_bounded_coeffs_det_ne_zero (B c : ℕ) {s : ℚ_[l]} (h : ‖s‖ ≤ l ^ B) : ∃ i ∈ Finset.range (l ^ (B + c)), ‖(i : ℚ_[l]) / l ^ B - s‖ ≤ ‖(l : ℚ_[l])‖ ^ c := by
  have p := pow_pos (hrZeroCond (l := l)) B
  let x : ℤ_[l] := ⟨l ^ B * s, by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]; exact inv_mul_le_one_of_le₀ h (by positivity)⟩
  refine ⟨x.appr (B + c), Finset.mem_range.2 (PadicInt.appr_lt x _), ?_⟩
  have := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (PadicInt.appr_spec (B + c) x)
  rw [rho2, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast, pow_add, norm_sub_rev] at this
  rw [div_sub' (pow_ne_zero B relativeMass), norm_div, norm_pow, div_le_iff₀' p]
  exact this
variable {D₀ D : Datum2} {M : ℕ} {ε : SquareMatrix D.n ℚ_[l]}
theorem exists_mem_near_closure {g} (h : g ∈ (modular_uniform_below_budget l D M).topologicalClosure) {O : Set (SquareMatrix D.n ℚ_[l])} (o : O ∈ 𝓝 g) : ∃ α ∈ UniformResiduesBelowDepth D l M, ratMatrixCastHom ℚ_[l] α ∈ O :=
  let ⟨_, a, α, b, c⟩ := mem_closure_iff_nhds.1 h O o
  ⟨α, b, c ▸ a⟩
theorem closed_iff_common_zero_locus {g} (h : ∀ η > 0, ∃ α ∈ UniformResiduesBelowDepth D l M, FormAlgebra η (toPadicSquareMatrix α) g) : g ∈ (modular_uniform_below_budget l D M).topologicalClosure :=
  Metric.mem_closure_iff.2 fun η e => let ⟨α, m, d⟩ := h η e
    ⟨_, ⟨α, m, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact (norm_lt_iff_entries e).2 d⟩
theorem exists_cocharacter_in_closure (rowSchedule : scaleFactor5.RationalProjection2.spanCondition) (gatherAt : Siegel2.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) (hNormHeight2 : SourceSlot D) (M0 : 0 < M) (c : M.Coprime l) {h : Vec2 D.n ℚ_[l]}
    (t : integerAdjointEigenspaceSum D.L h = ⊤) : ∃ lam ∈ (modular_uniform_below_budget l D M).topologicalClosure, ∃ scaleFactor19 e, 0 < e ∧ lam * scaleFactor19 = 1 ∧
      ∀ i, ∀ v ∈ wt D.L h i, lam *ᵥ v = ((l : ℚ_[l]) ^ e) ^ i • v := by
  obtain ⟨η, e, H⟩ := LevelThreeApproximation.exists_finite_valuation_conditions D l (D.level2 (3 * M)) (TorsionApproximation.roundedWeight_le_scaled (dvd_mul_right 3 M)) (ad_mem_span_congruence_sub_one rowSchedule hNormHeight2 (by positivity) (dvd_mul_right 3 M))
  have e' := lt_min e one_pos
  have n1 : ∀ g, Lie.isAutomorphismMatrix D.L g → ‖g - 1‖ < min η 1 → g ∈ (modular_uniform_below_budget l D M).topologicalClosure := fun g a d => closed_iff_common_zero_locus fun η' p =>
    let ⟨γ, m, d'⟩ := H g a ((norm_lt_iff_entries e).1 (d.trans_le (min_le_left _ _))) η' p
    ⟨_, intCast_mem_residues_of_congruence LAdicBoundedSubgroup.integerLogHeight (TorsionApproximation.roundedWeight_le_scaled (dvd_mul_left M 3) m), d'⟩
  have hRightInverseInClosure : ∀ g, Lie.isAutomorphismMatrix D.L g → FormAlgebra (min η 1) g 1 → ∃ g' ∈ (modular_uniform_below_budget l D M).topologicalClosure, g * g' = 1 := fun g a d =>
    let ⟨g', i, _, _, d'⟩ := exists_inverse_near_one (min_le_right _ _) ((norm_lt_iff_entries e').2 d)
    ⟨g', n1 g' ⟨.of_mul_eq_one _ (mul_eq_one_comm.1 i), harm.inv2 a.2 i⟩ d', i⟩
  obtain ⟨a, sp, ha⟩ := reg2 (K := ℚ_[l]) D.mem h
  obtain ⟨s, as, hs⟩ := exists_aut_scaling_eigenspaces t (relativeMass (l := l))
  obtain ⟨s', -, hs'⟩ := exists_aut_scaling_eigenspaces t (inv_ne_zero (relativeMass (l := l)))
  have i : s * s' = 1 := matrix_ext_of_eigenspaces_top t fun k w m => by
    rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ relativeMass, _root_.one_zpow, one_smul,
      one_mulVec]
  obtain ⟨τ, m, j, v, w, hTauCondition, -, hVCondition, hWCondition, hVBound, hWBound, e1, -⟩ := of_basis_and_gram_bounds gatherAt routing_lower_bound D l M s a M0 c ⟨.of_mul_eq_one _ i, as⟩ sp (fun b hb =>
    ⟨by obtain ⟨k, hk⟩ := (ha b hb).1; rw [hs 0 b (mem_eigen_zero_of_pow_mulVec_zero t k hk), zpow_zero, one_smul], (ha b hb).2⟩) _ e'
  obtain ⟨v', hVLift, hVLiftProperty⟩ := hRightInverseInClosure v hVCondition hVBound
  obtain ⟨w', hWLift, hWLiftProperty⟩ := hRightInverseInClosure w hWCondition hWBound
  have := mul_mem hVLift (mul_mem (mul_mem (show toPadicSquareMatrix τ ∈ (modular_uniform_below_budget l D M).topologicalClosure from subset_closure ⟨τ, m, rfl⟩)
    (n1 v hVCondition ((norm_lt_iff_entries e').2 hVBound))) hWLift)
  rw [e1, mul_assoc _ w, hWLiftProperty, mul_one, ← mul_assoc, mul_eq_one_comm.1 hVLiftProperty, one_mul] at this
  refine ⟨_, this, s' ^ j, j, hTauCondition, pow_mul_pow_eq_one j i, fun k w m => ?_⟩
  clear this e1 hTauCondition
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mulVec_mulVec, hs k w m, mulVec_smul, ih, smul_smul, pow_succ', _root_.mul_zpow]
set_option maxHeartbeats 800000 in
theorem sig (haStep : E.ArithmeticElementsLiftToSiegel) (hNormHeight2 : SourceSlot D) (o : LAdicBoundedSubgroup.withinBounds D M ε) (M0 : 0 < M) (base_ad_cube_mul_vec : 3 ∣ M * l) {Z : Vec2 D.n ℚ_[l]} {lam scaleFactor19}
    (cl : lam ∈ (modular_uniform_below_budget l D M).topologicalClosure) (i : lam * scaleFactor19 = 1) (f : ∀ v, ε *ᵥ v = 0 → lam *ᵥ v = v ∧ ad D.L _ Z *ᵥ v = 0)
    (nil : IsNilpotent (ad D.L _ Z)) : ∃ c : ℕ, ∀ B : ℕ, ∀ η > 0, η ≤ 1 → ∃ α₀ ∈ boundedTwistedSet D M ε, ∃ A : Finset (SquareMatrix D.n ℚ),
      A.card ≤ l ^ (c * (B + 1)) ∧ (∀ β ∈ A, β ∈ UniformResiduesBelowDepth D l M ∧ Lower2 (l ^ (c * (B + 1))) β ∧ ∃ s κ, ‖s‖ ≤ l ^ B ∧ ‖κ - 1‖ < η ∧
        ratMatrixCastHom _ β = κ * (ExponentVector (ad D.L _ Z) s * lam ^ (2 * D.n * B)) ∧ ∀ v, ε *ᵥ v = 0 → ratMatrixCastHom _ β *ᵥ v = κ *ᵥ v) ∧
      ∀ s : ℚ_[l], ∀ α ∈ UniformResiduesBelowDepth D l M, ‖s‖ ≤ l ^ B → FormAlgebra 1 (toPadicSquareMatrix α * ExponentVector (ad D.L _ Z) s) 1 → ∃ γ ∈ D.level2 3, ∃ β ∈ A, α * α₀ = Transfer4.queryKey γ.1 * β := by
  classical
  obtain ⟨e1, c, e2, hNilpotentBound⟩ := exp_spec nil
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max ‖lam‖ ‖scaleFactor19‖) (LAdicBoundedSubgroup.one_lt_prime_real2 (l := l))
  refine ⟨c + k * (2 * D.n) + 1, fun B η p p1 => ?_⟩
  have hMulNegEqOne : ∀ s, ExponentVector (ad D.L _ Z) s * ExponentVector (ad D.L _ Z) (-s) = 1 := fun s => by rw [ex_add nil, add_neg_cancel, ex_zero]
  have ei' := fun s => mul_eq_one_comm.1 (hMulNegEqOne s)
  have hPowMem := pow_mem cl (2 * D.n * B)
  have hPowMulOne := pow_mul_pow_eq_one (2 * D.n * B) i
  have hPowProperty := fun v u => pow_mulVec_eq_of_fixed (f v u).1 (2 * D.n * B)
  have hLambdaPowBound := norm_pow_le2 (max_lt_iff.1 hk).1.le (2 * D.n * B)
  have hPowerEstimate9 := norm_pow_le2 (max_lt_iff.1 hk).2.le (2 * D.n * B)
  generalize lam ^ (2 * D.n * B) = Λ at hPowMem hPowMulOne hPowProperty hLambdaPowBound
  generalize scaleFactor19 ^ (2 * D.n * B) = Λ' at hPowMulOne hPowerEstimate9
  have hMulSubOneNhd : ∀ a g b : SquareMatrix D.n ℚ_[l], a * g * b = 1 → {x | ‖a * x * b - 1‖ < η} ∈ 𝓝 g := fun a g b e =>
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (show ‖a * g * b - 1‖ < η by rwa [e, sub_self, norm_zero])
  obtain ⟨α₀, a1, a2⟩ := exists_mem_near_closure hPowMem ((biInter_finset_mem (Finset.range (l ^ (B + c)))).2 fun (j : ℕ) _ => hMulSubOneNhd (ExponentVector (ad D.L _ Z) (-(j / l ^ B))) Λ
    (Λ' * ExponentVector (ad D.L _ Z) (j / l ^ B)) (by rw [mul_assoc, ← mul_assoc Λ, hPowMulOne, one_mul, ei']))
  replace a2 := Set.mem_iInter₂.1 a2
  choose β b1 b2 using fun s => exists_mem_near_closure (closed_iff_common_zero_locus (ad_smul (L := D.L) (-s) Z ▸ haStep D l M (-s • Z) hNormHeight2 M0 o.hCoprime22 (ad_smul (L := D.L) (-s) Z ▸
    nil.smul _))) (hMulSubOneNhd 1 _ (ExponentVector (ad D.L _ Z) s) (by rw [one_mul, ei']))
  simp only [Set.mem_setOf_eq, one_mul] at a2 b2
  have rowSchedule : ∀ x y : SquareMatrix D.n ℚ_[l], ‖x‖ ≤ l ^ (c * (B + 1)) → ‖y‖ ≤ (l ^ k) ^ (2 * D.n * B) →
      ‖x‖ * ‖y‖ ≤ l ^ ((c + k * (2 * D.n) + 1) * (B + 1)) := fun x y u v => (mul_le_mul u v (norm_nonneg _) (by positivity)).trans (by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (LAdicBoundedSubgroup.one_lt_prime_real2 (l := l)).le (by nlinarith [Nat.zero_le (k * D.n)]))
  refine ⟨α₀, ?_, (Finset.range (l ^ (B + c))).image fun j : ℕ => β (j / l ^ B) * α₀, Finset.card_image_le.trans
    ((Finset.card_range _).trans_le (Nat.pow_le_pow_right LAdicBoundedSubgroup.integerLogHeight (by nlinarith [Nat.zero_le (k * D.n), Nat.zero_le (k * D.n * B)]))),
    fun _ u => ?_, fun s α u v w => ?_⟩
  · have := a2 0 (Finset.mem_range.2 (integerLogHeight _))
    rw [Nat.cast_zero, zero_div, neg_zero, ex_zero, one_mul, mul_one] at this
    obtain ⟨κ', j, q, q', -⟩ := exists_inverse_near_one p1 this
    have f1 : Λ * (1 - ε) = 1 - ε := ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans (hPowProperty _ (by
      rw [mulVec_mulVec, mul_sub, mul_one, o.pl.1.1, sub_self, zero_mulVec]))
    have e : ratMatrixCastHom _ α₀ * Λ' * (1 - ε) = (1 - ε) * ratMatrixCastHom _ α₀ := by
      rw [o.stabilizer_proj_eq_of_cond_indep a1, mul_assoc]
      exact congrArg _ ((congrArg _ f1).symm.trans (by rw [← mul_assoc, mul_eq_one_comm.1 hPowMulOne, one_mul]))
    have e' : κ' * _ * ratMatrixCastHom ℚ_[l] α₀⁻¹ = κ' * _ * ratMatrixCastHom ℚ_[l] α₀⁻¹ := congrArg (κ' * · * ratMatrixCastHom ℚ_[l] α₀⁻¹) e
    rw [← mul_assoc κ', mul_eq_one_comm.1 j, one_mul, mul_assoc κ', mul_assoc (1 - ε), ← map_mul,
      mul_nonsing_inv _ a1.2.1.choose_spec.2.1.isUnit, map_one, mul_one] at e'
    exact (LAdicBoundedSubgroup.mem_boundedSet_iff o.pl).2 ⟨a1, (congrArg norm e).ge.trans (norm_mul_le_one3 q (LAdicBoundedSubgroup.norm_one_sub_le_one o.pl)), (congrArg norm e').trans_le (norm_mul_le_one3 q' (LAdicBoundedSubgroup.norm_one_sub_le_one o.pl))⟩
  · obtain ⟨j, u', rfl⟩ := Finset.mem_image.1 u
    clear u
    have hQuotientNormLe : ‖(j : ℚ_[l]) / l ^ B‖ ≤ l ^ B := by
      rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (norm_natCast_le_one _ j)
    have hQuotientComparison := norm_mul_sub_one_lt p1 (b2 (j / l ^ B)) (a2 j u')
    have m := LAdicBoundedSubgroup.mul_mem_uniform (b1 (j / l ^ B)) a1
    generalize (j : ℚ_[l]) / l ^ B = s at hQuotientNormLe hQuotientComparison m
    obtain ⟨κ', conj_mul_eq2, q, q', -⟩ := exists_inverse_near_one p1 hQuotientComparison
    have e : ratMatrixCastHom _ (β s * α₀) = ratMatrixCastHom _ (β s) * ExponentVector (ad D.L ℚ_[l] Z) s * (ExponentVector (ad D.L ℚ_[l] Z) (-s) * ratMatrixCastHom _ α₀ * (Λ' * ExponentVector (ad D.L _ Z) s)) * (ExponentVector (ad D.L ℚ_[l] Z) (-s) * Λ) := by
      simp only [map_mul, mul_assoc, ← mul_assoc (ExponentVector (ad D.L ℚ_[l] Z) s), hMulNegEqOne, one_mul, mul_eq_one_comm.1 hPowMulOne, mul_one]
    refine ⟨m, (LAdicBoundedSubgroup.lower_iff_norm_le m).2 ⟨?_, ?_⟩, -s, _, (norm_neg s).trans_le hQuotientNormLe, hQuotientComparison, e, fun v z => by
      rw [e, ← mulVec_mulVec, ← mulVec_mulVec v, hPowProperty v z, e1 _ v (f v z).2]⟩
    · exact e ▸ (norm_mul_le_of_norm_le_one q _).trans ((norm_mul_le _ _).trans (rowSchedule _ _ (hNilpotentBound B _ ((norm_neg s).trans_le hQuotientNormLe)) hLambdaPowBound))
    · rw [padicCast_inv_eq (g := Λ' * ExponentVector (ad D.L _ Z) s * κ') m.2.1.choose_spec.2.1 (by
        rw [e, mul_assoc, mul_assoc _ Λ, mul_assoc Λ', ← mul_assoc Λ, hPowMulOne, one_mul, ← mul_assoc (ExponentVector (ad D.L ℚ_[l] Z) (-s)) _ κ', ei', one_mul, conj_mul_eq2])]
      exact (hProd5 q' _).trans ((norm_mul_le _ _).trans ((mul_comm _ _).trans_le (rowSchedule _ _ (hNilpotentBound B _ hQuotientNormLe) hPowerEstimate9)))
  · obtain ⟨j, hJBound, hJApproximation⟩ := exists_bounded_coeffs_det_ne_zero B c v
    obtain ⟨κ', conj_mul_eq2, -, -, q⟩ := exists_inverse_near_one le_rfl ((b2 (j / l ^ B)).trans_le p1)
    have d := (b1 (j / l ^ B)).2.1.choose_spec.2.1
    have := norm_mul_sub_one_lt le_rfl (norm_mul_sub_one_lt le_rfl ((norm_lt_iff_entries one_pos).2 w) (e2 _ hJApproximation)) q
    rw [mul_assoc (toPadicSquareMatrix α), ex_add nil, add_sub_cancel, mul_assoc, ← padicCast_inv_eq d ((mul_assoc _ _ _).symm.trans conj_mul_eq2)] at this
    obtain ⟨γ, g1, g2⟩ := (LAdicBoundedSubgroup.norm_sub_one_le_iff_mem_principal (a := 1) o.hCoprime22 (LAdicBoundedSubgroup.mul_mem_uniform u (LAdicBoundedSubgroup.inv_mem_uniform (b1 (j / l ^ B))))).1 ((matrix_norm_le_iff (by positivity)).2 fun a b => by
      rw [pow_one, ← _root_.zpow_neg_one (l : ℝ), Padic.norm_le_pow_iff_norm_lt_pow_add_one, neg_add_cancel, zpow_zero, map_mul]
      exact (norm_lt_iff_entries one_pos).1 this a b)
    refine ⟨γ, TorsionApproximation.roundedWeight_le_scaled (by rwa [pow_one]) g1, _, Finset.mem_image_of_mem _ hJBound, ?_⟩
    rw [show Transfer4.queryKey γ.1 = _ from g2, mul_assoc, ← mul_assoc _ _ α₀, nonsing_inv_mul _ d.isUnit, one_mul]
end PureShimura2.E7
