/- Reading edition
Establishes denominator bounds for adelic matrices under products, inverses and isogenies,
and constructs local torus elements acting by prime powers on weight spaces with
controlled rank.
-/

import P.PureShimura.P.PrimeAvoidanceForCountingCurves
import P.PureShimura.W.WittFamilyEquivalenceAndChartPoints
import P.PureShimura.L.LocalIntegralityAndWittActions
import P.PureShimura.U.UnipotentGroupFromNilpotentExponentials

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.A
open Matrix Finset PureShimura2.L
open Real (log log_pow log_le_self log_natCast_nonneg log_nonneg)
section
variable {n c c₀ q : ℕ} [Fact q.Prime] {L : LieLattice2 n} {h : Vec2 n ℚ_[q]} {E : ℤ → SquareMatrix n ℚ_[q]} {τ τ' κ κ' : SquareMatrix n ℚ_[q]}
abbrev padicIntegers (q : ℕ) [Fact q.Prime] : Subring ℚ_[q] := (NormedField.valuation (K := ℚ_[q])).integer
theorem padic_natCast_prime_ne_zero : (q : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
variable (H : RankOneEigenDecomposition L c h E)
include H
theorem integral_scaled_of_eigen_powers (i : ∀ i, Support2 (padicIntegers q) (E i)) {s : ℤ} (hs : |s| ≤ c₀) (t : ∀ i, τ * E i = (q : ℚ_[q]) ^ (s * i) • E i) :
    Support2 (padicIntegers q) (((q ^ (c₀ * c) : ℕ) : ℚ_[q]) • τ) := fun a b => by
  rw [← mul_one τ, ← H.sum, mul_sum, smul_sum, Matrix.sum_apply]
  refine sum_mem fun k m => ?_
  obtain ⟨l, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ((c₀ * c : ℕ) : ℤ) + s * k by
    have := mul_le_mul hs (abs_le.2 (mem_Icc.1 m)) (abs_nonneg _) (Int.natCast_nonneg _)
    rw [← abs_mul] at this
    rw [Nat.cast_mul]
    linarith [neg_abs_le (s * k)])
  rw [t, smul_smul, Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ padic_natCast_prime_ne_zero, e, zpow_natCast]
  exact mul_mem (pow_mem (natCast_mem _ q) l) (i k a b)
theorem torus_eigen_commute_and_rank (c0 : 0 < c₀) (t : ∀ i, τ * E i = (q : ℚ_[q]) ^ ((c₀ : ℤ) * i) • E i) (u : IsUnit τ) (a : harm L κ) (e : κ' * κ = 1)
    (i : Support2 (padicIntegers q) κ) (i' : Support2 (padicIntegers q) κ') (z : τ * κ * E 0 = E 0) :
    (∀ m, 0 < m → ∀ a b, (τ * κ) ^ m *ᵥ a = a → (τ * κ) ^ m *ᵥ b = b → ad L _ a *ᵥ b = 0) ∧
      (τ * κ - 1).rank ≤ (minpoly ℚ_[q] (τ * κ)).natDegree - 1 := by
  have z' : κ * E 0 = E 0 := u.mul_left_cancel (by rw [← mul_assoc, z, t, mul_zero, zpow_zero, one_smul])
  obtain ⟨w, hwMem, hw⟩ := H.scaleParameter _ ((a h).trans (by rw [show κ *ᵥ h = h by
    simpa only [← mulVec_mulVec, H.self] using congrArg    (· *ᵥ h) z'])) e i i' z'
  have N : ∀ k : ℤ, ‖w k * (q : ℚ_[q]) ^ ((c₀ : ℤ) * k)‖ = ‖(q : ℚ_[q])‖ ^ ((c₀ : ℤ) * k) := fun k => by
    rw [norm_mul, norm_zpow, show ‖w k‖ = 1 from congrArg NNReal.toReal (hw k).1, one_mul]
  have J := zpow_right_injective₀ (norm_pos_iff.2 (padic_natCast_prime_ne_zero (q := q))) Padic.norm_p_lt_one.ne
  have c1 : (c₀ : ℤ) ≠ 0 := by omega
  refine H.rank_sub_one_le_of_eigen (s := fun k => w k * (q : ℚ_[q]) ^ ((c₀ : ℤ) * k)) (fun k => by
    rw [mul_assoc, (hw k).2, mul_smul_comm, t, smul_smul]) (by simp [hwMem]) (fun k l e => mul_left_cancel₀ c1
      (J ((N k).symm.trans ((congrArg norm e).trans (N l))))) fun k hNeZero m m0 e => mul_ne_zero c1 hNeZero (J ?_)
  have := congrArg norm e
  rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) m0.ne', N] at this
  exact this.trans (zpow_zero _).symm
end
variable {D : Datum2} {C : D.ThetaFamilyData} {p N N' : ℕ} {a b g : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {𝔱 : RationalSubspace D.n} {π : SquareMatrix D.n ℚ}
abbrev ev (q : PrimesAwayFromP p) : SquareMatrix D.n (HasBoundedProjectiveCoords p) →+* SquareMatrix D.n ℚ_[q.1.1] := (Pi.evalRingHom _ q).mapMatrix
theorem eq_of_eval_eq (h : ∀ q, ev q a = ev q b) : a = b := Matrix.ext fun i j => funext fun q => congrFun₂ (h q) i j
theorem integral_eval_of_bounded {q : PrimesAwayFromP p} (h : densityProperty q 1 a) : Support2 (padicIntegers q.1.1) (ev q a) := h
theorem denomBound_mul2 (h : hasDenominatorBound N a) (h' : hasDenominatorBound N' b) : hasDenominatorBound (N * N') (a * b) := ⟨mul_pos h.1 h'.1, h.2.1.mul h'.2.1,
  boundedOne_iff_forall_prime.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (boundedOne_iff_forall_prime.1 h.2.2.1 q).densityOne_mul (boundedOne_iff_forall_prime.1 h'.2.2.1 q), boundedOne_iff_forall_prime.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm N, Nat.cast_mul, ← smul_mul_smul_comm]; exact (boundedOne_iff_forall_prime.1 h'.2.2.2 q).densityOne_mul (boundedOne_iff_forall_prime.1 h.2.2.2 q)⟩
theorem denomBound_inv2 (h : hasDenominatorBound N a) : hasDenominatorBound N a⁻¹ := ⟨h.1, isUnit_nonsing_inv_iff.2 h.2.1, h.2.2.2, by
  rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h.2.1)]; exact h.2.2.1⟩
theorem denomBound_of_isogeny {θ : SquareMatrix D.n ℚ} (h : normProduct.IsBoundedIsogeny D D N θ) : hasDenominatorBound N (auxWidth p θ) := by
  obtain ⟨h0, -, -, -, ⟨A, e⟩, B, e'⟩ := K.absoluteHeight_iff.1 h
  exact ⟨h0, .of_mul_eq_one _ (K.padic_mul_inv_of_admissible h), boundedOne_iff_forall_prime.2 fun q => by rw [← complexify_natCast_smul, ← e]; exact int_matrix_entries_norm_le_one A,
    boundedOne_iff_forall_prime.2 fun q => by rw [K.padic_inv_eq_of_admissible h, ← complexify_natCast_smul, ← e']; exact int_matrix_entries_norm_le_one B⟩
theorem grading_condition_iff_conj (j : HasIntegralGrading 𝔱 π) (e : a * a⁻¹ = 1) : FixesCombinedOffsets a 𝔱 g ↔ g * (a⁻¹ * auxWidth p π * a) = a⁻¹ * auxWidth p π * a := by
  refine ⟨fun h => ?_, fun h x m => ?_⟩
  · have : a * g * (a⁻¹ * auxWidth p π) = auxWidth p π := Matrix.ext fun i k => by
      have := congrFun (h _ (j.1 (Pi.single k 1))) i
      rwa [mulVec_single_one, mulVec_mulVec, ← mul_assoc] at *
    conv_rhs => rw [← this, ← mul_assoc, ← mul_assoc a⁻¹, mul_eq_one_comm.1 e, one_mul, mul_assoc]
  · have := congrArg (a * · * a⁻¹) h
    simp only [← mul_assoc, e, one_mul] at this
    rw [mul_assoc _ a, mul_assoc _ a, e, mul_one, mul_one] at this
    rw [← j.2.1 x m, ← adelic_map_mulVec, mulVec_mulVec, mulVec_mulVec, this]
theorem exists_exponent_polynomial_bound (s c₁ c₂ : ℕ) : ∃ K : ℕ, ∀ (Z a l : ℝ) (N p : ℕ), Le Z a 1 → Le Z l 2 → Le Z p 1 → Le Z N 1 →
    (a + (p + ((p ^ s + 1) * ((3 * N * p) ^ c₁ + 1) : ℕ) * l) + 2) ^ c₂ ≤ Z ^ K :=
  ⟨_, fun _ _ _ _ _ a l p N => (((a.add (p.add ((((p.hNormLeR s).add7 (Le.c a.1 1)).digitIndex ((((((Le.c a.1 3).digitIndex N).digitIndex p).hNormLeR c₁).add7
    (Le.c a.1 1)))).mul l))).add (Le.c a.1 2)).pow c₂).2.2⟩
variable [Fact p.Prime]
theorem denomBound_one_of_level3 (h3 : 3 < p) (h : a ∈ levelCongruenceSet D p 3) : hasDenominatorBound 1 a := ⟨one_pos, .of_mul_eq_one _ (K.gen_mul_inv h3 h.1),
  boundedOne_iff_forall_prime.2 fun q => by rw [Nat.cast_one, one_smul]; exact K.entry_bound_one_of_mem_levelSet h, by rw [Nat.cast_one, one_smul]; exact h.2.2⟩
theorem tau2 (h3 : 3 < p) {G : Set (SquareMatrix D.n (HasBoundedProjectiveCoords p))} (G2 : G ⊆ LinearGroup D p) (idealUnit : ∀ g ∈ LinearGroup D p, Lie.isAutomorphismMatrix D.L g) {c c₀ : ℕ} (c0 : 0 < c₀)
    (q : PrimesAwayFromP p) (IntegerRelationBound : ∀ h, SourceHypotheses.residualTerm2 D q.1.1 h → ∃ τ ∈ G, (∀ q', q' ≠ q → τ.map (· q') = 1) ∧ ∀ (x : Vec2 D.n ℚ_[q.1.1]) (i : ℤ),
      ad D.L _ h *ᵥ x = (i : ℚ_[q.1.1]) • x → τ.map (· q) *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c₀ * i : ℤ) • x)
    (k : a ∈ levelCongruenceSet D p 3) (j : HasIntegralGrading 𝔱 π) (s : IteratedContraction D c π q.1.1) : ∃ τ ∈ G, (∀ q', q' ≠ q → ev q' τ = 1 ∧ ev q' τ⁻¹ = 1) ∧ FixesCombinedOffsets a 𝔱 τ ∧
      hasDenominatorBound (q.1.1 ^ (c₀ * c)) τ ∧ ∀ η, ∀ κ ∈ levelCongruenceSet D p 3, ev q η = ev q τ * ev q κ → FixesCombinedOffsets a 𝔱 η → fixedVectorsCommuteAt D q η ∧
        ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1 := by
  classical
  obtain ⟨_, h, E, H, e0, hSpec⟩ := s
  have r := K.gen_mul_inv h3 k.1
  have hm := fun g (m : g ∈ LinearGroup D p) => B.isHom_intMatrixToReal (Pi.evalRingHom _ q) (idealUnit g m).2
  have l : ∀ g ∈ LinearGroup D p, ∀ q, ev q g⁻¹ * ev q g = 1 := fun g m q => by rw [← map_mul, K.gen_inv_mul h3 m, map_one]
  have H' := H.conj (g := ev q a⁻¹) (hm _ (K.levelSet_inv_mem h3 k).1) (mul_eq_one_comm.1 (l a k.1 q))
  have hConjInt : ∀ i, Support2 (padicIntegers q.1.1) (ev q a⁻¹ * E i * ev q a) := fun i => ((integral_eval_of_bounded (entry_bound_one_of_mem_levelSet k q).2).mul (hSpec i)).mul (integral_eval_of_bounded (entry_bound_one_of_mem_levelSet k q).1)
  have e1 : ev q a⁻¹ * E 0 * ev q a = ev q (a⁻¹ * auxWidth p π * a) := by rw [map_mul, map_mul, e0]; rfl
  obtain ⟨τ, m, t1, t2⟩ := IntegerRelationBound _ ⟨_, H'.aeval_ad_prod_eq_zero⟩
  have t : ∀ i, ev q τ * (ev q a⁻¹ * E i * ev q a) = (q.1.1 : ℚ_[q.1.1]) ^ (c₀ * i : ℤ) • _ := fun i =>
    mulVec_injective (funext fun x => by
      rw [← mulVec_mulVec, smul_mulVec]; exact t2 _ i (by rw [mulVec_mulVec, H'.le, smul_mulVec]))
  have hEvTrivial : ∀ q', q' ≠ q → ev q' τ = 1 ∧ ev q' τ⁻¹ = 1 := fun q' z => ⟨t1 q' z, by
    rw [← l τ (G2 m) q', show ev q' τ = 1 from t1 q' z, mul_one]⟩
  have d : ∀ (g : SquareMatrix D.n (HasBoundedProjectiveCoords p)) (N : ℕ), (∀ q', q' ≠ q → ev q' g = 1) → Support2 (padicIntegers q.1.1) ((N : ℚ_[q.1.1]) • ev q g) →
      congruentModAwayFromP 1 ((N : HasBoundedProjectiveCoords p) • g) 0 := fun g N o i => boundedOne_iff_forall_prime.2 fun q' a b => by
    rcases eq_or_ne q' q with rfl | z
    · exact i a b
    · exact (norm_mul_le (N : ℚ_[q'.1.1]) (g a b q')).trans (mul_le_one₀ (norm_natCast_le_one5 q' N) (norm_nonneg _)
        ((congrArg norm (congrFun₂ ((o q' z).trans (map_one (ev q')).symm) a b)).trans_le (one_entries_norm_le_one a b)))
  refine ⟨τ, m, hEvTrivial, (grading_condition_iff_conj j r).2 (eq_of_eval_eq fun q' => ?_), ⟨pow_pos q.1.2.pos _, (idealUnit τ (G2 m)).1,
    d _ _ t1 (integral_scaled_of_eigen_powers H' hConjInt (Nat.abs_cast c₀).le t), d _ _ (fun q' z => (hEvTrivial q' z).2) (integral_scaled_of_eigen_powers H' hConjInt (s := -c₀)
      ((abs_neg _).trans (Nat.abs_cast c₀)).le fun i => ?_)⟩, fun η κ k' e ta => ?_⟩
  · rw [map_mul]
    rcases eq_or_ne q' q with rfl | z
    · rw [← e1, t, mul_zero, zpow_zero, one_smul]
    · rw [(hEvTrivial q' z).1, one_mul]
  · rw [neg_mul, _root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ padic_natCast_prime_ne_zero), ← mul_smul_comm, ← t, ← mul_assoc, l τ (G2 m), one_mul]
  have := torus_eigen_commute_and_rank H' c0 t ((idealUnit τ (G2 m)).1.map (ev q)) (κ := ev q κ) (hm κ k'.1) (l κ k'.1 q) (integral_eval_of_bounded (entry_bound_one_of_mem_levelSet k' q).1)
    (integral_eval_of_bounded (entry_bound_one_of_mem_levelSet k' q).2) (by
    rw [← e, e1, ← map_mul, (grading_condition_iff_conj j r).1 ta])
  rw [← e] at this
  refine ⟨fun m m0 a b u v => this.1 m m0 a b (map_pow (ev q) η m ▸ u) (map_pow (ev q) η m ▸ v), ?_⟩
  rw [show (η - 1).map (· q) = ev q η - 1 from (map_sub (ev q) η 1).trans (by rw [map_one])]
  exact this.2
omit [Fact p.Prime] in
theorem small (grp : compatibleLevelsExist) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (mem_ideal_of_weightedHomogeneous : PigeonholeBound) (rat : RationalImageAndCanonicalHeightBound) (wr : TorusFixesAndRegularElement) (idealUnit : hasTranslationInvariantSize.FixingEndomorphismProperties) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (x_of_ground_relation_and_m : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound)
    (evalRight : Siegel2.uniformHeightOrSubspace.FieldEnlargementBound) (ch : UniformDedekindZetaZeroFreeRegion → E.BoundedFrobeniusPrime) : SmallTorsionElementExists := fun firstArg D C g hGen => by
  obtain ⟨c₀, c0, grp⟩ := grp D C g hGen
  obtain ⟨c1, -, inner_frame_apply_eq_matrix_sum⟩ := inner_frame_apply_eq_matrix_sum D C g hGen
  obtain ⟨c2, -, mem_ideal_of_weightedHomogeneous⟩ := mem_ideal_of_weightedHomogeneous D C g hGen
  obtain ⟨finiteness_branch_of_auxiliary_results, -, rat⟩ := rat D C g hGen
  obtain ⟨c, c', exists_small_prime_bound⟩ := exists_small_prime_bound wr idealUnit f1 x_of_ground_relation_and_m evalRight (ch firstArg) D
  obtain ⟨K₀, hK⟩ := exists_exponent_polynomial_bound (g.s.N * g.s.N) c2 c'
  refine ⟨c₀ + c1 + c2 + finiteness_branch_of_auxiliary_results + K₀ + 3 + K₀ * (c₀ * c) * 4, by omega, fun p _ e he hc P b γ θ N a 𝔱 δ N₀ j bs cN hθ θy hPremise
    ⟨haAux7, ⟨x, mt⟩, tg⟩ i f hPos13 preserves_of_rel down2 => ?_⟩
  obtain ⟨hGrpProp, G2, hGrpCond, -, IntegerRelationBound⟩ := grp p e he (by omega)
  obtain ⟨ratVal, r1, r2⟩ := rat p e he (by omega) P b γ bs
  replace inner_frame_apply_eq_matrix_sum := (inner_frame_apply_eq_matrix_sum p e he (by omega)).2
  replace mem_ideal_of_weightedHomogeneous := mem_ideal_of_weightedHomogeneous p e he (by omega) 3 N γ (auxWidth p θ)
  subst he
  have h3 : 3 < p := by omega
  have hGrpAux := liftCondition_of_denominator_bounds hGrpCond
  have I := (hGrpProp e.hImageMem4 (.inl (.inr rfl))).2
  obtain ⟨π, pj, exists_small_prime_bound⟩ := exists_small_prime_bound 𝔱 x δ N₀ j mt i f hPos13 preserves_of_rel down2
  have a0 := log_natCast_nonneg N₀
  have hpLeNP : (p : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_left p hθ.1
  have hNLeNP : (N : ℝ) ≤ N * p := by exact_mod_cast Nat.le_mul_of_pos_right N (by omega)
  have hKAddThreeLeP : (K₀ : ℝ) + 3 ≤ p := by exact_mod_cast (by omega : K₀ + 3 ≤ p)
  have hKNonneg := K₀.cast_nonneg (α := ℝ)
  generalize hDataZ : N * p + log N₀ = Z
  have hTwoLeZ : 2 ≤ Z := by linarith
  have hOneLeZPow := one_le_pow₀ (n := K₀) (show 1 ≤ Z by linarith)
  obtain ⟨s, sc, hs⟩ := exists_small_primes_card (fun q ⟨u, _⟩ => u.out.pos) (by omega) a0 hOneLeZPow exists_small_prime_bound (hK Z _ _ N p ⟨hTwoLeZ, a0, by linarith⟩
    ⟨hTwoLeZ, log_nonneg hOneLeZPow, by
      rw [log_pow, pow_two]; exact mul_le_mul (by linarith) (log_le_self (by linarith)) (log_nonneg (by linarith)) (by linarith)⟩
    ⟨hTwoLeZ, by linarith, by linarith⟩ ⟨hTwoLeZ, N.cast_nonneg, by linarith⟩) _ le_rfl
  let ε := finProdFinEquiv.trans (equivFinOfCardEq sc).symm
  obtain ⟨Q, hQInj, hQ⟩ : ∃ Q : _ × _ → PrimesAwayFromP p, Function.Injective Q ∧ ∀ t, IteratedContraction D c π (Q t).1.1 ∧ ((Q t).1.1 : ℝ) ≤ Z ^ K₀ :=
    ⟨fun t => ⟨⟨ε t, (hs _ (ε t).2).1.elim fun u _ => u.out⟩, (hs _ (ε t).2).2.1⟩,
      fun t t' u => ε.injective (Subtype.ext (congrArg (·.1.1) u)), fun t => ⟨(hs _ (ε t).2).1, (hs _ (ε t).2).2.2⟩⟩
  choose τ m t1 ta down2 lc using fun t => tau2 h3 G2 (fun g u => (inner_frame_apply_eq_matrix_sum g u).1) c0 (Q t) (IntegerRelationBound _) haAux7 pj (hQ t).1
  obtain ⟨a1, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -, hBsSpec, -⟩ := id bs
  have hPValid : IntegralChangeOfBasis P (P.rightMulA (auxWidth p θ)) := cartan_embedding HeckeRelated.refl2 (HeckeRelated.symm ⟨N, θ, cN, hθ, θy.symm, by
    change P.a * _ = _; rw [a1, one_mul, mul_one]⟩) (a1 ▸ K.one_mem_levelSet) (hRNonneg3.refl2 ok.1)
  have hConjOfComm : ∀ t z, τ t * z = z * τ t → (τ t)⁻¹ * z * τ t = z := fun t z u => by
    rw [mul_assoc, ← u, ← mul_assoc, K.gen_inv_mul h3 (G2 (m t)), one_mul]
  choose i₁ _ i₂ _ ne κ hGenAt hBaseAt hFixAt hSecondFix hLevelAt using fun k => mem_ideal_of_weightedHomogeneous _ univ (fun _ => P) (fun i => τ (k, i)) ⟨three_pos, dvd_rfl, K.finiteness_branch_of_auxiliary_results h3⟩
    (by simp) (K.mem_gen_of_admissible hθ) fun i _ => have u := (tg _ (m (k, i))).1.2 (ta _)
      ⟨ratVal, hPValid, G2 (m _), by rw [hConjOfComm _ _ u.1]; exact denomBound_one_of_level3 h3 hBsSpec, by rw [hConjOfComm _ _ u.2]; exact denomBound_of_isogeny hθ⟩
  choose lift15 st using fun k => r2 _ (hBaseAt k) (rel_symm h3 (hLevelAt k))
  have w := fun k => (r1 _ _ (st k)).2 (hFixAt k)
  have hIOfMemG : ∀ g ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring, e.I g := fun g h => FiniteGrowthAlgebra.G_entries_mem (e.eq_zero_of_zsmul_eq_zero (by omega)) h
  obtain ⟨F, hF⟩ := e.weightLevelSet e.s.N
  obtain ⟨k₁, k₂, hkNe, hFEq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => F (lift15 k)) (by simp)
  have hConjMem := fun k => denomBound_mul2 (denomBound_mul2 (down2 (k, i₁ k)) (denomBound_one_of_level3 h3 (hGenAt k))) (denomBound_inv2 (down2 (k, i₂ k)))
  have hEvConjEq : ev (Q (k₂, i₂ k₂)) ((τ (k₂, i₁ k₂) * κ k₂ * (τ (k₂, i₂ k₂))⁻¹)⁻¹ * (τ (k₁, i₁ k₁) * κ k₁ * (τ (k₁, i₂ k₁))⁻¹)) =
      ev _ (τ (k₂, i₂ k₂)) * ev _ ((κ k₂)⁻¹ * κ k₁) := by
    have o := fun i => t1 (k₁, i) _ (hQInj.ne (a₁ := (k₂, i₂ k₂)) fun u => hkNe (congrArg Prod.fst u).symm)
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (K.gen_mul_inv h3 (G2 (m (k₂, i₂ k₂))))]
    simp only [map_mul, (o _).1, (o _).2, (t1 (k₂, i₁ k₂) _ (hQInj.ne (a₁ := (k₂, i₂ k₂)) fun u => ne k₂ (congrArg Prod.snd u).symm)).2,
      mul_one, one_mul, mul_assoc]
  have L : ∀ t, Le Z ((Q t).1.1 ^ (c₀ * c) : ℕ) (K₀ * (c₀ * c)) := fun t => Le.hNormLeR ⟨hTwoLeZ, Nat.cast_nonneg _, (hQ t).2⟩ _
  have hProdMem := denomBound_mul2 (denomBound_inv2 (hConjMem k₂)) (hConjMem k₁)
  obtain ⟨η, hη⟩ : ∃ η : _ → SquareMatrix D.n (HasBoundedProjectiveCoords p), ∀ k, τ (k, i₁ k) * κ k * (τ (k, i₂ k))⁻¹ = η k := ⟨_, fun _ => rfl⟩
  simp only [hη] at hBaseAt hFixAt hSecondFix hLevelAt st hEvConjEq hProdMem
  have hKProp := K.gen_inv_mul h3 (G2 (hBaseAt k₂))
  have ir := K.gen_mul_inv h3 (G2 (hBaseAt k₂))
  have g1 := (I _ (hBaseAt k₂)).2.1
  have g2 := (I _ g1).2.2 _ (hBaseAt k₁)
  have cm : ∀ z, (∀ k, η k * z = z * η k) → (η k₂)⁻¹ * η k₁ * z = z * ((η k₂)⁻¹ * η k₁) := fun z u => by
    rw [mul_assoc, u, ← one_mul (z * (_ * _)), ← hKProp, mul_assoc, ← mul_assoc (η k₂), u, mul_assoc z, ← mul_assoc (η k₂), ir, one_mul]
  have hMulProp := rel_mul_right h3 hGrpAux (hLevelAt k₂) (G2 g2)
  rw [mulRight_mulRight, ← mul_assoc, ir, one_mul] at hMulProp
  obtain ⟨j', s'⟩ := r2 _ g2 (trans6 h3 (rel_symm h3 (hLevelAt k₁)) hMulProp)
  have e1 : lift15 k₂ * j' = lift15 k₁ := ((r1 _ _ ((r1 _ _ (st k₂)).1 _ _ s').1).1 _ _ (st k₁)).2.1 (by rw [← mul_assoc, ir, one_mul])
  have gi := inv_mem_and_mul_inv e.hH.1 (w k₂).1
  have hLocSMem := Loc.S.mul (hIOfMemG _ gi.1) (hF _ _ (hIOfMemG _ (w k₁).1) (hIOfMemG _ (w k₂).1) (w k₁).2.1 (w k₂).2.1 hFEq)
  rw [← e1, mul_sub, ← mul_assoc, gi.2.2, one_mul] at hLocSMem
  have t' := (tg _ g2).1.1 ⟨cm _ hFixAt, cm _ hSecondFix⟩
  refine ⟨_, j', _, _, ⟨s', cm _ hFixAt, fun i => ?_⟩, t', hProdMem, ?_, lc _ _ _ (K.levelSet_mul_mem (K.levelSet_inv_mem h3 (hGenAt k₂)) (hGenAt k₁)) hEvConjEq t'⟩
  · rw [← pow_sub_one_mul i.pos.ne']
    exact Loc.S.mul (hLocSMem.i.pow _) hLocSMem i
  · rw [mul_one, mul_one]
    exact (((L _).digitIndex (L _)).digitIndex ((L _).digitIndex (L _))).up (by omega)

end PureShimura2.LatticeModel.A
