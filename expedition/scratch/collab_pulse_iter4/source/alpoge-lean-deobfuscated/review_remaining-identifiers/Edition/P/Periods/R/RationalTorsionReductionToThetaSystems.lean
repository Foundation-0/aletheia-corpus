/- Reading edition
Combines torsion uniformization and stabilizer index bounds to dominate the number of
Galois-fixed torsion points by a set in an arithmetic theta system of eightfold dimension.
-/

import P.Periods.A.ArithmeticThetaSystemsAndFixedClasses
import P.AdditionalResults.T.TorsionAndRootOfUnityFields
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules

namespace PeriodLatticeRealization

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module diagonalEqualizer diagonalEqualizer.stepFiber FieldOfDefinitionBounds

variable {K M : ComplexSubfield} [NumberField K] [NumberField M] {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g : ℕ}

private theorem exists_uniform_residues {A : AbelianVariety3 K} {X : Ab M e ε (Fin g)} {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {n : Type}
    [Fintype n] [DecidableEq n] (h : TorsionUniformization A X π) (q : n ≃ EightCopies (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → RatCharSpace n →ₗ[ℚ] _) (l : ℕ) (ψ : RatCharSpace (Fin g) →ₗ[ℚ] _), IsLevelStructure X π W φ l ∧
      (∀ γ, FixingAutomorphisms A ε γ → HasCompatibleGaloisLift ε π φ γ) ∧ (∀ i a, φ i (ψ a) = a ∨ φ i (ψ a) = 0) ∧ ∀ a, ψ a ∈ Torsion5.intLattice _ → π a = 0 := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, sl⟩ := exists_symplectic_lattice_equiv h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, CellAssignment W ∧ IsPeriodLinear W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := exists_real_symplectic_extension z.sp
    obtain ⟨-, s, w₂⟩ := symplectic_period_transformation (siegel_blockDiagonal fun _ : Fin 8 => X.hFinMod.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (withTensor a) :)⟩
  have rr : ∀ a, reindexRat q.symm (reindexRat q a) = a := reindex_rat_symm_cancel q.symm
  let φ (i : Fin 8) := (blockProj i ∘ₗ T.toLinearMap) ∘ₗ reindexRat q.symm
  have pi : ∀ i a, φ i (reindexRat q (T.symm a)) = blockProj i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ Torsion5.intLattice _ := fun a o => by
    simpa only [reindex_rat_symm_cancel] using reindex_rat_mem_lattice q (z.low (reindexRat q.symm a) o)
  have up : ∀ a ∈ Torsion5.intLattice _, ∀ i, π (l • φ i a) = 0 := fun a k i => z.up _ (reindex_rat_mem_lattice q.symm k) i
  have l1 : IsPeriodLinear (W.submatrix q q) W (reindexRat q.symm) := by
    simpa using period_compat_submatrix_equiv q.symm (W.submatrix q q)
  have iso : EquivariantBasisChanges (W.submatrix q q) X.Ω φ l := ⟨fun i => period_compatible_comp l1 (period_compatible_comp lin (period_compatible_proj i)),
    fun a b => ((ratSymp_eq_sum_blocks _ _).symm.trans (z.sp _ _)).trans (rat_pairing_reindex q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  refine ⟨W.submatrix q q, φ, l, reindexRat q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i₀,
    ⟨h, siegel_reindex q w, iso, fun x => ⟨_, fun i => pi i (ratCharOfBlocks x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    fun i a => ?_, fun a o => sl a ?_⟩
  · obtain ⟨c, c0, k⟩ := z.lift h f
    refine ⟨c, c0, fun N U d u => ⟨reindexRat q ∘ₗ T.symm.toLinearMap ∘ₗ blockEndomorphism (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ reindexRat q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, proj_block_map]
      rfl
    · have := reindex_rat_mem_lattice q (k N U d u (reindexRat q.symm a) (by rw [← map_nsmul]; exact reindex_rat_mem_lattice q.symm o))
      rwa [map_sub, reindex_rat_symm_cancel] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, proj_inj_eq_single, Pi.single_apply]
    exact ite_eq_or_eq _ _ _
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rr] using reindex_rat_mem_lattice q.symm o

private theorem exists_theta_system (Y : Ab K e ε (Fin g)) : ∃ X : ArithmeticThetaSystem g 1 (AbelianVarietyGalois.Invariant2 (e '' K)),
    X.lattice = intLattice _ ∧ ∀ a : RatCharSpace (Fin g), (∀ γ, Y.Φ γ a = a) → (a : RatCharSpace (Fin g) ⧸ X.lattice) ∈ X.fix_target_keys := by
  choose s hs using fun σ : AbelianVarietyGalois.Invariant2 (e '' K) => exists_restriction_to_algebraic e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let res : AbelianVarietyGalois.Invariant2 (e '' K) →* absoluteGaloisGroup K := .mk' s fun σ τ => Subtype.ext (RingEquiv.ext fun z =>
    e.injective ((hs _ z).symm.trans ((congrArg σ.1 (hs τ z)).trans (hs σ _))))
  have law (σ) {N : ℕ} (N₀ : N ≠ 0) : ∃ U, ThetaArithmetic.IsCompatibleTorsionAction ε Y.θ (s σ).1 (N * (2 * N)) U ∧ ∀ a a', N • a ∈ intLattice _ →
      HasLabelSymmetry (Y.Φ (s σ)) (2 * N) a a' → N • U a ∈ intLattice _ ∧ ∃ l ∈ intLattice _, a' = U a + (2 * N) • l := by
    obtain ⟨U, h₁, h₂⟩ := Y.mollify.law (s σ) (N * (2 * N)) (by positivity)
    have div (a : RatCharSpace (Fin g)) : (2 * N) • ((2 * N : ℕ) : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
    exact ⟨U, h₁, fun a a' ha h => ⟨map_nsmul U N a ▸ h₁.1 _ ha, _, QuotientAddGroup.eq_iff_sub_mem.1
      (h.symm.trans (h₂ _ (by rwa [mul_smul, div]))), by rw [smul_sub, ← map_nsmul, div, div, add_sub_cancel]⟩⟩
  have c₀ : Y.c ≠ 0 := (exists_nonzero_half_translate Y.hFinMod 0).elim fun _ => left_ne_zero_of_mul
  let F (a : V (Fin g)) := Y.c⁻¹ * thetaChar Y.Ω ((2 : ℝ) • a)
  have value (a) : F (withTensor a) = e (Y.θ (2 • a)) := by
    rw [← inv_mul_cancel_left₀ c₀ (e _), ← Y.hFinMod.exceptionRateNNReal, withTensor_nsmul]
    rfl
  have form : IsLatticeSection Y.Ω (intLattice _) (2 ^ 2) F := by
    obtain ⟨f, hf, h⟩ := Y.hFinMod.sg.holomorphic
    refine ⟨⟨fun z => Y.c⁻¹ * f ((2 : ℂ) • z), by fun_prop, fun a => ?_⟩,
      fun l hl => funext fun a => ?_⟩
    · simp only [F, h, Prod.smul_fst, complexify_smul, periodMap_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [mul_left_comm]
      congr 2
      push_cast
      ring
    obtain ⟨m, hm⟩ := RationalLattice.mem_lattice_iff_eq_shift_point.1 hl
    have := congrFun (theta_invariant_double_lattice Y.hFinMod.sg m) ((2 : ℝ) • a)
    simp only [F, translateWitt, hm, smul_add, PiIExponential.sym_smul_left, PiIExponential.sym_smul_right] at this ⊢
    rw [← this, mul_left_comm]
    congr 3
    push_cast
    ring
  refine ⟨⟨Y.Ω, intLattice _, Y.Φ.comp res, Y.hFinMod.sg, one_ne_zero, le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_,
    fun σ => ⟨2, two_ne_zero, F, fun z => ?_, F, form, form, fun a => ?_⟩⟩, rfl, fun a h σ => h _⟩
  · obtain ⟨m, m₀, hm⟩ := RationalLattice.exists_int_matrix_multiple a
    obtain ⟨n, n₀, hn⟩ := RationalLattice.exists_int_matrix_multiple b
    replace hm := nsmul_mem_lattice_of_dvd2 (dvd_mul_right m n) hm
    replace hn := nsmul_mem_lattice_of_dvd2 (dvd_mul_left n m) hn
    obtain ⟨U, act, h⟩ := law σ (mul_ne_zero m₀ n₀)
    refine ⟨2 * (m * n), by positivity, fun a' b' ha hb => ?_⟩
    obtain ⟨hBase63, l, hl, rfl⟩ := h _ _ hm ha
    obtain ⟨ub, l', hl', rfl⟩ := h _ _ hn hb
    obtain ⟨x, hx⟩ := ratSymp_integral_of_mem_lattice hl ub
    obtain ⟨y, hy⟩ := ratSymp_integral_of_mem_lattice hBase63 hl'
    obtain ⟨z, hz⟩ := ratSymp_integral_of_mem_lattice hl hl'
    rw [← Y.hFinMod.ex, hs, (act.2 a (nsmul_mem_lattice_of_dvd2 (dvd_mul_right _ _) hm)).2 b (nsmul_mem_lattice_of_dvd2 (dvd_mul_right _ _) hn), Y.hFinMod.ex]
    generalize m * n = N at hx hy
    refine (PiIExponential.ex_eq_of_sub_even (x + y + 2 * N ^ 2 * z) ?_).symm
    simp only [hyPolar, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul] at hx hy hz ⊢
    norm_cast
    simp only [nsmul_eq_mul] at hx hy ⊢
    push_cast
    linear_combination 2 * hx + 2 * hy + 4 * N ^ 2 * hz
  · obtain ⟨b, hb⟩ := exists_nonzero_half_translate Y.hFinMod 0
    obtain ⟨a, ha⟩ := exists_nsmul_preimage two_ne_zero (hpq2 b)
    exact hb (by rw [ha]; simp [algebraicThetaTranslate, (map_eq_zero e).1 ((value a).symm.trans (congrFun z _)), -nsmul_eq_mul])
  obtain ⟨N, N₀, hN⟩ := RationalLattice.exists_int_matrix_multiple a
  obtain ⟨U, act, h⟩ := law σ N₀
  refine ⟨2 * N, by positivity, fun a' ha => ?_⟩
  obtain ⟨hBase63, l, hl, rfl⟩ := h _ _ hN ha
  obtain ⟨x, hx⟩ := ratSymp_integral_of_mem_lattice hl hBase63
  rw [value, hs, (act.2 _ (nsmul_mem_lattice_of_dvd2 (dvd_mul_right _ _) (smul_comm 2 N a ▸ nsmul_mem hN 2))).1, map_nsmul, ← value,
    ← congrFun (form.2 _ (nsmul_mem hl (2 * N))) (withTensor (U a)), translateWitt, withTensor_add, PiIExponential.ex_eq_of_sub_even (t := 0) (4 * x), PiIExponential.ex_zero,
    one_mul]
  replace hx := (sym_withTensor _ _).trans (congrArg _ hx)
  rw [withTensor_nsmul, PiIExponential.sym_smul_right] at hx
  rw [withTensor_nsmul, PiIExponential.sym_smul_left]
  norm_cast
  push_cast at hx ⊢
  linear_combination 8 * hx

theorem stabilizer_index_le_finrank :
    (AbelianVarietyGalois.Invariant2 (e '' K)).index ≠ 0 ∧ (AbelianVarietyGalois.Invariant2 (e '' K)).index ≤ Module.finrank ℚ K := by
  have inj : Function.Injective fun q : RingAut ℂ ⧸ AbelianVarietyGalois.Invariant2 (e '' K) =>
      (q.out : ℂ →+* ℂ).comp (e.comp (algebraMap K AlgNumbers)) := fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact q.out.symm_apply_eq.2 (RingHom.congr_fun h ⟨z, hz⟩).symm
  have := Finite.of_injective _ inj
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ inj).trans_eq
    (Nat.card_eq_fintype_card.trans (NumberField.Embeddings.card K ℂ))⟩

theorem torsion_reduction_to_theta_systems : TorsionReductionToThetaSystems := by
  refine ⟨fun t => (8 ^ (2 * t)).factorial * (t * 16), by fun_prop, fun t K _ A ht => ?_⟩
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  obtain ⟨_, _, X, π, k⟩ := exists_ab_presentation (g := AbelianVarietyGalois.dim A) (model5 A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := exists_uniform_residues (n := Fin (8 * AbelianVarietyGalois.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, hK1Spec, -⟩ := exists_root_of_unity_field (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have hEightNe : (8 : ℕ) ≠ 0 := by norm_num
  have fin := GeometricPointStabilizers.finite_geometric_torsion Torsion5.geometric_divisibility_and_torsion (model5 A) hEightNe
  obtain ⟨L, _, le₂, hL2Spec, fix⟩ := exists_torsion_field_degree_bound
    ((DistribMulAction.toAddMonoidEnd (absoluteGaloisGroup K) (Hypotheses.GeometricPoint2 (model5 A))).comp (AbelianVarietyArithmetic.upper_companion le₁)) fin
    ((Torsion5.geometric_divisibility_and_torsion _ (model5 A) _ hEightNe).2.le.trans (Nat.pow_le_pow_right hEightNe.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht)))) ((GeometricPointStabilizers.exists_common_finite_support fin).imp fun S k γ => k (AbelianVarietyArithmetic.upper_companion le₁ γ))
  obtain ⟨Y, -, hY, -⟩ := z.exists_extension3 (le₁.trans le₂) fun γ => lift _ ⟨(fix (AbelianVarietyArithmetic.upper_companion le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, hZSpec, fibreInterpInt⟩ := exists_theta_system Y
  choose! a ha using k.jet_block_map_eq_top
  refine ⟨_, Z, stabilizer_index_le_finrank.1, stabilizer_index_le_finrank.2.trans (hL2Spec.trans (Nat.mul_le_mul_left _ (hK1Spec.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P => ψ (a P))
      (fun P hP => fibreInterpInt _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, hZSpec, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end PeriodLatticeRealization
