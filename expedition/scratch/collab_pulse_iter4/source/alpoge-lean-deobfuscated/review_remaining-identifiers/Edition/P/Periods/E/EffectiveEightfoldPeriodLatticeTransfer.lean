/- Reading edition
Combines level-thirty-two degree and discriminant bounds to transfer bounded lattice
properties through an eightfold period construction and its fourfold enlargement.
-/

import P.Periods.F.FourfoldPeriodLatticeTransfer
import P.Periods.P.PolarizationsOnPeriodLatticeRetracts
import P.Periods.E.ExplicitThetaHeightAndPeriodTransfers
import P.AdditionalResults.E.EightfoldUniformizationWithRetraction
import P.AdditionalResults.U.UniformResidueFieldBounds
import P.AdditionalResults.G.GaloisActionOnLevelFourCoords

namespace PeriodLatticeRealization

open FieldOfDefinitionBounds AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module diagonalEqualizer diagonalEqualizer.stepFiber NumberField

theorem exists_refined_uniform_residues {K M : ComplexSubfield} [NumberField K] [NumberField M] {A : AbelianVariety3 K} {e ε g l h}
    {X : Ab M e ε (Fin g)} {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {W : Matrix (Fin h) (Fin h) ℂ} {φ : Fin 8 → _}
    (z : IsLevelStructure X π W φ l) : ∃ ψ : Fin 4 × Fin 8 → _, IsLevelStructure X π (fourfoldBlockDiagonal W) ψ l ∧ ∀ γ, HasCompatibleGaloisLift ε π φ γ → HasCompatibleGaloisLift ε π ψ γ := by
  let q := fourBlockIndexEquiv h
  have rr : ∀ a, reindexRat q.symm (reindexRat q a) = a := reindex_rat_symm_cancel q.symm
  have l₁ : IsPeriodLinear (fourfoldBlockDiagonal W) (blockDiagonal' fun _ : Fin 4 => W) (reindexRat q.symm) := by
    simpa [fourfoldBlockDiagonal, q] using period_compat_submatrix_equiv q.symm (fourfoldBlockDiagonal W)
  have mem : ∀ a ∈ Torsion5.intLattice _, ∀ k, blockProj k (reindexRat q.symm a) ∈ Torsion5.intLattice _ := fun a o => mem_intLattice_iff_blocks.1 (reindex_rat_mem_lattice q.symm o)
  refine ⟨fun x => φ x.2 ∘ₗ blockProj x.1 ∘ₗ reindexRat q.symm, ⟨z.exists_model_with_given_periods, siegel_reindex q (siegel_blockDiagonal fun _ => z.sg), ⟨fun x => period_compatible_comp
    (period_compatible_comp l₁ (period_compatible_proj x.1)) (z.iso.lin x.2), fun a b => ?_, z.iso.3, fun x a o => z.iso.4 _ _ (mem a o _)⟩,
    fun x => ?_, fun a o => ?_, fun a o x => z.up _ (mem a o _) _⟩, fun γ ⟨f, c, c0, k⟩ => ⟨f, c, c0, fun N U d u => ?_⟩⟩
  · rw [Fintype.sum_prod_type, ← rat_pairing_reindex q.symm a b, ratSymp_eq_sum_blocks]
    exact Finset.sum_congr rfl fun k _ => z.iso.2 _ _
  · choose a ha using fun k => z.jet_block_map_eq_top fun i => x (k, i)
    exact ⟨reindexRat q (ratCharOfBlocks a), fun y => (congrArg (fun b => φ y.2 (blockProj y.1 b)) (rr _)).trans (ha y.1 y.2)⟩
  · simpa only [reindex_rat_symm_cancel] using reindex_rat_mem_lattice q (mem_intLattice_iff_blocks.2 fun k => z.low (blockProj k (reindexRat q.symm a)) fun i => o (k, i))
  obtain ⟨U', u₁, hU⟩ := k N U d u
  refine ⟨reindexRat q ∘ₗ blockEndomorphism (fun _ => U') ∘ₗ reindexRat q.symm, fun x a => ?_, fun a o => ?_⟩
  · simp only [LinearMap.comp_apply, rr, proj_block_map, u₁]
  · have := reindex_rat_mem_lattice q ((mem_intLattice_iff_blocks (a := blockEndomorphism (fun _ => U') (reindexRat q.symm a) - reindexRat q.symm a)).2 fun k => by
      rw [map_sub, proj_block_map]
      exact hU _ (by simpa only [map_nsmul] using mem _ o k))
    rwa [map_sub, reindex_rat_symm_cancel] at this

theorem natAbs_le_three_pow_of_log_bound {a b : ℤ} {d n τ : ℕ} {s : ℝ} (h : d ≤ n ∧ a.natAbs ≤ n) (hs : s ≤ d * n.factorial)
    (k : Real.log |(b : ℝ)| ≤ τ * (s + Real.log |(a : ℝ)| + 1)) : b.natAbs ≤ 3 ^ (τ * (n * n.factorial + n + 1)) := by
  have d₁ : Real.log |(a : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h.2)
  have d₂ : (d : ℝ) ≤ n := Nat.cast_le.2 h.1
  have := Real.le_exp_of_log_le (k.trans (show _ ≤ ((τ * (n * n.factorial + n + 1) : ℕ) : ℝ) by
    push_cast
    gcongr
    exact hs.trans (by gcongr)))
  rw [← Real.exp_one_pow, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _)

theorem exists_realization {K L : ComplexSubfield} [NumberField K] [NumberField L] {e ε g n} (Y : Ab K e ε (Fin g)) (le : K ≤ L)
    (fix : ∀ γ : absoluteGaloisGroup L, FixesTorsion Y.Φ (AbelianVarietyArithmetic.upper_companion le γ) 32) (hL : finrank ℚ L ≤ n ∧ (discr L).natAbs ≤ n) (hg : g ≤ n)
    (exists_two_power_torsion_fixed : ∀ (w : FinitePlace6 L) (E : CoordinateRankEmbedding w) (γ : absoluteGaloisGroup L), n < E.p → ActsByResiduePower E.e 1 γ.1 → ∀ m, ¬ E.p ∣ m →
      FixesTorsion Y.Φ (AbelianVarietyArithmetic.upper_companion le γ) m) {P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop} (hP : HoldsForBoundedPeriodLattices n P) :
    ∃ Λ, P Λ ∧ ComplexLinearlyEquivalent Λ (periodLattice3 Y.Ω) := by
  obtain ⟨B, c, v, ρ, b₁, -, inj, b₂, b₃⟩ := RowIndex.exists_abelian_variety_uniformization (Φ := Y.Φ.comp (AbelianVarietyArithmetic.upper_companion le)) Y.hFinMod fun γ a _ o => by
    obtain ⟨c, q⟩ := stepFiber.galois_coord_proportional_of_fixes Y (fix γ) o
    obtain ⟨s, -, hs⟩ := RowIndex.level_four_eq_smul_embedded_values Y.hFinMod a
    refine ⟨c, fun c0 => (RowIndex.tor Y.hFinMod).ne _ (hs.trans (smul_eq_zero_of_right _ (funext fun b => ?_))), funext q⟩
    have := q b
    rw [c0, zero_mul, map_eq_zero] at this
    exact (congrArg e this).trans e.map_zero
  obtain rfl : Hypotheses.dim B = g := (b₁.dim (RowIndex.tor Y.hFinMod)).trans (by simp)
  obtain ⟨a⟩ := exists_uniformization_coordinates L B
  obtain ⟨r, hr⟩ := a.exp (e.comp (algebraMap L AlgNumbers))
  obtain ⟨T, hT⟩ := b₁.exp (RowIndex.tor Y.hFinMod) hr
  refine ⟨r.ker, hP L ⟨B.X, B.grp, B.proper, B.integral⟩ _ a.U a.t r hL hg (fun w E lt γ ⟨F, h⟩ m R o y => ?_)
    ⟨hr.1, hr.2, hr.3, hr.4⟩, T.toLinearEquiv, fun y => ?_⟩
  · let F' : CoordinateRankEmbedding w := ⟨F.p, F.e, F.above⟩
    have nd : ¬ F.p ∣ m := fun c => o ((F'.place_divides_iff_prime_dvd _).2 (Int.natCast_dvd_natCast.2 c))
    have eq : F.p = E.p := (Nat.prime_dvd_prime_iff_eq F.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
      ((F'.place_divides_iff_prime_dvd _).1 ((CoordinateRankEmbedding.place_divides_iff_prime_dvd ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
    obtain ⟨s, hs⟩ := b₂ R (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero fun c => nd (c ▸ dvd_zero _), y⟩)
    subst hs
    refine (b₃ γ s).symm.trans (congrArg ρ (exists_two_power_torsion_fixed w F' γ (lt.trans_eq eq.symm) h _ nd s (inj ?_)))
    rw [map_nsmul, map_zero]
    exact y
  rw [AddMonoidHom.mem_ker, hT, ← AddMonoidHom.mem_ker, b₁.ker]
  exact ⟨fun ⟨m, o⟩ => ⟨(m ∘ .inl, m ∘ .inr), .trans (by simp [fromCols_mulVec, Transcendence.K.remaining_condition]; rfl) o⟩,
    fun ⟨m, o⟩ => ⟨Sum.elim m.1 m.2, .trans (by simp [fromCols_mulVec, Transcendence.K.remaining_condition]; rfl) o⟩⟩

def levelThirtyTwoDegreeBound (n : ℕ) : ℕ := (32 ^ (2 * (32 * n))).factorial * ((8 ^ (2 * n)).factorial * (n * 16)) + (32 * n + 2)

theorem effective_eightfold_lattice_transfer : EffectiveFourfoldLatticeTransfer := by
  have hc : Computable levelThirtyTwoDegreeBound := by
    unfold levelThirtyTwoDegreeBound
    fun_prop
  have ht := computable_selfPowerBound
  refine ⟨fun n => levelThirtyTwoDegreeBound n + 3 ^ (selfPowerBound (levelThirtyTwoDegreeBound n) * (n * n.factorial + n + 1)), by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  beta_reduce
  obtain ⟨e, rfl⟩ : ∃ e : AlgNumbers →+* ℂ, e.comp (algebraMap K AlgNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  obtain ⟨_, _, X, π, k⟩ := exists_ab_presentation (g := AbelianVarietyGalois.dim A) (model5 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, hFactor1, hFactor2, hFactor3⟩ := exists_triangular_factorization (n := Fin (8 * AbelianVarietyGalois.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, Q, p₁, p₂, p₃⟩ := uniformization_of_period_retraction k z.sg z₂ z₃ hFactor2 hFactor1 hFactor3 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  have : DiscreteTopology u.ker := (exponential_kernel_is_lattice K (model5 A) U t _ u ⟨x.1, x.2, x.3, x.4⟩).1
  have hKerCountable : Countable u.ker := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have hQNMul : Q * N = 1 := mul_eq_one_of_sub_mem_countable (Λ := u.ker) hKerCountable fun v =>
    (u.map_sub _ _).trans (sub_eq_zero.2 (p₁ v))
  refine ⟨W, ⟨z.sg, N, Q, hQNMul, fun _ ⟨m, o⟩ => o ▸ p₂ m,
    fun v => (p₃ v).trans (exists_congr fun _ => eq_comm)⟩, fun P hP => ?_⟩
  obtain ⟨φ', z', hz⟩ := exists_refined_uniform_residues z
  have hEpsPow : ε (1 / 8) ^ 16 = 1 := e.injective (by
    rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, hZetaAux, hK1Spec⟩ := exists_root_of_unity_field (K := K) (by norm_num) hEpsPow
  have hEightNe : (8 : ℕ) ≠ 0 := by norm_num
  have h32 : (32 : ℕ) ≠ 0 := by norm_num
  have fin := GeometricPointStabilizers.finite_geometric_torsion Torsion5.geometric_divisibility_and_torsion (model5 A) hEightNe
  obtain ⟨K₂, _, le₂, hK2Spec, hK2Bound⟩ := exists_torsion_field_degree_bound
    ((DistribMulAction.toAddMonoidEnd (absoluteGaloisGroup K) (Hypotheses.GeometricPoint2 (model5 A))).comp (AbelianVarietyArithmetic.upper_companion le₁)) fin
    ((Torsion5.geometric_divisibility_and_torsion _ (model5 A) _ hEightNe).2.le.trans (Nat.pow_le_pow_right hEightNe.bot_lt (Nat.mul_le_mul_left 2 hA)))
    ((GeometricPointStabilizers.exists_common_finite_support fin).imp fun S k γ => k (AbelianVarietyArithmetic.upper_companion le₁ γ))
  obtain ⟨Y, hYMem, hY⟩ := exists_model_of_compatible_data z' (le₁.trans le₂) fun γ =>
    hz _ (z₁ _ ⟨(hK2Bound (AbelianVarietyArithmetic.upper_companion le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩)
  obtain ⟨L, _, hTorsionSub, hDegreeLe, hLSpec⟩ := exists_torsion_field_degree_bound Y.Φ (quotient_torsion_finite_and_card_le h32).1 ((quotient_torsion_finite_and_card_le h32).2.trans
    (Nat.pow_le_pow_right h32.bot_lt (show _ ≤ 2 * (32 * n) by omega))) (Y.mollify.cont _ h32)
  have deg : finrank ℚ L ≤ levelThirtyTwoDegreeBound n := (hDegreeLe.trans (Nat.mul_le_mul_left _ (hK2Spec.trans
    (Nat.mul_le_mul_left _ (hZetaAux.trans (Nat.mul_le_mul_right _ hK.1)))))).trans le_self_add
  have hNBound : 32 * n + 2 ≤ levelThirtyTwoDegreeBound n := le_add_self
  have hBound {w : FinitePlace6 K} (E : CoordinateRankEmbedding w) (lt : n < E.p) {γ : absoluteGaloisGroup K} (h : ActsByResiduePower E.e 1 γ.1) (a : ℕ) (R : Hypotheses.GeometricPoint2 (model5 A))
      (c : ¬ E.p ∣ a) : a • R = 0 → γ • R = R := good w ⟨E.p, E.e, E.above⟩ lt γ ⟨⟨E.p, E.e, E.above⟩, h⟩ a R
    fun d => c (Int.natCast_dvd_natCast.1 ((E.place_divides_iff_prime_dvd _).1 d))
  obtain ⟨S, s₁, s₂⟩ := exists_effective_form K n
  have hDegKey := log_discr_le_towerConst deg S fun w hw hf γ ⟨F, h⟩ => by
    let E : CoordinateRankEmbedding w := ⟨F.p, F.e, F.above⟩
    have odd (j : ℕ) : ¬ E.p ∣ 2 ^ j := fun c => hf ((E.place_divides_iff_prime_dvd _).2 (Int.natCast_dvd_natCast.2
      ((E.prime.out.dvd_of_dvd_pow c).trans (Nat.dvd_factorial two_pos (by omega)))))
    have h₁ := hK1Spec γ (Inertia3.inertia_fixes_root_of_unity E (fun d => odd 4 (Int.natCast_dvd_natCast.1 ((E.place_divides_iff_prime_dvd _).1 d))) h hEpsPow)
    have h₂ := (hK2Bound ⟨γ.1, h₁⟩).2 fun R => hBound E (s₁ w hw F) h _ R (odd 3)
    exact (hLSpec ⟨γ.1, h₂⟩).2 (hY ⟨γ.1, h₂⟩ _ E.prime.out (hBound E (s₁ w hw F) h) _ (odd 5))
  exact hYMem ▸ exists_realization Y hTorsionSub (fun γ => (hLSpec (AbelianVarietyArithmetic.upper_companion hTorsionSub γ)).1 γ.2) ⟨deg.trans le_self_add,
    le_add_left (natAbs_le_three_pow_of_log_bound hK s₂ hDegKey)⟩ (le_add_right (le_trans (by omega) hNBound)) (fun w E γ lt h =>
      hY (AbelianVarietyArithmetic.upper_companion hTorsionSub γ) _ E.prime.out (hBound (w := ArithmeticAuxiliaries.embeddingPrime (E.e.comp (algebraMap K AlgNumbers))) ⟨E.p, E.e, fun _ => Iff.rfl⟩
        (lt_of_le_of_lt (le_add_right (le_trans (by omega) hNBound)) lt) h)) hP

end PeriodLatticeRealization
