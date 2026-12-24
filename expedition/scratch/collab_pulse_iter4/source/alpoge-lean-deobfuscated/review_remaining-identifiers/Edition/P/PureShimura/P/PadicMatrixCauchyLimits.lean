/- Reading edition
Shows l-adically convergent matrix sequences have limits, and that a sequence whose terms
agree modulo increasing powers of l admits a limit within those powers.
-/

import P.PureShimura.G.GaloisKernelsAndSpectrumCounts
import P.PureShimura.P.PadicLimitsOfIntegerSequences

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound.B
open Matrix NumberField Module L PadicLevelBounds.AdelicCongruence
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Val RationalPeriodMap Place2 padicVal)
open SubdataAndModularForms (hMem8)
open Filter Topology
variable {n l : ℕ} [Fact l.Prime]
theorem special_sets_and_minimal_closure {f : ℕ → ℚ_[l]} {x : ℚ_[l]} (h : ∀ j, ‖x - f j‖ ≤ ‖(l : ℚ_[l])‖ ^ j) : Tendsto f atTop (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => (norm_sub_rev _ _).trans_le (h j))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one))
theorem zilber_pink_main {T : ℕ → SquareMatrix n ℚ_[l]} {X} (h : ∀ j, EntriesBounded2 (‖(l : ℚ_[l])‖ ^ j) (X - T j)) : Tendsto T atTop (𝓝 X) :=
  tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => special_sets_and_minimal_closure fun j => h j a b
theorem exists_limit_of_padic_cauchy {T : ℕ → SquareMatrix n ℚ_[l]} (h : ∀ i j, i ≤ j → EntriesBounded2 (‖(l : ℚ_[l])‖ ^ i) (T i - T j)) : ∃ W, ∀ i, EntriesBounded2 (‖(l : ℚ_[l])‖ ^ i) (W - T i) := by
  choose W t using fun a b => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun i => T i a b) _ 1 Padic.norm_p_lt_one
    fun i => by rw [dist_eq_norm, one_mul]; exact h i _ i.le_succ a b)
  exact ⟨W, fun i a b => le_of_tendsto ((t a b).sub_const _).norm (eventually_atTop.2 ⟨i, fun j e => (norm_sub_rev _ _).trans_le (h i j e a b)⟩)⟩
theorem main_step_holds : LocalAlignmentMatrices := fun D C k y R σ p v r₀ γ c E e x w 𝔱 δ₀ δ hDeltaProp mk hIgnore l _ o => by
  have co := (Nat.coprime_primes Fact.out v.hp.1).2 o
  have lv : ∀ j, logT p (3 * l ^ j) := fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
    ((Nat.coprime_primes Nat.prime_three v.hp.1).2 hDeltaProp.ne).mul_left (co.pow_left j)⟩
  have hNormPow : ∀ j, ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ ≤ ‖(l : ℚ_[l])‖ ^ j := fun j => (padic_norm_natCast_anti_dvd (dvd_mul_left _ _)).trans_eq (by simp)
  let φ : SquareMatrix D.n ℤ →+* SquareMatrix D.n ℚ_[l] := (Rat.castHom _).mapMatrix.comp (Int.castRingHom ℚ).mapMatrix
  have bi : ∀ A, RationalPeriodMap (padicVal l) 1 (φ A) := fun A i j => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
  have cg : ∀ M M', logT p M → logT p M' → M ∣ M' → RationalPeriodMap (padicVal l) ‖(M : ℚ_[l])‖ (φ (w M).1 - φ (w M').1) := fun M M' a b d =>
    (sameValueAt_iff_padic a.1).1 ((hIgnore.action_entry_compatible M a).2 M' b d) l
  have c1 := fun i j (h : i ≤ j) => entry_bound_mono (cg _ _ (lv i) (lv j) (mul_dvd_mul_left 3 (pow_dvd_pow l h))) (hNormPow i)
  obtain ⟨W, hW⟩ := exists_limit_of_padic_cauchy c1
  obtain ⟨W', hW'⟩ := exists_limit_of_padic_cauchy (T := fun j => φ (w (3 * l ^ j))⁻¹.1) fun i j h => by
    have := ((bi (w (3 * l ^ i))⁻¹.1).mul (entry_bound_neg (c1 i j h)) one_pos.le (by positivity)).mul (bi (w (3 * l ^ j))⁻¹.1) (by positivity) one_pos.le
    rwa [one_mul, mul_one, neg_sub, mul_sub, sub_mul, mul_assoc, ← map_mul, ← map_mul φ _ (w _).1, Units.mul_inv, Units.inv_mul, map_one,
      mul_one, one_mul] at this
  have a := zilber_pink_main hW
  have g : Tendsto (fun j => φ (γ (3 * l ^ j))) atTop (𝓝 (R.ϱ l σ)) := zilber_pink_main fun j => entry_bound_mono (v := padicVal l) ((R.lim σ γ mk l).2 _ (lv j).1) (hNormPow j)
  have i : W * W' = 1 := tendsto_nhds_unique (a.mul (zilber_pink_main hW')) (tendsto_const_nhds.congr fun j => by rw [← map_mul, Units.mul_inv, map_one])
  have b : ∀ {W : SquareMatrix D.n ℚ_[l]} {A}, EntriesBounded2 (‖(l : ℚ_[l])‖ ^ 0) (W - φ A) → EntriesBounded2 1 W := fun {W A} h =>
    sub_add_cancel W (φ A) ▸ RationalPeriodMap.add (v := padicVal l) h (bi A)
  have q := fun j => mem_G_iff.1 (local_image_mem_aut ((mem_principalCongruence_iff2 three_pos dvd_rfl).1 ⟨_, (hIgnore.action_entry_compatible _ (lv j)).1, rfl⟩).1 l)
  have mv : ∀ {T : ℕ → SquareMatrix D.n ℚ_[l]} {X} (z : Vec2 D.n ℚ_[l]), Tendsto T atTop (𝓝 X) → Tendsto (fun j => T j *ᵥ z) atTop (𝓝 (X *ᵥ z)) :=
    fun z h => ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp h
  refine ⟨W, fun M m => ?_, ⟨⟨.of_mul_eq_one _ i, fun z => tendsto_nhds_unique (a.mul_const _) (((((adLinear D.L ℚ_[l]).continuous_of_finiteDimensional.tendsto
    _).comp (mv z a)).mul a).congr fun j => ((q j).1 z).symm)⟩, b (hW 0), inv_eq_right_inv i ▸ b (hW' 0)⟩, fun ω h => tendsto_nhds_unique
      (a.mul_const _) ((a.const_mul _).congr fun j => (q j).2 _ (map_commute_ad (Rat.castHom ℚ_[l]) h)), sub_eq_zero.1 (tendsto_nhds_unique
        ((a.mul_const _).sub ((g.pow _).mul a)) (zilber_pink_main fun j => ?_)), fun z h => PadicLevelBounds.HasTaggedMatrixLimit.span_cast_le_of_int (K := ℚ_[l]) (P := ((R.ϱ l σ).mulVecLin ∘ₗ
          W.mulVecLin).eqLocus W.mulVecLin) (fun z h => ?_) (Submodule.subset_span ⟨z, h, rfl⟩)⟩
  · have u := lv (M.factorization l)
    have u' : logT p (3 * l ^ M.factorization l * M) := ⟨mul_pos u.1 m.1, m.2.1.mul_left _, u.2.2.mul_left m.2.2⟩
    have s : ‖(l : ℚ_[l])‖ ^ M.factorization l = ‖(M : ℚ_[l])‖ := by rw [norm_natCast_eq_inv_pow m.1, Padic.norm_p, inv_pow]
    have := (RationalPeriodMap.add (v := padicVal l) (s ▸ hW _) (entry_bound_mono (cg _ _ u u' (dvd_mul_right _ _)) ((hNormPow _).trans_eq s))).add
      (entry_bound_neg (cg _ _ m u' (dvd_mul_left _ _)))
    rwa [sub_add_sub_cancel, neg_sub, sub_add_sub_cancel] at this
  · obtain ⟨s, A, h⟩ := hIgnore.frob.2.2.2.2.2.2.2 _ (lv j)
    have := entry_bound_neg (entry_bound_mono (entry_bound_sub_one_of_congruent ⟨s, A, (congrArg _ (add_sub_cancel_right _ 1)).trans h⟩ co) (hNormPow j))
    rw [map_sub_one3, add_sub_cancel_right, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_pow] at this
    rw [zero_sub, ← map_pow φ, ← map_mul φ]
    exact this
  · refine (mulVec_mulVec _ _ _).trans (sub_eq_zero.1 (tendsto_nhds_unique ((mv _ (g.mul a)).sub (mv _ a))
      (tendsto_pi_nhds.2 fun s => special_sets_and_minimal_closure fun j => le_trans (le_of_eq ?_) ((PadicLevelBounds.HasTaggedMatrixLimit.auxNode (hIgnore.fix _ (lv j) z h s)).trans (hNormPow j)))))
    rw [Pi.zero_apply, zero_sub, norm_neg, ← map_mul, mulVec_mulVec]
    simp [φ, mulVec, dotProduct, PadicLevelBounds.HasTaggedMatrixLimit.augmentedCoords]
end PureShimura2.EffectiveLieBound.B
