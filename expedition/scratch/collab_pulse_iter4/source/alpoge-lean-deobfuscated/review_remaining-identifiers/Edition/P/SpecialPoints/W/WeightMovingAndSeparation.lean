/- Reading edition
Finds integer shifts separating a point from distant ones, bounds bracket terms, and uses
Galois separation to move weights of a structure one reflection at a time with bounded
growth.
-/

import P.SpecialPoints.N.NumberFieldHeightBounds
import P.SpecialPoints.R.RootSpaceDecompositionBounds
import P.PureShimura.P.PellScaledGadgetConjugation
import P.PureShimura.W.WeightRelocationAndAffineLift

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2
open PureShimura2 Matrix Finset AlgebraicHeight K K.P PureShimura2.L PureShimura2.LT.A
open PureShimura2.Lie (RationalSlTwoFrame IsSpecialPoint wronskianDet2)
open PureShimura2.Top (TriBits)

theorem exists_int_separating_shift {N M : ℝ} (t₀ : ℝ) (h : 2 ≤ N) (e : M = 2 * N ^ 3) : ∃ a : ℤ, |(a : ℝ)| ≤ M * |t₀| + 1 ∧
    (∀ κ, 1 ≤ N * κ → 1 < κ * (N / (M * t₀ - a)) ^ 2) ∧ ∀ t κ, |κ| ≤ N → 1 ≤ N * |t - t₀| → |κ * (N / (M * t - a)) ^ 2| < 1 := by
  obtain ⟨a, a1, a2⟩ : ∃ a : ℤ, -1 ≤ M * t₀ - a ∧ M * t₀ - a < 0 := ⟨⌊M * t₀⌋ + 1, by
    push_cast; linarith [Int.floor_le (M * t₀)], by push_cast; linarith [Int.lt_floor_add_one (M * t₀)]⟩
  have hNPos : 0 < N := by linarith
  have p : 0 < M := by rw [e]; positivity
  refine ⟨a, ?_, fun κ k => ?_, fun t κ k d => ?_⟩
  · have u := abs_mul M t₀
    rw [abs_of_pos p] at u
    exact abs_le.2 ⟨by linarith [neg_abs_le (M * t₀)], by linarith [le_abs_self (M * t₀)]⟩
  · rw [div_pow, ← mul_div_assoc, one_lt_div (sq_pos_of_ne_zero a2.ne)]
    generalize M * t₀ - a = u at a1 a2
    nlinarith [mul_le_mul_of_nonneg_right k hNPos.le]
  · have u := abs_sub_abs_le_abs_sub (M * (t - t₀)) (-(M * t₀ - a))
    rw [abs_mul, abs_of_pos p, abs_of_pos (neg_pos.2 a2), show M * (t - t₀) - -(M * t₀ - a) = M * t - a by ring] at u
    have v : 2 * N ^ 2 ≤ M * |t - t₀| := by rw [e]; nlinarith [mul_le_mul_of_nonneg_left d (sq_nonneg N)]
    have f := pow_le_pow_left₀ (sq_nonneg N) (by nlinarith : N ^ 2 ≤ |M * t - a|) 2
    rw [sq_abs] at f
    have g : |κ| * N ^ 2 < (M * t - a) ^ 2 :=
      ((mul_lt_mul_of_pos_right (k.trans_lt (by nlinarith : N < N ^ 2)) (by positivity)).trans_eq (sq _).symm).trans_le f
    rw [abs_mul, abs_sq, div_pow, ← mul_div_assoc]
    exact (div_lt_one (lt_of_le_of_lt (by positivity) g)).2 g
theorem diagonal_equalizer_stable {α : Type} {S : ℕ → Set α} (B : Finset α) (m : ∀ k, S k ⊆ S (k + 1)) (h : ∀ k, S k ⊆ B) : ∃ k ≤ #B, S (k + 1) ⊆ S k := by
  by_contra! a
  have : ∀ k ≤ #B + 1, k ≤ (S k).ncard := fun k => k.rec (fun _ => Nat.zero_le _) fun k u l =>
    (u (by omega)).trans_lt (Set.ncard_lt_ncard ⟨m k, a k (by omega)⟩ (B.finite_toSet.subset (h _)))
  have := (this _ le_rfl).trans ((Set.ncard_le_ncard (h _) B.finite_toSet).trans_eq (Set.ncard_coe_finset B))
  omega

variable {s : K.Sc} {j n r : ℕ} {L : LieLattice2 n} {E : TriBits} {A : IntSquareMatrix r} {J : Vec2 n ℝ} {θ : ℂ} {F G : Sc}
theorem hNearlyUniform (c : Small2 L (s.affineLineGrading 0)) {w v : Vec2 n ℂ} (a : IsIrreducibleClosed (s.affineLineGrading j) w) (b : IsIrreducibleClosed (s.affineLineGrading j) v) : IsIrreducibleClosed (s.affineLineGrading (j + 10)) (X L w v) := fun k =>
  bracket2 (up (bracket2 (up (b k)) (RootSpaces.hBEstimate2 c a b k))) (segmentProfile (bounded_inv (natCast_has_bounded_annihilator (c := 2) (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods _)))) (RootSpaces.hBEstimate2 c (fun i => up (a i)) (RootSpaces.hBEstimate2 c a b) k))
section
variable (cm : IsSpecialPoint E) (hThetaMem19 : θ ∈ E) (hStarFixed : star θ = θ) (hFlagWeights2 : flagWeightsSatisfy (s.affineLineGrading 0) θ)
include cm hThetaMem19 hStarFixed hFlagWeights2
theorem exists_dominant_real_multiplier (σ : IsIntegralAutomorph) {c : ℂ} (hCompat7 : c ∈ E) (cr : star c = c) (c0 : flagWeightsSatisfy (s.affineLineGrading j) c) : ∃ x ∈ E, star x = x ∧ flagWeightsSatisfy (s.affineLineGrading (j + 7)) x ∧
    (0 < (σ c).re → 1 < (σ c).re * (σ x).re ^ 2) ∧ ∀ ρ : IsIntegralAutomorph, ρ θ ≠ σ θ → |(ρ c).re * (ρ x).re ^ 2| < 1 := by
  obtain ⟨N, hN⟩ : ∃ N, N = s.affineLineGrading (j + 2) + 1 := ⟨_, rfl⟩
  have hRootBound : ∀ (z : ℂ) (t : ℝ), t = z → flagWeightsSatisfy (s.affineLineGrading (j + 2)) z → |t| ≤ N ∧ (z ≠ 0 → 1 ≤ N * |t|) := by
    rintro _ t rfl u
    have := EqualityExpansion.algebraic_height_properties _ _ u
    rw [Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_succ, Nat.succ_eq_add_one, ← hN] at this
    exact ⟨this.1, this.2.1⟩
  have N2 : 4 ≤ s.affineLineGrading (j + 2) := eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods _)
  have q : 2 * N ^ 3 * N + 1 ≤ s.affineLineGrading (j + 3) := le_trans (by
    nlinarith [N.zero_le, (N ^ 2).zero_le, (N ^ 3).zero_le, (N ^ 4).zero_le, (N ^ 5).zero_le])
    ((twice_pow_le (a := N + 1) (b := 5) (by omega) (by omega)).trans (s.intStep (j + 2) 1))
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * N ^ 3 := ⟨_, rfl⟩
  have hPerEmbedding := fun ρ => re_cast_galois_of_star_fixed cm ρ hThetaMem19 hStarFixed
  have rc := fun ρ : IsIntegralAutomorph => hRootBound _ _ (re_cast_galois_of_star_fixed cm ρ hCompat7 cr) (up (height_bound_map ρ.toRingHom c0))
  obtain ⟨a, a1, a2, a3⟩ := exists_int_separating_shift (N := N) (M := M) (σ θ).re (by exact_mod_cast (by omega : 2 ≤ N)) (by exact_mod_cast hM)
  have M0 : 0 < M := hM ▸ Nat.mul_pos two_pos (Nat.pow_pos (by omega))
  rw [← hM] at q
  have k : ∀ ρ : IsIntegralAutomorph, (ρ (N / (M * θ - a))).re = N / (M * (ρ θ).re - a) := fun ρ => by
    rw [map_div₀, map_sub, map_mul, map_natCast, map_natCast, map_intCast, ← hPerEmbedding]; norm_cast
  refine ⟨N / (M * θ - a), div_mem (natCast_mem E N) (sub_mem (mul_mem (natCast_mem E M) hThetaMem19) (intCast_mem E a)), by simp [hStarFixed],
    segmentProfile (up (natCast_has_bounded_annihilator (j := j + 3) (by nlinarith))) (bounded_inv (hbStep (segmentProfile (natCast_has_bounded_annihilator (j := j + 3) (by nlinarith)) (up hFlagWeights2)) (up (traceOrthogonalCenter (j := j + 3) ?_)))),
    fun p => ?_, fun ρ d => ?_⟩
  · have := a1.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hRootBound _ _ (hPerEmbedding σ) (up (height_bound_map σ.toRingHom hFlagWeights2))).1 M.cast_nonneg) 1)
    exact le_trans (by exact_mod_cast this) (Int.ofNat_le.2 q)
  · rw [k]; exact a2 _ (abs_of_pos p ▸ (rc σ).2 fun z => p.ne' (congrArg Complex.re z))
  · rw [k]
    exact a3 _ _ (rc ρ).1 ((hRootBound (ρ θ - σ θ) _ (by rw [Complex.ofReal_sub, hPerEmbedding, hPerEmbedding]) (hbStep (up (height_bound_map ρ.toRingHom hFlagWeights2))
      (up (height_bound_map σ.toRingHom hFlagWeights2)))).2 (sub_ne_zero.2 d))
theorem exists_reflected_frame_at_place (hThetaSeparates : ∀ σ ρ : IsIntegralAutomorph, σ θ = ρ θ → LT.A.Place2 E σ ρ) (c : Small2 L (s.affineLineGrading 0)) (hIndexJ : J ∈ periodPoints2 L) (P : RationalSlTwoFrame L J E A ⊤) (f : P.IsGaloisCompatible2)
    (h : ∀ i, IsIrreducibleClosed (s.affineLineGrading j) (P.e i) ∧ IsIrreducibleClosed (s.affineLineGrading j) (P.f i)) (σ₀ : IsIntegralAutomorph) (i : Fin r) : ∃ J' ∈ hermitianDomain2 L J, ∃ P' : RationalSlTwoFrame L J' E A ⊤, P'.IsGaloisCompatible2 ∧
      (∀ k, IsIrreducibleClosed (s.affineLineGrading (j + 34)) (P'.e k) ∧ IsIrreducibleClosed (s.affineLineGrading (j + 34)) (P'.f k)) ∧ (∀ k, P'.μ σ₀ k = P.μ σ₀ k - A k i * P.μ σ₀ i) ∧
      ∀ σ, ¬ LT.A.Place2 E σ σ₀ → P'.μ σ = P.μ σ := by
  have t := degree_blockSum_ge P
  obtain ⟨k, o⟩ := Function.ne_iff.1 (t.hAtZero3 i)
  have c0 : flagWeightsSatisfy (s.affineLineGrading (j + 1)) (P.c i) := by
    rw [(eq_mul_inv_iff_mul_eq₀ o).2 (congrFun (P.mem i).2.2 k).symm]
    exact segmentProfile (intStep ((h i).1 k)) (bounded_inv ((h i).2 k))
  obtain ⟨x, x1, hXProp, x0, hX0Prop, hSigProp⟩ := exists_dominant_real_multiplier cm hThetaMem19 hStarFixed hFlagWeights2 σ₀ (t.hCompat7 i cm) (t.realPeriodCoords i) c0
  exact exists_reflected_package_real cm hIndexJ P f σ₀ i x1 hXProp hX0Prop (fun ρ p => hSigProp ρ (mt (hThetaSeparates _ _) p)) h fun v u => ⟨fun k => up (u k),
    hNearlyUniform c (fun k => up (segmentProfile (segmentProfile (up c0) x0) (up ((h i).2 k)))) (hNearlyUniform c (fun k => segmentProfile (segmentProfile (up x0) (bounded_inv (hbStep weight_one (segmentProfile (up c0)
      (weight_pow x0 (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods _))))))) (up ((h i).1 k))) fun k => up (u k))⟩
end

theorem move (h : DominatesIterates F G) (exists_galois_basis : BoundedNumberFieldAndConjugates F) (pj : frameCoordinateAndSubspaceBounds F) : boundedWeightRealization G := fun D E r A P R ⟨b, c, _⟩ cm sp hSpec μ w hμ => by
  classical
  obtain ⟨θ, hThetaMem19, hFlagWeights2, -, hStarFixed, hThetaSeparates, T, hTSpec, T1, hTFinal⟩ := ((exists_galois_basis R E b sp.1).2.2.2.2 cm).2.2
  let g := scaleOfGrowthBound h.1 b
  let s := ackScale 0 (g.exists_model_with_given_periods 1)
  have sl : ∀ j, BoxRow (g.affineLineGrading j) D.L := fun j => ⟨g.exists_model_with_given_periods j, c.1.trans (g.up j.zero_le), fun p q t =>
    (c.2 p q t).trans (Int.ofNat_le.2 (g.up j.zero_le))⟩
  let Q := fun k ν => ∃ y ∈ hermitianDomain2 D.L D.y₀, ∃ P' : RationalSlTwoFrame D.L y E A ⊤, P'.IsGaloisCompatible2 ∧
    (∀ i, IsIrreducibleClosed (s.affineLineGrading (34 * k)) (P'.e i) ∧ IsIrreducibleClosed (s.affineLineGrading (34 * k)) (P'.f i)) ∧ P'.μ = ν
  have ex : ∀ {y} (P' : RationalSlTwoFrame D.L y E A ⊤) (ν : IsIntegralAutomorph → Fin r → ℤ), (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → ν σ' = -ν σ) →
      (∀ σ ∈ T, P'.μ σ = ν σ) → P'.μ = ν := fun P' ν u v => funext fun ρ => by
    obtain ⟨σ, m, p⟩ := T1 ρ
    rcases (hThetaSeparates _ _ p).eq_zero_of_zsmul_eq_zero cm with k | k
    · rw [weights_eq_of_agree P' k, v σ m]
      exact neg_injective ((u σ (σ.trans powAct) fun _ _ => rfl).symm.trans (u ρ _ fun u v => congrArg star (k u v).symm))
    · rw [weights_neg_of_conj P' k, v σ m, u σ ρ k]
  obtain ⟨k, hkBound, hkSpec⟩ := diagonal_equalizer_stable (S := fun k => (fun ν (p : T × Fin r) => ν p.1 p.2) '' {ν | Q k ν})
    (Fintype.piFinset fun _ => Icc (-1 : ℤ) 1) (fun k => Set.image_mono fun ν ⟨y, theta_mem_projective_cone, P', a, u, e⟩ =>
      ⟨y, theta_mem_projective_cone, P', a, fun i => ⟨fun l => up ((u i).1 l), fun l => up ((u i).2 l)⟩, e⟩) fun k => by
    rintro _ ⟨_, ⟨y, theta_mem_projective_cone, P', -, -, rfl⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun p => have := Top.U.box P' (connectedComponentIn_subset _ _ theta_mem_projective_cone) p.1
      mem_Icc.2 ⟨this.1 p.2, this.2 p.2⟩
  have word : ∀ ν, Q k ν → ∀ σ₀ ξ, wronskianDet2 A (ν σ₀) ξ → ∃ ν', Q k ν' ∧ ν' σ₀ = ξ ∧ ∀ σ, ¬ LT.A.Place2 E σ σ₀ → ν' σ = ν σ := by
    rintro ν q σ₀ _ ⟨m, o, rfl⟩
    induction o with
    | z => exact ⟨ν, q, by simp, fun _ _ => rfl⟩
    | s m i _ ih =>
      obtain ⟨_, ⟨y, theta_mem_projective_cone, P', a, u, rfl⟩, e, d⟩ := ih
      obtain ⟨z, hOneLeZ2, P'', a', u', b', c'⟩ := exists_reflected_frame_at_place (s := s) cm hThetaMem19 hStarFixed hFlagWeights2 hThetaSeparates (sl 1).2 (connectedComponentIn_subset _ _ theta_mem_projective_cone) P' a u σ₀ i
      obtain ⟨_, ⟨y', y2, P₃, a₃, u₃, rfl⟩, v⟩ := hkSpec ⟨_, ⟨z, hermitianDomain_trans theta_mem_projective_cone hOneLeZ2, P'', a', u', rfl⟩, rfl⟩
      refine ⟨_, ⟨y', y2, P₃, a₃, u₃, ex P₃ P''.μ (fun _ _ => weights_neg_of_conj P'') fun σ m => funext fun l => congrFun v (⟨σ, m⟩, l)⟩,
        funext fun j => ?_, fun σ p => (c' σ p).trans (d σ p)⟩
      rw [b', e, vecMul_transpose, mulVec_add, ← sub_sub]
      exact congrArg _ (dotProduct_single (A j) _ i).symm
  have hRLeGrading : R ≤ s.affineLineGrading (34 * k) := (g.up (i := 0) (j := 1)).trans (s.up (i := 0))
  have ind : ∀ T' ⊆ T, ∃ ν, Q k ν ∧ ∀ σ ∈ T, ν σ = if σ ∈ T' then μ σ else P.μ σ := fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨_, ⟨_, mem_connectedComponentIn D.mem, P, hSpec, fun i => ⟨fun l => alg_bound_mono ((sp.2 i).1 l) hRLeGrading,
        fun l => alg_bound_mono ((sp.2 i).2 l) hRLeGrading⟩, rfl⟩, by simp⟩
    | insert σ T' d ih =>
      intro o
      obtain ⟨m, o⟩ := insert_subset_iff.1 o
      obtain ⟨ν, q, e⟩ := ih o
      obtain ⟨ν', q', b', c'⟩ := word ν q σ (μ σ) (by rw [e σ m, if_neg d]; exact w σ)
      refine ⟨ν', q', fun ρ k => ?_⟩
      obtain rfl | v := eq_or_ne ρ σ
      · rw [b', if_pos (mem_insert_self _ _)]
      · simp only [c' ρ fun p => v (hTFinal ρ k σ m (p θ hThetaMem19 hStarFixed)), e ρ k, mem_insert, v, false_or]
  obtain ⟨_, ⟨y, theta_mem_projective_cone, P', a, u, rfl⟩, e⟩ := ind T subset_rfl
  have l : s.affineLineGrading (34 * k) ≤ g.affineLineGrading 3 := by
    have r1 : r ≤ g.affineLineGrading 1 := (pj D R _ E r A ⊤ P ⟨b, c⟩ (mem_connectedComponentIn D.mem) cm sp).1.trans (sl 1).2.1
    have hLargeTensor : 65536 ≤ scale2 (g.affineLineGrading 1) := (g.exists_model_with_given_periods 1).trans (scale_le_level_bound _)
    have hkLeTensor : k ≤ scale2 (scale2 (g.affineLineGrading 1)) := hkBound.trans (le_trans (by simp) (twice_pow_le (a := 3) (by omega)
      ((val_prod_le_add (x := g.affineLineGrading 1) hTSpec r1).trans (Nat.le_add_right _ _))))
    have hOneLeZ2 := (scale_le_level_bound (g.affineLineGrading 1)).trans (scale_le_level_bound _)
    have hTensorBound := val_prod_le_add (a := 35) (le_trans (by omega) (scale_le_level_bound (scale2 (g.affineLineGrading 1)))) le_rfl
    exact (ack_iterate_le_ack_succ_add 4 _ _).trans ((ack_le_ack (by omega) (le_trans (by omega : g.affineLineGrading 1 + 34 * k ≤ _) (hTensorBound.trans (g.intStep 1 3)))).trans
      ((leading_block_matrix_bound h.1 (g.affineLineGrading 2)).trans (g.succ_of_scale_by_q 2).ge))
  have p : ∀ X, g.affineLineGrading 3 ≤ X → SubFamily X P' := fun X o => ⟨IsBoundedIntegral.up sp.1 (hRLeGrading.trans (l.trans o)), fun i =>
    ⟨fun t => alg_bound_mono ((u i).1 t) (l.trans o), fun t => alg_bound_mono ((u i).2 t) (l.trans o)⟩⟩
  exact ⟨y, theta_mem_projective_cone, P', a, ex P' μ hμ fun σ m => (e σ m).trans (if_pos m), p _ (fin h b 3), fun t => alg_bound_mono
    ((pj D _ y E r A ⊤ P' (sl 3) theta_mem_projective_cone cm (p _ le_rfl)).2.2.2 mem_realSpan_top t) ((g.succ_of_scale_by_q 3).ge.trans (fin h b 4))⟩
end PureShimuraBounds2.LatticeExpressionJoinBound.NumberFieldHeights2
