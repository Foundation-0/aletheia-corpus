/- Reading edition
Studies block direct sums of symmetric matrices, tangent frames, and homogeneous vanishing
closure, then bounds the transcendence degree of analytic curves through many bounded
points in an algebraic locus.
-/

import P.MixedShimura.B.BoundedLieAlgebrasForCornerTranslates
import P.MixedShimura.P.ProductEmbeddingEquations
import P.MixedShimura.R.RankEquationsForProjectedSpans
import P.MixedShimura.T.TangentComparisonAndTraceIdentities

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem eq_blockSum_of_offdiag_zero {g₁ r₁ : ℕ} {T : CoordinateFamily (g₁ + g + (r₁ + r))} (h : T.IsSymm)
    (o : ∀ i j, T (blockIndexEquiv g₁ r₁ g r (.inl i)) (blockIndexEquiv g₁ r₁ g r (.inr j)) = 0) : T = reindexedBlockDiagonal (T.submatrix
      (blockIndexEquiv g₁ r₁ g r ∘ .inl) (blockIndexEquiv g₁ r₁ g r ∘ .inl)) (T.submatrix (blockIndexEquiv g₁ r₁ g r ∘ .inr) (blockIndexEquiv g₁ r₁ g r ∘ .inr)) := by
  have o' := fun i j => (h.apply _ _).trans (o i j)
  ext i j
  obtain ⟨i | i, rfl⟩ := (blockIndexEquiv g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (blockIndexEquiv g₁ r₁ g r).surjective j <;>
    simp [o, o', reindexedBlockDiagonal]
theorem implicitTangentFrame_blockSum {g₁ r₁ : ℕ} {κ : Type} {d : ℂ → κ → ℂ} {U : ℂ → CoordinateFamily (g + r)} {Δ : CoordinateFamily (g + r)} (h : IsVerticalTangent d U Δ)
    (s : CoordinateFamily (g₁ + r₁)) : IsVerticalTangent d (fun t => reindexedBlockDiagonal s (U t)) (reindexedBlockDiagonal 0 Δ) := fun P hP => by
  choose q hq using fun x => show ∃ q : MvPolynomial (κ ⊕ EuclideanPlane (g + r)) ℂ, ∀ t T, eval (Sum.elim (d t) (pairEntry T)) q =
      Sum.elim (d t) (pairEntry (reindexedBlockDiagonal s T)) x by
    rcases x with x | ⟨i, j⟩
    · exact ⟨X (.inl x), fun _ _ => eval_X _⟩
    obtain ⟨i | i, rfl⟩ := (blockIndexEquiv g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (blockIndexEquiv g₁ r₁ g r).surjective j
    exacts [⟨.C (s i j), by simp [reindexedBlockDiagonal, pairEntry]⟩, ⟨0, by simp [reindexedBlockDiagonal, pairEntry]⟩, ⟨0, by simp [reindexedBlockDiagonal, pairEntry]⟩,
      ⟨X (.inr (i, j)), by simp [reindexedBlockDiagonal, pairEntry]⟩]
  simpa only [eval_bind, hq, blockSum_add_smul] using h (bind₁ q P) fun t ht => by simpa only [eval_bind, hq] using hP t ht
theorem span_conj_le_tangentImage {n : ℕ} (𝔥 : Lie n) (T : CoordinateFamily n) :
    Submodule.span ℂ ((fun A : MatrixFamily n ℂ => periodGraphQuotient T * A * periodGraphInclusion T) '' degreeBlock 𝔥) ≤ lieTangentSubspace 𝔥 T := by
  refine Submodule.span_le.2 (Set.image_subset_iff.2 fun A hA => ?_)
  induction hA using Submodule.span_induction with
  | mem x hx => exact hx.elim fun A h => Submodule.subset_span ⟨A, h.1, h.2 ▸ rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa [Matrix.mul_add, Matrix.add_mul] using add_mem hx hy
  | smul t x _ hx => simpa using Submodule.smul_mem _ t hx
theorem mem_of_homogeneous_vanishing (b : factorization3) {M : ℕ} {c₀ : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hg : Good g M c₀ 𝒯) {𝔲 : Sub r} {D : AsympMonotone g r M 𝔲}
    {V : Set (CoordinateFamily (g + r))} (hV : F.Closed2 (siegelBlockMatrices g r) D.coordForm V) {Z : coefficientSpace g r M 𝔲} {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r)
    (h : ∀ P k, P.IsHomogeneous k → (∀ T ∈ V ∩ Z.Z, eval (co M T) P = 0) → eval (co M T) P = 0) : T ∈ V ∩ Z.Z := by
  obtain ⟨𝓕, u1, hFamilySpec⟩ := ((((b.hBoundInput3 g r M _ _ hg 𝔲 D).2.1 ⊤).2.1 V).1 hV).1
  refine ⟨hFamilySpec.ge ⟨hT, fun f hf => ?_⟩, hT, funext fun i => ?_⟩
  · obtain ⟨n, P, hPCond, -, rfl⟩ := u1 hf
    exact h P n hPCond fun T hT => (hFamilySpec.le hT.1).2 _ hf
  · have := h _ _ ((isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)) fun T hT => by
      rw [map_sub, ← monomial_map_apply, ← monomial_map_apply, hT.2.2, sub_self]
    rwa [map_sub, ← monomial_map_apply, ← monomial_map_apply, sub_eq_zero] at this

theorem exists_trdeg_bound_for_curves (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) {M : ℕ} (M0 : 0 < M) {c₀ : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}
    (hg : Good g M c₀ 𝒯) {𝔲 : Sub r} {D : AsympMonotone g r M 𝔲} (ha : D.HasBoundedAnnihilatingPolynomial) {V : Set (CoordinateFamily (g + r))}
    (hV : F.Closed2 (siegelBlockMatrices g r) D.coordForm V) (Z : coefficientSpace g r M 𝔲) (g₁ r₁ : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (μ μ' : ℕ) :
    ∃ C : ℝ, ∀ s : CoordinateFamily (g₁ + r₁), IsReducedMixedPoint c s → ∀ (k N : ℕ) (S : Finset (CoordinateFamily (g + r))), 1 ≤ N →
      (∀ p ∈ S, IsReducedMixedPoint c p ∧ p ∈ V ∩ Z.Z ∧ D.complexDimension2 (D.toFamily2 p) = k ∧ ∃ 𝔥, IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal s p) ∧ SizeAtMost2 𝔥 N ∧ exists_lift_embedding (degreeBlock 𝔥) (reindexedBlockDiagonal s p) = μ ∧
        periodGraphPairRank (degreeBlock 𝔥) (reindexedBlockDiagonal s p) = μ' ∧ ∀ T ∈ siegelBlockMatrices g r, IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal s T) → T ∈ D.toFamily2 p) → C * (N : ℝ) ^ ε < S.card →
      ∃ T : ℂ → CoordinateFamily (g + r), T 0 ∈ S ∧ IsAdmissibleDisc2 T ∧ (∀ t ∈ ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧
        ∀ 𝔩, TorsionMatrixCompatibility 𝔩 (T 0) → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ lieLocus 𝔩 (T 0)) → HasTranscendenceDegreeAtMost (1 + hFinMod (𝔩 ⊓ specialHull 𝔲 (T 0)) (T 0)) (partitionEntropy T) := by
  classical
  obtain ⟨M', δ, β, _, m0, hf⟩ := frameEquations b M0 (b.hMLeB2 g r M _ _ hg) (W := V ∩ Z.Z) (fun _ h => h.2.1) g₁ r₁
  obtain ⟨L, _, R, hR⟩ := exists_rank_and_tangent_equations k (g₁ + g + (r₁ + r)) μ μ' (SymplecticIndex (g₁ + g + (r₁ + r)) × SymplecticIndex (g₁ + g + (r₁ + r)))
  obtain ⟨δ', hδ⟩ := Finite.exists_le fun i => (R i).totalDegree
  obtain ⟨e, ms⟩ := l.projRealize (g₁ + g) (r₁ + r) c hc
  obtain ⟨rk, C₁, hRankBound⟩ := (l.rankBound (g₁ + g) (r₁ + r)).imp_right (· c hc)
  obtain ⟨C, hCSpec⟩ := b.uniformConst (g₁ + g) (r₁ + r) M' (δ + δ' + 1) c (ε / (e + 1 : ℕ)) ((SymplecticIndex (g₁ + g + (r₁ + r)) ×
    SymplecticIndex (g₁ + g + (r₁ + r))) × SymplecticIndex (g₁ + g + (r₁ + r)) × SymplecticIndex (g₁ + g + (r₁ + r))) (L ⊕ Fin (g₁ + r₁) × Fin (g + r))
    ((SymplecticIndex (g₁ + g + (r₁ + r)) × SymplecticIndex (g₁ + g + (r₁ + r))) ⊕ Fin (g₁ + r₁) × Fin (g + r)) β m0 hc (by positivity)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (g₁ + g + (r₁ + r) : ℕ) + (g₁ + g + (r₁ + r) : ℕ) := ⟨_, rfl⟩
  refine ⟨C * ((B * B * |C₁| + 1) * 3 ^ (e + 1)) ^ (ε / (e + 1 : ℕ)), fun s hs k N S hNPos hS hC => ?_⟩
  obtain ⟨f, f1, f2, hFSpec⟩ := hf s hs.1
  have red := fun p hp => ((l.orbitEquiv g₁ r₁ g r).1 s p).2.1 c hs (hS p hp).1
  choose! 𝔥 a1 a2 a3 hMulLeftLe hBound50 using fun p hp => (hS p hp).2.2.2
  choose! H Λ b1 b2 first_index_card_le_two_pow_T using fun p hp => ms _ _ N (red p hp) (a1 p hp) (a2 p hp)
  obtain ⟨Y, hOneLeY, y2, hYEq⟩ : ∃ Y : ℝ, 1 ≤ Y ∧ (∀ z : ℤ, |z| ≤ (N + 2) ^ e → |(z : ℝ)| ≤ Y) ∧ Y = 3 ^ (e + 1) * N ^ (e + 1) := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hNPos
    rw [← mul_pow]
    exact ⟨_, one_le_pow₀ (by linarith), fun z h => le_trans (by exact_mod_cast h) ((pow_le_pow_left₀ (by positivity)
      (show (N : ℝ) + 2 ≤ 3 * N by linarith) e).trans (pow_le_pow_right₀ (by linarith) e.le_succ)), rfl⟩
  have hYLeMul : Y ≤ (B * B * |C₁| + 1) * Y := le_mul_of_one_le_left (by linarith)
    (le_add_of_nonneg_left (mul_nonneg (mul_self_nonneg B) (abs_nonneg _)))
  let σ := blockIndexEquiv g₁ r₁ g r
  have pr : ∀ p, (reindexedBlockDiagonal s p).submatrix (σ ∘ .inr) (σ ∘ .inr) = p := fun p => by ext i j; simp [reindexedBlockDiagonal, σ]
  have off : ∀ p i j, pairEntry (reindexedBlockDiagonal s p) (σ (.inl i), σ (.inr j)) = 0 := fun p i j => by simp [reindexedBlockDiagonal, σ, pairEntry]
  have dt : ∀ p ∈ S, chartData2 (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) = degreeBlock (𝔥 p) := fun p hp => (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans (b2 p hp).symm
  have hR' := fun p hp T => dt p hp ▸ hR (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) T
  have ad : ∀ p ∈ S, ∀ p' ∈ S, (∀ i, eval (Sum.elim (fun x => (H p' x.1 x.2.1 x.2.2 : ℂ)) (pairEntry (reindexedBlockDiagonal s p))) (R i) = 0) →
      IsAdmissibleExtension (𝔥 p') (reindexedBlockDiagonal s p) := fun p hp p' hp' h => ((rk _ _ (a1 p' hp')).1 _ (red p hp).1).2 (by
    rw [a3 p' hp', hMulLeftLe p' hp']; exact (hR' p' hp' _).1.1 h)
  obtain ⟨_, h1, _, h2, T, d, c1, c2, hHeightCond, hTCond, hDCond, ⟨t₀, hPowerLower, hLowerBound⟩, hHeightLe⟩ := hCSpec _ (S.image (reindexedBlockDiagonal s))
    (fun P x => H (P.submatrix (σ ∘ .inr) (σ ∘ .inr)) x.1 x.2.1 x.2.2) f
    (Sum.elim R fun x => X (.inr (σ (.inl x.1), σ (.inr x.2)))) (hOneLeY.trans hYLeMul) (fun i => (f1 i).trans (by omega))
    (Sum.rec (fun i => (hδ i).trans (by omega)) fun _ => (totalDegree_X _).trans_le (by omega))
    (Finset.forall_mem_image.2 fun p hp => by
      simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, off, implies_true, and_true]
      exact ⟨red p hp, f2 p (hS p hp).2.1, (hR' p hp _).1.2 ⟨(a3 p hp).le, (hMulLeftLe p hp).le⟩,
        fun x => (y2 _ (b1 p hp _ _ _).1).trans hYLeMul⟩)
    (Finset.forall_mem_image.2 fun p' hp' => ⟨Sum.elim (fun x j => Λ p' x (.inr j.2) (.inl j.1))
      fun x => Pi.single (σ (.inl x.1), σ (.inr x.2)) 1, by
        simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, sum_entries_eq_trace, Pi.single_apply, Int.cast_ite, Int.cast_one,
          Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, (hR' p' hp' _).1]
        refine ⟨⟨fun x j => (y2 _ (b1 p' hp' _ _ _).2).trans hYLeMul, fun x j => by split_ifs <;> simp <;> linarith⟩,
          fun Δ T _ _ h h' => ⟨?_, fun x => (congrArg₂ (· + ·) (h'.2 x) (h.2 x)).trans (add_zero _)⟩,
          Finset.forall_mem_image.2 fun p hp h => ⟨fun x => ?_, fun x => by rw [off, norm_zero]; linarith⟩⟩
        · obtain ⟨a, b⟩ := (rk _ _ (a1 p' hp')).2.1 T Δ ((first_index_card_le_two_pow_T p' hp' _).2 h.1)
          rw [a, b]
          exact h'.1
        obtain ⟨W, hWCond, hWSpec⟩ := hRankBound _ _ (red p hp) (ad p hp p' hp' ((hR' p' hp' _).1.2 h.1))
        have := norm_trace_mul_le_of_entry_bounds (Y := fromBlocks 0 (reindexedBlockDiagonal s p) 0 0 - W) (fun i j => y2 _ (b1 p' hp' x i j).2)
          fun i j => (hWSpec i j).trans (le_abs_self _)
        rw [Matrix.mul_sub, trace_sub, (first_index_card_le_two_pow_T p' hp' W).1 hWCond x, sub_zero, ← hB] at this
        linarith⟩) (by
      rw [Finset.card_image_of_injective (f := reindexedBlockDiagonal s) _ fun p q e => by rw [← pr p, e, pr], hYEq, ← mul_assoc _ _ (_ ^ _),
        Real.mul_rpow (mul_nonneg (add_nonneg (mul_nonneg (mul_self_nonneg B) (abs_nonneg _)) zero_le_one) (by positivity))
          (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg, mul_div_cancel₀ _ (by positivity),
        ← mul_assoc]
      exact hC)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 h1) (Finset.mem_image.1 h2)
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  clear hCSpec ms hRankBound hC f1 f2 hf hδ b1 first_index_card_le_two_pow_T y2 hYLeMul h1 h2
  simp only [pr, Sum.forall, Sum.elim_inl, Sum.elim_inr, eval_X, Prod.forall] at hTCond hHeightLe
  obtain ⟨U', U, hEntropyUPrime, hUHolomorphic, hUPrimeZeroEqS, rfl, d1⟩ : ∃ U' U, IsHolomorphicAtIdentity (partitionEntropy U') ∧ IsHolomorphicAtIdentity (partitionEntropy U) ∧ U' 0 = s ∧ U 0 = p ∧
      ∀ t ∈ ball (0 : ℂ) 1, T t = reindexedBlockDiagonal (U' t) (U t) :=
    ⟨fun t => (T t).submatrix (σ ∘ .inl) (σ ∘ .inl), fun t => (T t).submatrix (σ ∘ .inr) (σ ∘ .inr), fun x => c1.1 (_, _),
      fun x => c1.1 (_, _), by ext i j; simp [hHeightCond, reindexedBlockDiagonal, σ], by ext i j; simp [hHeightCond, reindexedBlockDiagonal, σ],
      fun t ht => eq_blockSum_of_offdiag_zero (c1.2 t ht).1 (hHeightLe t ht).2.2⟩
  have d2 := fun t ht => ((l.orbitEquiv g₁ r₁ g r).1 (U' t) (U t)).1.1 (by rw [← d1 t ht]; exact c1.2 t ht)
  have d3 := fun t ht => hFSpec _ (d2 t ht).1 _ (d2 t ht).2 (by rw [← d1 t ht]; exact (hHeightLe t ht).1)
  replace d1 : ∀ t ∈ ball (0 : ℂ) 1, T t = reindexedBlockDiagonal s (U t) := fun t ht => by
    rw [d1 t ht, disc_constant_of_orbit hEntropyUPrime (fun t ht => (d3 t ht).1) t ht, hUPrimeZeroEqS]
  refine ⟨U, hp, ⟨hUHolomorphic, fun t ht => (d2 t ht).2⟩, fun t ht => mem_of_homogeneous_vanishing b hg hV (d2 t ht).2 (d3 t ht).2,
    ⟨t₀, hPowerLower, fun h => hLowerBound (by rw [d1 t₀ hPowerLower, h])⟩, fun 𝔩 e1 e2 => transcendence_bound_add_finrank G c2 hUHolomorphic hDCond (U := lieTangentSubspace (𝔩 ⊓ specialHull 𝔲 (U 0)) (U 0))
      fun Δ h => ?_⟩
  have g1 := ad _ hp p' hp' fun i => by rw [← hTCond, ← hHeightCond]; exact (hHeightLe 0 z0).2.1 i
  obtain ⟨𝔨, g2, hCompLeft, hCompRight⟩ := (l.orbitEquiv g₁ r₁ g r).2.2.1 _ _ _ g1
  have hSizeBoundP := AsympMonotone.fiber_dim_add_finrank_eq l ha (hS _ hp).1.1
  have hSizeBoundPPrime := AsympMonotone.fiber_dim_add_finrank_eq l ha (hS _ hp').1.1
  rw [(hS _ hp).2.2.1] at hSizeBoundP
  rw [(hS _ hp').2.2.1] at hSizeBoundPPrime
  rw [((l.hPartitionInput g r _ _ e1).2.2.2.1 _ ((((l.hMatrixInput g r).2.2 _ e1.1).2.2.2.2.2 𝔲 D.symm).1.left_combined_of_linear_input l)).2.2.1]
  refine ⟨tangent_mem_of_disc_in_special l h e1 e2, tangent_le_of_fiber_subset G l D g2 (hS _ hp').1.1 (fun T hT => hBound50 p' hp' T hT.1 (hCompLeft.le hT)) (hSizeBoundPPrime.symm.trans hSizeBoundP)
    ((hCompRight Δ).2 (span_conj_le_tangentImage _ _ ?_))⟩
  obtain ⟨hRankComparison, -, hRankCond, hRankSpec⟩ := rk _ _ g1
  have := (hR' p' hp' _).2 ((le_antisymm (((rk _ _ (a1 p' hp')).1 _ g1.1).1 g1).1
    ((hRankComparison _ (a1 p' hp').1).1 (a1 p' hp')).1).trans (a3 p' hp')) (reindexedBlockDiagonal 0 Δ) (fun i => by
      rw [← hTCond]
      exact implicitTangentFrame_blockSum h s (R i) fun t ht => by simpa only [← d1 t ht] using (hHeightLe t ht).2.1 i) _ g1.2.2 hRankCond
  rwa [hRankSpec, Submodule.smul_mem_iff _ (by simp)] at this
end N
end MixedShimura2
