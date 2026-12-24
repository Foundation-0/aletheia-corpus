/- Reading edition
Introduces a statement that small Lie generators exist for reduced points. It combines
counting with this input to produce nonconstant analytic deformations whose transcendence
degree is bounded by the relevant Lie dimension.
-/

import P.MixedShimura.B.BlockSumCurvesAndTranscendenceBounds
import P.MixedShimura.R.RankConditionPolynomialEquations
import P.MixedShimura.F.FiberEquationsAndDeformationCounting

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.SymmetricOrbitExtensions
open Matrix Complex Siegel2 Filter Topology Metric MvPolynomial MixedShimura2.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open ZilberPink3 (JordanSl2Decomposition CountingToAnalyticCurve logT layeredSizeAtMost)
open GrowthBounds (E)
attribute [local irreducible] GrowthBounds.E GrowthBounds.slotDegree

def HasSmallReducedGenerators (g r : ℕ) (c : ℝ) (e : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T N, IsReducedMixedPoint c T → IsAdmissibleExtension 𝔥 T → SizeAtMost2 𝔥 N →
  ∃ h : SymplecticIndex (g + r) × SymplecticIndex (g + r) → MatrixFamily (g + r) ℤ, (∀ k i j, |h k i j| ≤ (N + 2) ^ e) ∧
    degreeBlock 𝔥 = Submodule.span ℂ (Set.range fun k => toC (intToRat (h k)))

def rangeSubfield2 (a b R : ℕ) : ℕ := GrowthBounds.slotDegree (a + 40) (b + a + E 9 R)
theorem exists_curve_in_fiber (cn : CountingToAnalyticCurve) {M R : ℕ} (hLevel21 : logT 6 g M) (hDegree15 : layeredSizeAtMost g r M R) (δ e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ)
    (S : Finset (CoordinateFamily (g + r))) (v : CoordinateFamily (g + r) → ι → ℤ) (f : β → MvPolynomial (PreservesUpper g r M) ℂ)
    (Q : L → MvPolynomial (ι ⊕ EuclideanPlane (g + r)) ℂ) : 0 < e → 1 ≤ Y → (∀ k, GrowthBounds.CoordDual Set.univ δ (f k)) →
    (∀ l, (Q l).totalDegree ≤ δ) → (∀ p ∈ S, ZilberPink3.IsBoundedApproximation R p ∧ (∀ k, eval (co M p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (pairEntry p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
    rangeSubfield2 (Fintype.card ι) (δ + e) R * Y ^ (1 / (e : ℝ)) < S.card →
    ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → CoordinateFamily (g + r)) (d : ℂ → ι → ℂ), IsAdmissibleDisc2 T ∧ IsHolomorphicAtIdentity d ∧ T 0 = p ∧
      (d 0 = fun i => (v p' i : ℂ)) ∧ HasTranscendenceDegreeAtMost 1 d ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ p) ∧
      ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (pairEntry (T t))) (Q l) = 0 :=
  cn g M hLevel21 r R hDegree15 δ e ι L β Y S v f Q
attribute [local irreducible] rangeSubfield2

theorem exists_deformation_transcendence_bound (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (cn : CountingToAnalyticCurve) {M R₀ δ m e : ℕ} (hLevel21 : logT 6 g M) (hDegree15 : layeredSizeAtMost g r M R₀) {𝔲 : Sub r}
    {D : AsympMonotone g r M 𝔲} (ha : D.HasBoundedAnnihilatingPolynomial) {W : Set (CoordinateFamily (g + r))} {β : Type} {f : β → MvPolynomial (PreservesUpper g r M) ℂ}
    (f1 : ∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) (f2 : ∀ T ∈ siegelBlockMatrices g r, (∀ k, eval (co M T) (f k) = 0) ↔ T ∈ W) {g₁ r₁ : ℕ}
    {c : ℝ} (ms : HasSmallReducedGenerators (g₁ + g) (r₁ + r) c m) (e0 : 0 < e) {μ μ' : ℕ} (hδ : (μ + μ' + 1) * 3 ≤ δ) {s : CoordinateFamily (g₁ + r₁)}
    (hs : IsReducedMixedPoint c s) {k N : ℕ} {Y : ℝ} (theta_mem_projective_cone : ((N + 2) ^ m : ℕ) ≤ Y) {S : Finset (CoordinateFamily (g + r))}
    (hS : ∀ p ∈ S, (JordanSl2Decomposition p ∧ IsReducedMixedPoint c p) ∧ p ∈ W ∧ D.complexDimension2 (D.toFamily2 p) = k ∧ ∃ 𝔥, IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal s p) ∧ SizeAtMost2 𝔥 N ∧
      exists_lift_embedding (degreeBlock 𝔥) (reindexedBlockDiagonal s p) = μ ∧ periodGraphPairRank (degreeBlock 𝔥) (reindexedBlockDiagonal s p) = μ' ∧ ∀ T ∈ siegelBlockMatrices g r, IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal s T) → T ∈ D.toFamily2 p)
    (hC : rangeSubfield2 (Fintype.card (derivCoeffs3 (g₁ + g + (r₁ + r)))) (δ + e) R₀ * Y ^ (1 / (e : ℝ)) < S.card) :
    ∃ T : ℂ → CoordinateFamily (g + r), T 0 ∈ S ∧ IsAdmissibleDisc2 T ∧ (∀ t ∈ ball (0 : ℂ) 1, T t ∈ W) ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧
      ∀ 𝔩, TorsionMatrixCompatibility 𝔩 (T 0) → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ lieLocus 𝔩 (T 0)) → HasTranscendenceDegreeAtMost (1 + hFinMod (𝔩 ⊓ specialHull 𝔲 (T 0)) (T 0)) (partitionEntropy T) := by
  classical
  obtain ⟨L, R, hLSpec, hR⟩ := exists_rank_equations_with_tangent (g₁ + g + (r₁ + r)) μ μ' (SymplecticIndex (g₁ + g + (r₁ + r)) × SymplecticIndex (g₁ + g + (r₁ + r)))
  have rk := (l.rankBound (g₁ + g) (r₁ + r)).1
  have red := fun p hp => ((l.orbitEquiv g₁ r₁ g r).1 s p).2.1 c hs (hS p hp).1.2
  choose! 𝔥 a1 a2 a3 hMulLeftLe hBound50 using fun p hp => (hS p hp).2.2.2
  choose! H b1 b2 using fun p hp => ms _ _ N (red p hp) (a1 p hp) (a2 p hp)
  have dt : ∀ p ∈ S, chartData2 (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) = degreeBlock (𝔥 p) := fun p hp => (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans (b2 p hp).symm
  have hR' := fun p hp T => dt p hp ▸ hR (fun x => (H p x.1 x.2.1 x.2.2 : ℂ)) T
  have ad : ∀ p ∈ S, ∀ p' ∈ S, (∀ i, eval (Sum.elim (fun x => (H p' x.1 x.2.1 x.2.2 : ℂ)) (pairEntry (reindexedBlockDiagonal s p))) (R i) = 0) →
      IsAdmissibleExtension (𝔥 p') (reindexedBlockDiagonal s p) := fun p hp p' hp' h => ((rk _ _ (a1 p' hp')).1 _ (red p hp).1).2 (by
    rw [a3 p' hp', hMulLeftLe p' hp']; exact (hR' p' hp' _).1.1 h)
  choose q dq hq using fun x => show ∃ q : MvPolynomial (derivCoeffs3 (g₁ + g + (r₁ + r)) ⊕ EuclideanPlane (g + r)) ℂ, q.totalDegree ≤ 1 ∧
      ∀ d T, eval (Sum.elim d (pairEntry T)) q = Sum.elim d (pairEntry (reindexedBlockDiagonal s T)) x by
    rcases x with x | ⟨i, j⟩
    · exact ⟨X (.inl x), (totalDegree_X _).le, fun _ _ => eval_X _⟩
    obtain ⟨i | i, rfl⟩ := (blockIndexEquiv g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (blockIndexEquiv g₁ r₁ g r).surjective j
    exacts [⟨.C (s i j), by simp [reindexedBlockDiagonal, pairEntry]⟩, ⟨0, by simp [reindexedBlockDiagonal, pairEntry]⟩, ⟨0, by simp [reindexedBlockDiagonal, pairEntry]⟩,
      ⟨X (.inr (i, j)), by simp [reindexedBlockDiagonal, pairEntry]⟩]
  have ev : ∀ d T i, eval (Sum.elim d (pairEntry T)) (bind₁ q (R i)) = eval (Sum.elim d (pairEntry (reindexedBlockDiagonal s T))) (R i) := fun d T i => by
    simp only [eval_bind, hq]
  obtain ⟨_, hp, p', hp', U, d, c1, c2, rfl, slotLabels, widthFactor, hPowerLower, hC8Le⟩ := exists_curve_in_fiber cn hLevel21 hDegree15 δ e (derivCoeffs3 (g₁ + g + (r₁ + r))) L β Y S
    (fun p x => H p x.1 x.2.1 x.2.2) f (fun i => bind₁ q (R i)) e0
    (le_trans (Nat.one_le_cast.2 (Nat.one_le_pow _ _ (Nat.succ_pos _))) theta_mem_projective_cone) (fun k => ⟨f1 k, fun _ => trivial⟩)
    (fun i => (totalDegree_bind_le2 (hLSpec i) dq).trans ((mul_one _).trans_le hδ))
    (fun p hp => ⟨⟨(hS p hp).1.1.1, p, (hS p hp).1.1, fun i j => by simp⟩, (f2 p (hS p hp).1.1.1).2 (hS p hp).2.1,
      fun i => (ev _ _ i).trans ((hR' p hp _).1.2 ⟨(a3 p hp).le, (hMulLeftLe p hp).le⟩ i),
      fun x => le_trans (by exact_mod_cast b1 p hp x.1 x.2.1 x.2.2) theta_mem_projective_cone⟩) hC
  clear hC cn hDegree15 hLevel21 theta_mem_projective_cone b1 ms dq hLSpec hδ
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have hEvEq := fun t ht i => (ev _ _ i).symm.trans ((hC8Le t ht).2 i)
  refine ⟨U, hp, c1, fun t ht => (f2 _ (c1.2 t ht)).1 (hC8Le t ht).1, hPowerLower, fun 𝔩 e1 e2 =>
    transcendence_bound_add_finrank G c2 c1.1 widthFactor (U := lieTangentSubspace (𝔩 ⊓ specialHull 𝔲 (U 0)) (U 0)) fun Δ h => ?_⟩
  have g1 := ad _ hp p' hp' fun i => by rw [← slotLabels]; exact hEvEq 0 z0 i
  obtain ⟨𝔨, g2, hCompLeft, hCompRight⟩ := (l.orbitEquiv g₁ r₁ g r).2.2.1 _ _ _ g1
  have hMonoLeft := AsympMonotone.fiber_dim_add_finrank_eq l ha (hS _ hp).1.1.1
  have hMonoRight := AsympMonotone.fiber_dim_add_finrank_eq l ha (hS _ hp').1.1.1
  rw [(hS _ hp).2.2.1] at hMonoLeft
  rw [(hS _ hp').2.2.1] at hMonoRight
  rw [((l.hPartitionInput g r _ _ e1).2.2.2.1 _ ((((l.hMatrixInput g r).2.2 _ e1.1).2.2.2.2.2 𝔲 D.symm).1.left_combined_of_linear_input l)).2.2.1]
  refine ⟨tangent_mem_of_disc_in_special l h e1 e2, tangent_le_of_fiber_subset G l D g2 (hS _ hp').1.1.1 (fun T hT => hBound50 p' hp' T hT.1 (hCompLeft.le hT)) (hMonoRight.symm.trans hMonoLeft)
    ((hCompRight Δ).2 (span_conj_le_tangentImage _ _ ?_))⟩
  obtain ⟨hRankComparison, -, hRankCond, hRankSpec⟩ := rk _ _ g1
  have := (hR' p' hp' _).2 ((le_antisymm (((rk _ _ (a1 p' hp')).1 _ g1.1).1 g1).1
    ((hRankComparison _ (a1 p' hp').1).1 (a1 p' hp')).1).trans (a3 p' hp')) (reindexedBlockDiagonal 0 Δ) (fun i => by
      rw [← slotLabels]
      exact implicitTangentFrame_blockSum h s (R i) fun t ht => hEvEq t ht i) _ g1.2.2 hRankCond
  rwa [hRankSpec, Submodule.smul_mem_iff _ (by simp)] at this

end MixedShimura2.SymmetricOrbitExtensions
