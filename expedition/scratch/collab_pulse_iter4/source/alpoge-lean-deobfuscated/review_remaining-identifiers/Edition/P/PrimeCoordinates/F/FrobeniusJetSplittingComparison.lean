/- Reading edition
Bounds distances between iterated splittings and expresses graded jets of generated
families at zero using Frobenius pullbacks and weighted jet projections.
-/

module

public import P.PrimeCoordinates.W.WeightedJetProjectionSplitting
public import P.Auxiliary.G.GradedJetMapOnProjectiveFiltrations

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FrobeniusEstimates
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {I : Type} [Fintype I]

theorem ProjectionDecomposition.dist_successive_splits_le (F : ProjectionDecomposition M I) {x h w₀ w w' c' : I → ℤ} {Y : M.Sub Unit}
    (hY : F.IsFiberStable h Y) {s : Finset ℤ}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l))
    {B B₀ : Set I}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    ValuedLattice.dist2 (F.inducedMap (-x) (F.inducedMap w' Y)) (F.inducedMap c' (F.inducedMap (-x) (F.inducedMap w Y))) ≤ 4 * val (F.E B) +
      2 * (intersectionValSum (fun n => F.E {k | n ≤ (-x) k}) s (F.inducedMap (-x) (F.inducedMap w' Y)) -
        intersectionValSum (fun n => F.E {k | n ≤ (-x) k}) s (F.inducedMap (-x) (F.inducedMap w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B₀))) := by
  rw [ProjectionDecomposition.split_eq_of_fiber_order_iff (F.fiber_stable_split_neg x _) hc']
  rw [F.intersection_val_sum_split_eq, F.intersection_val_sum_split_eq]
  refine (ValuedLattice.valDist_triangle _ (F.inducedMap (-x) (F.inducedMap w' (F.inducedMap w Y))) _).trans ?_
  have hYConsequence := ProjectionDecomposition.dist_split_split_le_of_refinement_off hY H
  have r := intersection_val_sum_sub_le_card_dist (fun n => F.E {k | n ≤ (-x) k}) s
  linarith [(F.dist_graphSubgroup_le (-x) _ _).trans ((ValuedLattice.valDist_comm _ _).trans_le hYConsequence),
    F.dist_commuted_splits_le _ w' (F.inducedMap w Y) _ hs,
    r (F.inducedMap w' (F.inducedMap w Y)) (F.inducedMap w' Y), r (F.inducedMap w (F.inducedMap w₀ Y)) (F.inducedMap w Y),
    mul_le_mul_of_nonneg_left hYConsequence s.card.cast_nonneg,
    mul_le_mul_of_nonneg_left (ProjectionDecomposition.dist_split_split_le_of_refinement_off hY H₀) s.card.cast_nonneg,
    F.intersection_val_sum_le_split w (F.inducedMap w₀ Y) s fun n => {k | n ≤ (-x) k}]
variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
def frobeniusPowerData (i : ℕ) : FrobeniusData K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
theorem frobenius_power_up_root_add (f i : ℕ) (s : OnePoint K) :
    (frobeniusPowerData K p i).up 1 ((FrobeniusData.iterateFrobenius2 K p).onePointInverseIterate (f + i) s) = (FrobeniusData.iterateFrobenius2 K p).onePointInverseIterate f s := by
  cases s with
  | infty => rfl
  | coe a =>
    exact congrArg _ (show iterateFrobeniusEquiv K p i ((frobeniusEquiv K p).symm^[f + i] a) =
      (frobeniusEquiv K p).symm^[f] a by
        rw [add_comm f i, Function.iterate_add_apply, iterateFrobeniusEquiv_def,
          iterate_frobeniusEquiv_symm_pow_p_pow])
theorem frobenius_root_zero (f : ℕ) : (FrobeniusData.iterateFrobenius2 K p).onePointInverseIterate f (0 : K) = (0 : K) :=
  congrArg _ (show (frobeniusEquiv K p).symm^[f] 0 = 0 from Function.iterate_fixed (map_zero _) f)
theorem frobenius_power_up_zero (i : ℕ) : (frobeniusPowerData K p i).up 1 (0 : K) = (0 : K) :=
  by simpa only [frobenius_root_zero] using frobenius_power_up_root_add p 0 i ((0 : K) : OnePoint K)
variable [Infinite K]
theorem generated_eval_zero_eq_pull_jets (f i : ℕ) {X : SaturatedFamily M} (hX : X.HasFiniteDegree) (c : LocalModels.CellDecomposition M) :
    ApproximableFamily.gradedJetMap (f + i) (0 : K) c (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX) =
      (X.pull (frobeniusPowerData K p i)).gradedJetSpace (chartMatrix (0 : K)) c := by
  have hY := (X.pull_degree_eq (frobeniusPowerData K p i)).2.1.2 hX
  have e : ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX = ApproximableFamily.gen _ (f + i) _ hY :=
    ApproximableFamily.ext fun s => by
      show X.eval2 (point2 _) = (X.pull _).eval2 (point2 _)
      rw [SaturatedFamily.up_add_eq_up_comp _ _ _ (pointToModel_ne_zero _), ← FrobeniusData.pointToModel_up_one, frobenius_power_up_root_add]
  have hc : c.smul ((FrobeniusData.iterateFrobenius2 K p).q ^ 0) = c := by
    cases c
    simp [LocalModels.CellDecomposition.smul]
  have g := ApproximableFamily.gradedJetMap_gen (Λ := FrobeniusData.iterateFrobenius2 K p) (f + i) (0 : K) c 0 _ hY
  rw [Nat.add_zero, frobenius_root_zero, hc] at g
  exact e ▸ g
theorem ProjectionDecomposition.generated_eval_zero_eq_jet_splits {F : ProjectionDecomposition M I} {x w : I → ℤ} {R : ℕ} (hx : ∀ k, |x k| ≤ R) (f i : ℕ)
    {X : SaturatedFamily M} (hX : X.HasFiniteDegree) (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c : LocalModels.CellDecomposition M}
    (hc : F.DegreeCompatible c fun k => (p ^ i : ℕ) * x k + w k) :
    ApproximableFamily.gradedJetMap (f + i) (0 : K) c (ApproximableFamily.gen (FrobeniusData.iterateFrobenius2 K p) f X hX) =
      F.inducedMap (-x) (F.inducedMap w (F.weightedJetProjection x R (X.jets (chartMatrix (0 : K)) _))) := by
  rw [generated_eval_zero_eq_pull_jets, ProjectionDecomposition.gradedJetSpace_pull hx X (frobeniusPowerData K p i) (0 : K) hw hc, frobenius_power_up_zero]
end AuxiliaryTheory.PrimeCoordinates.FrobeniusEstimates
