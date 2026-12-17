/- Reading edition
Takes an equivariant dimension-map limit of affine-compatible systems. For algebraically
closed K of characteristic p, transfers requirements and iterates extensions into a
pairwise compatible sequence Y realizing τ with Y 0 affine-compatible with X.
-/

module

public import P.PrimeCoordinates.I.InductiveCompatibleFamilyExtension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.CompatibleExtension
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
theorem exists_dimension_preserving_extension (S : ∀ n, CompatibleSystem K p n) (d : ∀ n, EquivariantDimensionMap (S n).O.a (S (n + 1)).O.a)
    (hMapsBasePair : ∀ n, ∀ i ≤ n, (d n).MapsBasePair ((S n).G i) ((S (n + 1)).G i)) :
    ∃ (Ω : AdmissibleData K (finitaryGL p)) (l : ∀ n, EquivariantDimensionMap (S n).O.a Ω.a) (Y : ℕ → EquivariantFiltrationPair Ω.a),
      ∀ n, ∀ i ≤ n, (l n).MapsBasePair ((S n).G i) (Y i) := by
  obtain ⟨Ω, l, comm, hip⟩ := exists_limit_dimension_maps (fun n => (S n).O) d
  have norm : ∀ i, ∀ n ≥ i, norm2 (((S n).G i).f 0) = norm2 (((S i).G i).f 0) := fun i n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [(hMapsBasePair n i hn).1, EquivariantDimensionMap.toFiltration3, norm_toFiltration, ih]
  have hDiagonal : ∀ i, (l i).PreservesOpposite ((S i).G i) := fun i =>
    preservesOpposite_of_gram_neg_sq _ _ <| hip i (fun n => ((S n).G i).f 0) (fun n => ((S n).G i).h 0) _ fun n hn =>
      ⟨(hMapsBasePair n i hn).1, (hMapsBasePair n i hn).2, by rw [← norm i n hn]; exact (norm_inner_dist_of_box_eq_zero ((S n).G i).isOpposite_base).2.1⟩
  refine ⟨Ω, l, fun i => ((S i).G i).map (l i) (hDiagonal i), fun n i hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact mapsBasePair_of_preservesOpposite _ _
  | succ n hn ih => exact ⟨by rw [ih.1, (hMapsBasePair n i hn).1, comm], by rw [ih.2, (hMapsBasePair n i hn).2, comm]⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem ExtensionRequirement.of_affine_compatible {n : ℕ} {S : CompatibleSystem K p (n + 1)} {t : ExtensionTask} (h : ExtensionRequirement S.G n t) {Ω : AdmissibleData K (finitaryGL p)}
    {l : EquivariantDimensionMap S.O.a Ω.a} {Y : ℕ → EquivariantFiltrationPair Ω.a} (hl : ∀ i ≤ n + 1, l.MapsBasePair (S.G i) (Y i)) : ExtensionRequirement Y n t := by
  cases t with
  | comb i j s t =>
    exact fun hi hj => sum_certificate_of_affine_compat (h hi hj) ((hl i (Nat.le_succ_of_le hi)).smul _)
      ((hl j (Nat.le_succ_of_le hj)).smul _) (hl _ le_rfl)
  | adj i => exact fun hi => (h hi).of_affine_compatible S.O.one (hl i (Nat.le_succ_of_le hi)) (hl _ le_rfl)
theorem exists_compatible_sequence_realizing (O : AdmissibleData K (finitaryGL p)) (X : EquivariantFiltrationPair O.a) (τ : ℕ → ExtensionTask) :
    ∃ (Ω : AdmissibleData K (finitaryGL p)) (d : EquivariantDimensionMap O.a Ω.a) (Y : ℕ → EquivariantFiltrationPair Ω.a), d.MapsBasePair X (Y 0) ∧
      (∀ i j, Compatible3 (Y i) (Y j)) ∧ ∀ n, ExtensionRequirement Y n (τ n) := by
  choose next d hAffineCompat done using fun n (S : CompatibleSystem K p n) => S.exists_task_extension (τ n)
  let S : ∀ n, CompatibleSystem K p n := fun n => n.rec ⟨O, fun _ => X, fun _ _ _ _ => X.compatible_refl⟩ next
  obtain ⟨Ω, l, Y, hl⟩ := exists_dimension_preserving_extension S (fun n => d n (S n)) fun n => hAffineCompat n (S n)
  refine ⟨Ω, l 0, Y, hl 0 0 le_rfl, fun i j => ?_, fun n => (done n (S n)).of_affine_compatible (hl (n + 1))⟩
  exact ((hl _ i (le_max_left i j)).realizations_compatible (hl _ j (le_max_right i j))
    ((S _).compat i (le_max_left i j) j (le_max_right i j))).1

end AuxiliaryTheory.PrimeCoordinates.CompatibleExtension
