/- Reading edition
Defines when one affine weighted system lies over another through an extension, transports
weight witnesses along it, and assembles a compatible limit system from a sequence of such
extensions.
-/

module

public import P.PrimeCoordinates.E.ExtensionStepsAtRegularRoundingLevels

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.PushLemmas
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open EquivariantFiltrationPair
theorem equivariant_embedding_ext {G : Type} [Group G] {M N : FiniteRankModel.{0} K} {a : GroupAction2 G M} {b : GroupAction2 G N}
    {i j : EquivariantEmbedding a b}
    (h : ∀ ι [Fintype ι] A, i.hom.app ι A = j.hom.app ι A) : i = j := by
  obtain ⟨⟨f, _, _⟩, _, _⟩ := i
  obtain ⟨⟨g, _, _⟩, _, _⟩ := j
  obtain rfl : @f = @g := by
    funext ι _
    exact BoundedLatticeHom.ext (h ι)
  rfl
theorem exists_dense_regular_rounding_levels (m : Measure ℝ) [IsFiniteMeasure m] :
    ∃ l : ℕ → ℝ≥0, DenseRange l ∧ ∀ n, IsRegularRoundingLevel p m (l n) := by
  obtain ⟨t, htMem, htc, htd⟩ := (dense_biInter_of_isOpen (fun _ _ => isOpen_compl_singleton)
    (countable_irregular_rounding_levels (p := p) m) fun x _ => dense_compl_singleton x).exists_countable_dense_subset
  obtain ⟨l, rfl⟩ := htc.exists_eq_range htd.nonempty
  exact ⟨l, htd, fun n => not_not.1 fun h => Set.mem_iInter₂.1 (htMem ⟨n, rfl⟩) _ h rfl⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem extremal_witness_of_weight_witness {σ : AffineWeightedSystem K p} {Y P γ δ} (hY : σ.Has2 Y γ) (hP : σ.Has2 P δ) (hc : Compatible3 Y P)
    (hu : P.IsExtremal) (h : IsExtremalWitness (σ.B.weight3 γ) (σ.B.weight3 δ)) : IsExtremalWitness Y P := by
  have e := hY.isActiveSlot.realizations_compatible hP.isActiveSlot hc
  have n : ∀ {Z γ}, σ.Has2 Z γ → norm2 ((σ.B.weight3 γ).f 0) ^ 2 = norm2 (Z.f 0) ^ 2 := fun h =>
    (inner_self _).symm.trans ((h.isActiveSlot.realizations_compatible h.isActiveSlot (compatible_refl _)).2.trans (inner_self _))
  have hS : Y.S = (σ.B.weight3 γ).S := (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1
    ((σ.sq_eq_rounding_error_integral hY).trans (σ.B.S_sq_eq_rounding_error_integral σ.S.tgt.one γ).symm)
  refine ⟨hc, hu, hS.trans (h.eq.trans ((pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_))⟩
  rw [← scaledInftyDist, ← scaledInftyDist, scaled_coordinate_dist_sq hc, scaled_coordinate_dist_sq e.1, e.2, n hY, n hP]
structure Over (σ τ : AffineWeightedSystem K p) (E : Ext σ.S τ.S) : Prop where
  X : τ.X = σ.X.transfer3 E.i
  weight3 : ∀ γ, τ.B.weight3 γ = (σ.B.weight3 γ).transfer3 E.i'
theorem over_push (σ : AffineWeightedSystem K p) {T} (E : Ext σ.S T) : Over σ (σ.push E) E :=
  ⟨rfl, σ.B.map_realize σ.S.tgt.one E.i'⟩
omit [IsAlgClosed K] in
theorem Over.has_transfer {σ τ : AffineWeightedSystem K p} {E : Ext σ.S τ.S} (h : Over σ τ E) {Y γ} (hY : σ.Has2 Y γ) :
    τ.Has2 (Y.transfer3 E.i) γ :=
  ⟨by rw [h.X]; exact (transfer_compatible_iff E.i).2 hY.compat, by rw [h.weight3]; exact E.of_affine_compatible hY.isActiveSlot⟩
theorem exists_common_chain_extension (s : ℕ → AffineWeightedSystem K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S)
    (h : ∀ n, Over (s n) (s (n + 1)) (E n)) :
    ∃ (Ω : AffineWeightedSystem K p) (L : ∀ n, Ext (s n).S Ω.S), (∀ n, Over (s n) Ω (L n)) ∧
      ∀ n (Y : EquivariantFiltrationPair (s n).S.src.a), (Y.transfer3 (E n).i).transfer3 (L (n + 1)).i = Y.transfer3 (L n).i := by
  obtain ⟨T, L, hL⟩ := exists_colimit_ext (fun n => (s n).S) E
  have k n : (E n).i.trans (L (n + 1)).i = (L n).i ∧ (E n).i'.trans (L (n + 1)).i' = (L n).i' :=
    ⟨equivariant_embedding_ext (hL n).1, equivariant_embedding_ext (hL n).2⟩
  have hX n : (s n).X.transfer3 (L n).i = (s 0).X.transfer3 (L 0).i ∧
      ∀ γ, ((s n).B.weight3 γ).transfer3 (L n).i' = ((s 0).B.weight3 γ).transfer3 (L 0).i' := by
    induction n with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ n ih =>
      exact ⟨by rw [(h n).X, ← ih.1, ← (k n).1]; rfl,
        fun γ => by rw [(h n).weight3, ← ih.2, ← (k n).2]; rfl⟩
  exact ⟨(s 0).push (L 0), L, fun n => ⟨(hX n).1.symm, fun γ =>
    ((s 0).B.map_realize (s 0).S.tgt.one (L 0).i' γ).trans ((hX n).2 γ).symm⟩,
    fun n Y => congrArg Y.transfer3 (k n).1⟩

end AuxiliaryTheory.PrimeCoordinates.PushLemmas
