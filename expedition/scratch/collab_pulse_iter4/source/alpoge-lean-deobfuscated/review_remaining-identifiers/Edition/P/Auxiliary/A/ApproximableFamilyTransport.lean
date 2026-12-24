/- Reading edition
Transports approximable families along homomorphisms, coordinate changes, Frobenius pulls
and pushforwards, showing they preserve value, top, meets and joins, and control or scale
the degree.
-/

module
public import P.Auxiliary.L.LipschitzLocalPairingOnFamilies
import P.Auxiliary.F.FrobeniusTwistApproximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace ApproximableFamily
set_option linter.unusedSectionVars false
private theorem dist_eq_val_add_sub_two_val_inf {L : Type*} [Lattice L] [ValuedLattice L] (a b : L) :
    ValuedLattice.dist2 a b = val a + val b - 2 * val (a ⊓ b) := by
  show val (a ⊔ b) - val (a ⊓ b) = _; linarith [ValuedLattice.val_sup_add_val_inf2 a b]
private theorem tendsto_dist_cofinite (x y : ApproximableFamily Λ M) :
    Tendsto (fun s => ValuedLattice.dist2 (x.1 s) (y.1 s)) cofinite (𝓝 (ValuedLattice.dist2 x y)) := by
  simp only [dist_eq_val_add_sub_two_val_inf, val_apply2]
  exact ((tendsto_val_inf_apply x y).const_mul 2).const_sub _
section Hom
variable {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
  (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A)
include hφ in
theorem approximable_hom (x : ApproximableFamily Λ M) : UniformlyApproximable Λ (M := N) fun s => φ.app Unit (x.1 s) := fun ε hε =>
  let ⟨f, 𝔟, h⟩ := x.2 ε hε; ⟨f, 𝔟.hom φ, Averaging.approx_hom φ hφ h⟩
def hom : ApproximableFamily Λ M →o ApproximableFamily Λ N := ⟨fun x => ⟨_, approximable_hom φ hφ x⟩, fun _ _ h s => OrderHomClass.mono (φ.app Unit) (h s)⟩
theorem val_hom (x : ApproximableFamily Λ M) : val (hom φ hφ x) = val x :=
  (val_apply2 OnePoint.infty _).symm.trans <| (hφ _).trans (val_apply2 _ x)
theorem hom_top : hom φ hφ (⊤ : ApproximableFamily Λ M) = ⊤ :=
  ApproximableFamily.ext fun s => ((congrArg (φ.app Unit) (top_apply2 s)).trans φ.app_top).trans (top_apply2 s).symm
theorem hom_inf (x y : ApproximableFamily Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine ValuedLattice.eq_of_le_of_val_le ((hom φ hφ).monotone.map_inf_le x y)
    (le_of_eq (tendsto_nhds_unique (tendsto_val_inf_apply _ _) ?_))
  rw [val_hom]
  refine (tendsto_val_inf_apply x y).congr fun s => ?_
  show val (x.1 s ⊓ y.1 s) = val (φ.app Unit (x.1 s) ⊓ φ.app Unit (y.1 s))
  rw [← φ.app_inf]; exact (hφ _).symm
theorem hom_sup (x y : ApproximableFamily Λ M) : hom φ hφ (x ⊔ y) = hom φ hφ x ⊔ hom φ hφ y := by
  refine (ValuedLattice.eq_of_le_of_val_le ((hom φ hφ).monotone.le_map_sup x y) ?_).symm
  have h₁ := ValuedLattice.val_sup_add_val_inf2 (hom φ hφ x) (hom φ hφ y)
  have h₂ := ValuedLattice.val_sup_add_val_inf2 x y
  rw [← hom_inf, val_hom, val_hom, val_hom] at h₁
  linarith [val_hom φ hφ (x ⊔ y)]
theorem degree_hom_le (x : ApproximableFamily Λ M) : degree4 (hom φ hφ x) ≤ degree4 x :=
  Averaging.degree_le2 fun _ _ 𝔟 h => ⟨𝔟.hom φ, Averaging.approx_hom φ hφ h, (𝔟.hom_growth_and_degree φ hφ).2.2.le⟩
private theorem hom_gen (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    hom φ hφ (gen Λ f 𝔟 h) = gen Λ f (𝔟.hom φ) ((𝔟.hom_growth_and_degree φ hφ).2.1.2 h) :=
  ApproximableFamily.ext fun s => (Averaging.hom_at φ hφ 𝔟 f s).symm
theorem local_pairing_hom (s : OnePoint K) (z : M.F) (x : ApproximableFamily Λ M) : localPairing s (FiniteRankModel.mapFiltration φ hφ z) (hom φ hφ x) = localPairing s z x := by
  rw [← one_mul (localPairing s z x)]
  exact Averaging.localPairing_map_of_generators (hom φ hφ).mono (val_hom φ hφ) zero_le_one
    (fun f 𝔟 h => by rw [hom_gen, extension_gen, Averaging.hom_frobeniusLocalPairing, one_mul]) x
end Hom
section GeneralLinear
variable [DecidableEq K] (γ : GL (Fin 2) K)
theorem approximable_change_coordinates (x : ApproximableFamily Λ M) : UniformlyApproximable Λ fun s => x.1 (γ • s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f, _, Averaging.approx_changeCoordinates γ h⟩
def reindexCoordinates (x : ApproximableFamily Λ M) : ApproximableFamily Λ M := ⟨fun s => x.1 (γ • s), approximable_change_coordinates γ x⟩
def changeCoordinates : ApproximableFamily Λ M ≃o ApproximableFamily Λ M where
  toFun := reindexCoordinates γ
  invFun := reindexCoordinates γ⁻¹
  left_inv x := ApproximableFamily.ext fun s => by simp [reindexCoordinates]
  right_inv x := ApproximableFamily.ext fun s => by simp [reindexCoordinates]
  map_rel_iff' := fun {x y} => ⟨fun h s => by simpa [reindexCoordinates] using h (γ⁻¹ • s), fun h s => h _⟩
theorem val_change_coordinates (x : ApproximableFamily Λ M) : val (changeCoordinates γ x) = val x :=
  (val_apply2 OnePoint.infty _).symm.trans (val_apply2 _ x)
private theorem degree_changeCoordinates_le (x : ApproximableFamily Λ M) : degree4 (reindexCoordinates γ x) ≤ degree4 x :=
  Averaging.degree_le2 fun _ _ 𝔟 h => ⟨_, Averaging.approx_changeCoordinates γ h, (𝔟.change_coordinates_growth_and_degree _).2.2.le⟩
theorem degree_change_coordinates (x : ApproximableFamily Λ M) : degree4 (changeCoordinates γ x) = degree4 x :=
  (degree_changeCoordinates_le γ x).antisymm <| (congrArg degree4 ((changeCoordinates γ).symm_apply_apply x)).symm.trans_le (degree_changeCoordinates_le γ⁻¹ _)
private theorem change_coordinates_gen (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    changeCoordinates γ (gen Λ f 𝔟 h) = gen Λ f (𝔟.changeCoordinates (Averaging.frobeniusRootMatrix Λ f γ)) ((𝔟.change_coordinates_growth_and_degree _).2.1.2 h) :=
  ApproximableFamily.ext fun s => (Averaging.changeCoordinates_at γ 𝔟 f s).symm
theorem local_pairing_change_coordinates (s : OnePoint K) (z : M.F) (x : ApproximableFamily Λ M) : localPairing s z (changeCoordinates γ x) = localPairing (γ • s) z x := by
  rw [← one_mul (localPairing (γ • s) z x)]
  exact Averaging.localPairing_map_of_generators (changeCoordinates γ).monotone (val_change_coordinates γ) zero_le_one
    (fun f 𝔟 h => by rw [change_coordinates_gen, extension_gen, Averaging.frobeniusPairing_changeCoordinates, one_mul]) x
end GeneralLinear
theorem approximable_frobenius (x : ApproximableFamily Λ M) : UniformlyApproximable Λ fun s => x.1 (Λ.up 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f, _, Averaging.approx_pull h⟩
theorem approximable_inverse_frobenius (x : ApproximableFamily Λ M) : UniformlyApproximable Λ fun s => x.1 (Λ.onePointInverseIterate 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε; ⟨f + 1, _, Averaging.approx_succ h⟩
def frobeniusPull (x : ApproximableFamily Λ M) : ApproximableFamily Λ M := ⟨fun s => x.1 (Λ.up 1 s), approximable_frobenius x⟩
def inverseFrobeniusPull (x : ApproximableFamily Λ M) : ApproximableFamily Λ M := ⟨fun s => x.1 (Λ.onePointInverseIterate 1 s), approximable_inverse_frobenius x⟩
def iterateFrobenius2 : ApproximableFamily Λ M ≃o ApproximableFamily Λ M where
  toFun := frobeniusPull
  invFun := inverseFrobeniusPull
  left_inv x := ApproximableFamily.ext fun s => by simp [frobeniusPull, inverseFrobeniusPull, FrobeniusData.up_down2]
  right_inv x := ApproximableFamily.ext fun s => by simp [frobeniusPull, inverseFrobeniusPull, FrobeniusData.down_up2]
  map_rel_iff' := fun {x y} => ⟨fun h s => by simpa [frobeniusPull, FrobeniusData.up_down2] using h (Λ.onePointInverseIterate 1 s), fun h s => h _⟩
theorem iterate_frobenius_apply (x : ApproximableFamily Λ M) (s : OnePoint K) : (iterateFrobenius2 x).1 s = x.1 (Λ.up 1 s) := rfl
theorem val_iterate_frobenius (x : ApproximableFamily Λ M) : val (iterateFrobenius2 x) = val x :=
  (val_apply2 OnePoint.infty _).symm.trans (val_apply2 _ x)
theorem degree_iterate_frobenius (x : ApproximableFamily Λ M) : degree4 (iterateFrobenius2 x) = Λ.q * degree4 x := by
  have hq := Λ.q_pos.ne'
  apply le_antisymm
  · simpa using Averaging.mul_degree_le_of_approx (y := iterateFrobenius2 x) one_ne_zero hq fun _ f 𝔟 h =>
      ⟨f, 𝔟.pull Λ, Averaging.approx_pull h, le_of_eq (by rw [(𝔟.pull_degree_eq Λ).2.2]; push_cast; ring)⟩
  · simpa using Averaging.mul_degree_le_of_approx (x := iterateFrobenius2 x) hq one_ne_zero fun _ f 𝔟 h =>
      ⟨f + 1, 𝔟, by simpa [iterate_frobenius_apply, FrobeniusData.up_down2] using Averaging.approx_succ h,
        by rw [Averaging.q_mul_div_Q_succ]; simp⟩
private theorem iterate_frobenius_gen (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    iterateFrobenius2 (gen Λ f 𝔟 h) = gen Λ f (𝔟.pull Λ) ((𝔟.pull_degree_eq Λ).2.1.2 h) :=
  ApproximableFamily.ext fun s => (Averaging.pull_at 𝔟 f s).symm
theorem local_pairing_iterate_frobenius (s : OnePoint K) (z : M.F) (x : ApproximableFamily Λ M) :
    localPairing s ((Λ.q : ℝ≥0) • z) (iterateFrobenius2 x) = Λ.q * localPairing (Λ.up 1 s) z x :=
  Averaging.localPairing_map_of_generators iterateFrobenius2.monotone val_iterate_frobenius (Nat.cast_nonneg _) (fun f 𝔟 h => by rw [iterate_frobenius_gen, extension_gen, Averaging.pull_frobeniusPairing_smul]) x
section DimensionPreservingMap
variable {N : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M N)
theorem exists_pushforward : ∃ F : ApproximableFamily Λ M →o ApproximableFamily Λ N, (∀ x, val (F x) = val x) ∧ F ⊤ = ⊤ ∧
    ∀ x, Tendsto (fun s => ValuedLattice.dist2 ((F x).1 s) (d.inducedMap Unit (x.1 s))) cofinite (𝓝 0) := by
  choose c hc using Averaging.exists_cofinite_graph_approx (Λ := Λ) d
  refine ⟨⟨c, fun x y h => Averaging.le_of_cofinite_dist (hc x) (hc y) fun s => (d.inducedMap Unit).mono (h s)⟩,
    fun x => Averaging.val_eq_of_cofinite_dist (hc x) fun s => (d.rank_split_eq Unit _).trans (val_apply2 s x), ?_, hc⟩
  exact Averaging.eq_of_cofinite_dist (hc ⊤) (by simp [top_apply2, d.graph_subgroup_top_eq, ValuedLattice.valDist_self])
def pushforward2 : ApproximableFamily Λ M →o ApproximableFamily Λ N := (exists_pushforward d).choose
theorem val_pushforward (x : ApproximableFamily Λ M) : val (pushforward2 d x) = val x := (exists_pushforward (Λ := Λ) d).choose_spec.1 x
theorem pushforward_top : pushforward2 d (⊤ : ApproximableFamily Λ M) = ⊤ := (exists_pushforward (Λ := Λ) d).choose_spec.2.1
theorem pushforward_dist_tendsto_zero (x : ApproximableFamily Λ M) :
    Tendsto (fun s => ValuedLattice.dist2 ((pushforward2 d x).1 s) (d.inducedMap Unit (x.1 s))) cofinite (𝓝 0) :=
  (exists_pushforward (Λ := Λ) d).choose_spec.2.2 x
theorem pushforward_gen (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    pushforward2 d (gen Λ f 𝔟 h) = gen Λ f (𝔟.pushforward2 d) (𝔟.pushforward_degree_and_eval_limit d h).1 :=
  Averaging.eq_of_cofinite_dist (pushforward_dist_tendsto_zero d _) (Averaging.tendsto_dist_pushforward_at d h f)
theorem degree_pushforward_le (x : ApproximableFamily Λ M) : degree4 (pushforward2 d x) ≤ degree4 x := by
  refine Averaging.degree_le2 fun ε f 𝔟 hn => ⟨𝔟.pushforward2 d, ⟨(𝔟.pushforward_degree_and_eval_limit d hn.1).1, ?_⟩, (𝔟.pushforward_degree_and_eval_limit d hn.1).2.2.1⟩
  have hg := ((pushforward_dist_tendsto_zero d x).add_const ε).add (Averaging.tendsto_dist_pushforward_at (Λ := Λ) d hn.1 f)
  rw [zero_add, add_zero] at hg
  refine (dist_le_iff_forall (pushforward2 d x) (gen Λ f _ (𝔟.pushforward_degree_and_eval_limit d hn.1).1) ε).1 <|
    le_of_tendsto_of_tendsto' (tendsto_dist_cofinite _ _) hg fun t => ?_
  have h₁ := ValuedLattice.valDist_triangle ((pushforward2 d x).1 t) (d.inducedMap Unit (x.1 t)) ((𝔟.pushforward2 d).at Λ f t)
  have h₂ := ValuedLattice.valDist_triangle (d.inducedMap Unit (x.1 t)) (d.inducedMap Unit (𝔟.at Λ f t)) ((𝔟.pushforward2 d).at Λ f t)
  have h₃ := (Averaging.dist_graphSubgroup_le d (x.1 t) (𝔟.at Λ f t)).trans (hn.2 t)
  have h₄ := ValuedLattice.valDist_comm (d.inducedMap Unit (𝔟.at Λ f t)) ((𝔟.pushforward2 d).at Λ f t)
  show ValuedLattice.dist2 ((pushforward2 d x).1 t) ((𝔟.pushforward2 d).at Λ f t) ≤ _
  linarith
end DimensionPreservingMap
end ApproximableFamily
end LocalModels
end AuxiliaryTheory
