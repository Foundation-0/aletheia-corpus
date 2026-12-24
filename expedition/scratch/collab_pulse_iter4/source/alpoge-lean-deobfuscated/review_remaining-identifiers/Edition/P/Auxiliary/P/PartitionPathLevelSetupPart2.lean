/- Reading edition
Sets up level indices, triple ultrafilters and weighted column block families for
partition paths, proving convergence of last coordinates, vanishing radii, reflection
compatibility and existence of level limits.
-/

module

public import P.Auxiliary.B.BoostedConfigurationEstimatesPart2
public import P.Auxiliary.R.ReflectionEquivalenceUtilitiesPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionPathLevels

abbrev SupportedPath (I : Finset BinaryIndex) : Type := {x : PartitionPath BinaryIndex // IsAdmissible I x}
abbrev PositivePathParameter (I : Finset BinaryIndex) : Type := {p : PartitionPath BinaryIndex × ℝ // IsAdmissible I p.1 ∧ 0 < quantileNorm I p.1}
abbrev LevelIndex (I : Finset BinaryIndex) : Type := SupportedPath I ⊕ PositivePathParameter I

open Classical in
def pathIndex (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : LevelIndex I :=
  .inl (if h : IsAdmissible I x then ⟨x, h⟩ else ⟨PartitionPath.zeroPath, adapted_chain_top_path I⟩)

open Classical in
def parameterIndex (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) (b : ℝ) : LevelIndex I :=
  if h : IsAdmissible I x ∧ 0 < quantileNorm I x then .inr ⟨(x, b), h⟩ else pathIndex I PartitionPath.zeroPath

variable {F F' : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex}

theorem path_index_of_supported (hx : IsAdmissible I x) : pathIndex I x = .inl ⟨x, hx⟩ := by
  rw [pathIndex, dif_pos hx]

theorem parameter_index_of_pos (hx : IsAdmissible I x) (hσ : 0 < quantileNorm I x) (b : ℝ) :
    parameterIndex I x b = .inr ⟨(x, b), hx, hσ⟩ := by
  rw [parameterIndex, dif_pos ⟨hx, hσ⟩]

abbrev TripleIndex : Type := ℕ × ℕ × ℕ
abbrev tripleUltrafilter : Ultrafilter TripleIndex := ultrafilterProd hyperUltrafilter (ultrafilterProd hyperUltrafilter hyperUltrafilter)
abbrev levelUltrafilter : Ultrafilter (ℕ × TripleIndex) := ultrafilterProd hyperUltrafilter tripleUltrafilter

theorem eventually_triple_of_iterated {p : TripleIndex → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (hyperUltrafilter : Filter ℕ), p (n, Ξ, j)) :
    ∀ᶠ σ in (tripleUltrafilter : Filter TripleIndex), p σ :=
  eventually_ultrafilterProd_iff.2 <| h.filter_mono nat_hyperfilter_le_atTop |>.mono fun _ hn =>
    eventually_ultrafilterProd_iff.2 (hn.filter_mono nat_hyperfilter_le_atTop)

theorem eventually_level_of_iterated {p : ℕ × TripleIndex → Prop}
    (h : ∀ m, ∀ᶠ n in atTop, ∀ᶠ Ξ in atTop, ∀ᶠ j in (hyperUltrafilter : Filter ℕ), p (m, n, Ξ, j)) :
    ∀ᶠ z in (levelUltrafilter : Filter (ℕ × TripleIndex)), p z :=
  eventually_ultrafilterProd_iff.2 (.of_forall fun m => eventually_triple_of_iterated (h m))

theorem tendsto_triple_last_hyperfilter : Tendsto (fun σ : TripleIndex => σ.2.2) tripleUltrafilter hyperUltrafilter :=
  (tendsto_snd_product_ultrafilter hyperUltrafilter hyperUltrafilter).comp (tendsto_snd_product_ultrafilter _ _)

theorem tendsto_level_last_hyperfilter : Tendsto (fun z : ℕ × TripleIndex => z.2.2.2) levelUltrafilter hyperUltrafilter :=
  tendsto_triple_last_hyperfilter.comp (tendsto_snd_product_ultrafilter _ _)

theorem tendsto_triple_last_atTop : Tendsto (fun σ : TripleIndex => σ.2.2) tripleUltrafilter atTop :=
  tendsto_triple_last_hyperfilter.mono_right nat_hyperfilter_le_atTop

theorem tendsto_level_last_atTop : Tendsto (fun z : ℕ × TripleIndex => z.2.2.2) levelUltrafilter atTop :=
  tendsto_level_last_hyperfilter.mono_right nat_hyperfilter_le_atTop

theorem eventually_card_le_level_last (I : Finset BinaryIndex) :
    ∀ᶠ z in (levelUltrafilter : Filter (ℕ × TripleIndex)), #I ≤ z.2.2.2 :=
  tendsto_level_last_atTop.eventually_ge_atTop _

theorem one_div_succ_mem_Ioc (m : ℕ) : (1 / (m + 1) : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by simp)⟩

def parameterFamily (F : Flat) (I : Finset BinaryIndex) (p : PositivePathParameter I) (σ : TripleIndex) : Compatibility (CMFieldProperties2 I σ.2.2) :=
  boostedConfig F I p.1.1 p.1.2 (1 / (σ.1 + 1)) σ.2.1 σ.2.2

def weightedColumnBlocks (F : Flat) (I : Finset BinaryIndex) : LevelIndex I → ∀ z : ℕ × TripleIndex, Compatibility (CMFieldProperties2 I z.2.2.2)
  | .inl y, z => canonicalConfig I z.2.2.2 y
  | .inr p, z => scaledSeq (parameterFamily F I) p z

def reflectedLevelFamily (F : Flat) (I : Finset BinaryIndex) (c : LevelIndex I) (z : ℕ × TripleIndex) : Compatibility (CMFieldProperties2 I z.2.2.2) :=
  (weightedColumnBlocks F I c z).reflect2

theorem level_family_path_index (hx : IsAdmissible I x) (z : ℕ × TripleIndex) : weightedColumnBlocks F I (pathIndex I x) z = canonicalConfig I z.2.2.2 x := by
  rw [path_index_of_supported hx]; rfl

theorem reflected_path_index_eqv (hx : IsAdmissible I x) (z : ℕ × TripleIndex) :
    (reflectedLevelFamily F I (pathIndex I x) z).Eqv (canonicalConfig I z.2.2.2 x) := by
  rw [reflectedLevelFamily, level_family_path_index hx]; exact approx_dual_eqv

theorem level_top_eqv_identity (z : ℕ × TripleIndex) : (weightedColumnBlocks F I (pathIndex I PartitionPath.zeroPath) z).IsBasis2 := by
  rw [level_family_path_index (adapted_chain_top_path I)]; exact top_path_approximation_trivial

theorem reflected_level_top_eqv_identity (z : ℕ × TripleIndex) : (reflectedLevelFamily F I (pathIndex I PartitionPath.zeroPath) z).IsBasis2 :=
  have h := reflected_path_index_eqv (F := F) (adapted_chain_top_path I) z
  ⟨h.1.trans top_path_approximation_trivial.1, top_path_approximation_trivial.2.trans h.2⟩

theorem reflect_reflected_level_family (c : LevelIndex I) (z : ℕ × TripleIndex) : (reflectedLevelFamily F I c z).reflect2 = weightedColumnBlocks F I c z :=
  reflect_reflect2 _

theorem parameter_family_radius_bounded : BoundedSupport (tripleUltrafilter : Filter TripleIndex) (parameterFamily F I) := fun p =>
  ⟨3, eventually_triple_of_iterated <| .of_forall fun n => .of_forall fun Ξ =>
    (eventually_threshold_radius_le (F := F) (I := I) (x := p.1.1) (b := p.1.2) (one_div_succ_mem_Ioc n).1.le Ξ).filter_mono
      nat_hyperfilter_le_atTop |>.mono fun _ hj => hj.trans (by linarith [(one_div_succ_mem_Ioc n).2])⟩

theorem level_family_radius_tendsto_zero : VanishingRadius (levelUltrafilter : Filter (ℕ × TripleIndex)) (weightedColumnBlocks F I)
  | .inl y => (tendsto_radius_bound_zero I y).comp tendsto_level_last_atTop
  | .inr p => parameter_family_radius_bounded.scaled p

theorem reflected_level_radius_tendsto_zero : VanishingRadius (levelUltrafilter : Filter (ℕ × TripleIndex)) (reflectedLevelFamily F I) := fun c =>
  (level_family_radius_tendsto_zero c).congr fun _ => (Compatibility.radius_reflect _).symm

theorem eventually_parameter_value_nonpos (hF : F.PositivelyHomogeneous) (p : PositivePathParameter I) :
    ∀ᶠ z in (levelUltrafilter : Filter (ℕ × TripleIndex)), (weightedColumnBlocks F I (.inr p) z).basisPairingEval F ≤ 0 :=
  (eventually_card_le_level_last I).mono fun z hz => (scaled_threshold_score_zero_of_card hF (one_div_succ_mem_Ioc z.1).1.le _ hz).le

theorem exists_path_dominating_level_pair (hF : F.PositivelyHomogeneous) (k : LevelIndex I) : ∃ y, IsAdmissible I y ∧
    ∀ᶠ z in (levelUltrafilter : Filter (ℕ × TripleIndex)),
    ∀ u, (pair2 1 (weightedColumnBlocks F I k z) u).ex F 1 ≤ (pair2 1 (canonicalConfig I z.2.2.2 y) u).ex F 1 := by
  rcases k with y | p
  · exact ⟨y, y.2, .of_forall fun _ _ => le_rfl⟩
  · exact ⟨_, adapted_chain_top_path I, (eventually_parameter_value_nonpos hF p).mono fun _ hz u => (pair_ex_le_identity_of_nonpos one_pos hz u).trans
      ((pair_mono top_path_approximation_trivial.2 (Compatibility.Reaches.refl2 u)).ex_le F one_pos)⟩

theorem eventually_level_pair_bounded (hm : IsVerticalReflection F F') (hF : F.PositivelyHomogeneous) (hF' : F'.PositivelyHomogeneous) (c k : LevelIndex I) :
    ∃ B : ℝ, ∀ᶠ z in (levelUltrafilter : Filter (ℕ × TripleIndex)),
    (pair2 1 (weightedColumnBlocks F I k z) (reflectedLevelFamily F' I c z)).ex F 1 ≤ B := by
  obtain ⟨y, hy, hk⟩ := exists_path_dominating_level_pair hF k
  obtain ⟨y', hy', hc⟩ := exists_path_dominating_level_pair hF' c
  obtain ⟨B, hB⟩ := eventually_pair_ex_bounded F' hy hy' one_pos
  refine ⟨B, ?_⟩
  filter_upwards [hk, hc, tendsto_level_last_atTop.eventually hB] with z h1 h2 h3
  refine (h1 _).trans <| (pair_ex_swap_of_mirror hm (canonicalConfig I z.2.2.2 y) (weightedColumnBlocks F' I c z)).trans_le <|
    (h2 _).trans <| (pair_ex_eq_of_eqv one_pos ⟨Compatibility.Reaches.refl2 _, Compatibility.Reaches.refl2 _⟩ approx_dual_eqv).trans_le h3

abbrev IsLevelLimit (F F' : Flat) (I : Finset BinaryIndex) (r : TaggedMatrixRank (LevelIndex I) (LevelIndex I)) : Prop :=
  ConvergesToForm F (levelUltrafilter : Filter (ℕ × TripleIndex)) 1 (reflectedLevelFamily F' I) (weightedColumnBlocks F I) r

theorem exists_eigen_level_limit (hm : IsVerticalReflection F F') (hF : F.PositivelyHomogeneous) (hF' : F'.PositivelyHomogeneous) (I : Finset BinaryIndex) :
    ∃ r, IsLevelLimit F F' I r ∧ r.IsEigen :=
  exists_eigen_rank_ultralimit F levelUltrafilter one_pos _ _ reflected_level_radius_tendsto_zero level_family_radius_tendsto_zero fun c k => eventually_level_pair_bounded hm hF hF' c k

theorem IsLevelLimit.reflect2 (hm : IsVerticalReflection F F') {r : TaggedMatrixRank (LevelIndex I) (LevelIndex I)} (h : IsLevelLimit F F' I r) :
    IsLevelLimit F' F I r.reflect2 := by
  have h' : ConvergesToForm F' (levelUltrafilter : Filter (ℕ × TripleIndex)) 1 (reflectedLevelFamily F I) (fun c z => (reflectedLevelFamily F' I c z).reflect2)
    r.reflect2 := ConvergesToForm.reflect2 hm @h
  rwa [funext₂ reflect_reflected_level_family] at h'

end AuxiliaryTheory.PlanarValuation.PartitionPathLevels
