/- Reading edition
Shows that elements eventually matching the growth sum of generators are closed under box
sums, scaling, averaging and translation, and that the resulting closure is a closed cone
preserved isometrically.
-/

module

public import P.PrimeCoordinates.E.EvenOddShearCompatibilityPart3

import P.PrimeCoordinates.S.ShearCompatibleVectorClosurePart2

import P.PrimeCoordinates.F.FibreInterpolationOrthogonality

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace ShearSymmetry

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

theorem nondegenerate_generator_family (g : LinearGroup p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    Uniform2 fun ω α => evenLinearForm (survives g (i α)) ω :=
  nondegenerate_coord_forms_of_embedding evenEmbedding g i

theorem expansion_is_generator (g : LinearGroup p j) (l : ℕ) : (coordinateExpansion evenEmbedding g l).Is (evenLinearForm (survives g l)) :=
  coord_expansion_is_form evenEmbedding g l

theorem nondegenerate_of_nonzero_reduction {a : LevelVector p j} (h : reduceCoeffs a ≠ 0) : Uniform2 (evenLinearForm a) := by
  obtain ⟨g, hg⟩ := exists_uniform_realization (m := 1) (fun _ => a) (linearIndependent_unique_iff.2 h)
    ⟨fun _ => 0, fun x y _ => Subsingleton.elim x y⟩
  rw [← (hg 0 : survives g 0 = a)]
  exact nondegenerate_coord_form evenEmbedding g 0

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) {G : LevelFunction W j} (hG : Good D η l j G)

include h hG

private theorem pairing_growthSum_signedCoordSum {g : LinearGroup p j} {d : ℕ} {β : ℕ →₀ ℝ} (hg : finitaryLinearGroup.Support2 g d) (hβ : β.support ⊆ Finset.range d) :
    pairing2 (truncatedSum G d) (weightedBoxSum W evenEmbedding g β) = (β.sum fun _ b => b) * (j * dyadicScale η) := by
  have hN := growth_up_massNormalized h hG
  show pairing2 (V evenEmbedding (LevelFunction.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [columnBox_one_eq hN hg]
  exact gram_columnBox_signedSum hN hβ

private theorem gram_weightedSum_of_supported {d : ℕ} {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    pairing2 (truncatedSum G d) (weightedBoxSum W evenEmbedding g β) = (β.sum fun _ b => b) * (j * dyadicScale η) :=
  pairing_growthSum_signedCoordSum h hG hg hβ

private theorem gram_weightedSum_sum {d : ℕ} {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    pairing2 (truncatedSum G d) (weightedBoxSum W evenEmbedding g (∑ v ∈ C, β v)) = ∑ v ∈ C, pairing2 (truncatedSum G d) (weightedBoxSum W evenEmbedding g (β v)) := by
  have hn := growth_up_massNormalized h hG
  have hk : truncatedSum G d ∈ IsFiberStable W evenEmbedding g := Set.mem_of_eq_of_mem (columnBox_one_eq hn hg) (columnBox_mem_polar hn.symmetric2.eqv)
  refine ((represents_signedCoordinateSum_finset_sum evenEmbedding g C β).inner_eq_integral_mul _ hk).trans (Finset.sum_congr rfl ?_)
  intro v _
  exact ((represents_signedCoordinateSum evenEmbedding g (β v)).inner_eq_integral_mul _ hk).symm

theorem generatorSum_eq_of_span_eq (g g' : LinearGroup p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (survives g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (survives g' '' s')) :
    ExpansionWitness G g s = ExpansionWitness G g' s' :=
  columnBox_eq_of_span_eq (ι := evenEmbedding) (growth_up_massNormalized h hG) e

theorem eventually_fixed_and_eq_generatorSum (g : LinearGroup p j) : ∀ᶠ d in atTop, (evenCoordinateAction W j).toFiltration3 g (truncatedSum G d) = truncatedSum G d ∧ truncatedSum G d = ExpansionWitness G g (Finset.range d) := by
  have hN := growth_up_massNormalized h hG
  filter_upwards [finitaryLinearGroup.eventually_supportedOn g] with d hd
  have hr := columnBox_one_eq (ι := evenEmbedding) hN hd
  refine ⟨?_, hr⟩
  rw [even_coordinate_action_apply]
  show rho2 _ evenEmbedding g • V evenEmbedding (LevelFunction.up (j + 1) G) 1 (Finset.range d) = V evenEmbedding (LevelFunction.up (j + 1) G) 1 (Finset.range d)
  rw [rho_smul_columnBox hN.symmetric2.eqv, mul_one, hr]

theorem eventually_gram_weightedSum (g : LinearGroup p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, pairing2 (truncatedSum G d) (weightedBoxSum W evenEmbedding g β) = (β.sum fun _ b => b) * (j * dyadicScale η) := by
  filter_upwards [eventually_supported_range g β] with d hd
  exact pairing_growthSum_signedCoordSum h hG hd.1 hd.2

theorem gram_le_gram_weightedSum {d : ℕ} {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : IsShearCompatible d g β u) : pairing2 (truncatedSum G d) u ≤ pairing2 (truncatedSum G d) (weightedBoxSum W evenEmbedding g β) := by
  rw [pairing_growthSum_signedCoordSum h hG hg hβ]
  exact gram_columnBox_le_of_shearCompatible (growth_up_massNormalized h hG) hg hβ hu

theorem box_preserves_gram_equality {d : ℕ} {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : IsShearCompatible d g β u) (hu' : IsShearCompatible d g β' u')
    (e : pairing2 (truncatedSum G d) u = pairing2 (truncatedSum G d) (weightedBoxSum W evenEmbedding g β)) (e' : pairing2 (truncatedSum G d) u' = pairing2 (truncatedSum G d) (weightedBoxSum W evenEmbedding g β')) :
    IsShearCompatible d g (β + β') (u ⊞₂ u') ∧ pairing2 (truncatedSum G d) (u ⊞₂ u') = pairing2 (truncatedSum G d) (weightedBoxSum W evenEmbedding g (β + β')) ∧
      pairing2 (truncatedSum G d) (u ⊞₂ u') = pairing2 (truncatedSum G d) u + pairing2 (truncatedSum G d) u' := by
  have hs : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have P := ShearSymmetry.box_preserves_gram_equality hu hu'
  have up := gram_le_gram_weightedSum h hG hg hs P
  have low : pairing2 (truncatedSum G d) u + pairing2 (truncatedSum G d) u' ≤ pairing2 (truncatedSum G d) (u ⊞₂ u') := by
    exact inner_box_left_of_compatible (truncatedSum G d) u u'
  have t := pairing_growthSum_signedCoordSum h hG hg hs
  rw [pairing_growthSum_signedCoordSum h hG hg hβ] at e
  rw [pairing_growthSum_signedCoordSum h hG hg hβ'] at e'
  rw [t, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at up ⊢
  exact ⟨P, by linarith, by linarith⟩

theorem eventualEquality_weightedSum (g : LinearGroup p j) (β : ℕ →₀ ℝ) : EventuallyMatchesGrowth G g β (weightedBoxSum W evenEmbedding g β) :=
  (eventually_supported_range g β).mono fun _ hd => ⟨isShearCompatible_signedCoordinateSum hd.1 hd.2, rfl⟩

theorem eventualEquality_zero_weights (g : LinearGroup p j) {y : W.M.F} (hy : AvoidsLevelCoordinates p j y) : EventuallyMatchesGrowth G g 0 y := by
  have hN := growth_up_massNormalized h hG
  obtain ⟨I, hI, hO⟩ := hy
  filter_upwards [finitaryLinearGroup.eventually_supportedOn g] with d hd
  refine ⟨isShearCompatible_zero_of_avoidsLevel ⟨I, hI, hO⟩, ?_⟩
  rw [signedCoordinateSum_zero, inner_zero_right2]
  show pairing2 (V evenEmbedding (LevelFunction.up (j + 1) G) 1 (Finset.range d)) y = 0
  rw [columnBox_one_eq hN hd]
  exact gram_eq_zero_of_disjoint_support (disjoint_initialCoordSet_of_avoids (fun l => hO _) d).symm (columnBox_inFixedPolar hN.symmetric2) (supportedOn_columnBox hN.symmetric2.eqv hd) hI

theorem eventualEquality_single_weight (g : LinearGroup p j) (i : ℕ) {x : LevelFunction W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E => ϱ • partitionValue W E)
    (hip : ∀ L, Uniform2 L → pairing2 (x L) (G.up (j + 1) L) = ϱ * (j * dyadicScale η)) :
    EventuallyMatchesGrowth G g (Finsupp.single i ϱ) (x (evenLinearForm (survives g i))) := by
  have hN := growth_up_massNormalized h hG
  filter_upwards [(finitaryLinearGroup.eventually_supportedOn g).and (eventually_gt_atTop i)] with d ⟨hd, hi⟩
  refine ⟨shearCompatible_single_gram hd hi hx hle, ?_⟩
  have hs : (Finsupp.single i (ϱ : ℝ)).support ⊆ Finset.range d :=
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hi))
  have hEmbeddingIndex := nondegenerate_coord_form evenEmbedding g i
  rw [pairing_growthSum_signedCoordSum h hG hd hs, Finsupp.sum_single_index rfl, ← hip _ hEmbeddingIndex, inner_comm (x (coordForm evenEmbedding g i))]
  show pairing2 (V evenEmbedding (LevelFunction.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [columnBox_one_eq hN hd]
  exact gram_columnBox_of_fixed hN.symmetric2 (Finset.mem_range.2 hi) fun σ hσ => by rw [hx σ _ hEmbeddingIndex, hσ]

theorem EventuallyMatchesGrowth.box {g : LinearGroup p j} {β β'} {u u' : W.M.F} (hu : EventuallyMatchesGrowth G g β u) (hu' : EventuallyMatchesGrowth G g β' u') :
    EventuallyMatchesGrowth G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', eventually_supported_range g β, eventually_supported_range g β'] with d ⟨p₁, e₁⟩ ⟨p₂, e₂⟩ ⟨hd, hβ⟩ ⟨_, hβ'⟩
  exact (AuxiliaryTheory.PrimeCoordinates.box_preserves_gram_equality h hG hd hβ hβ' p₁ p₂ e₁ e₂).imp_right And.left

theorem EventuallyMatchesGrowth.smul {g : LinearGroup p j} {β} {u : W.M.F} (hu : EventuallyMatchesGrowth G g β u) (c : ℝ≥0) : EventuallyMatchesGrowth G g ((c : ℝ) • β) (c • u) := by
  filter_upwards [hu] with d ⟨hp, e⟩
  exact ⟨isShearCompatible_smul hp c, by rw [signedCoordinateSum_smul, inner_smul_right2, inner_smul_right2, e]⟩

theorem EventuallyMatchesGrowth.average2 {g : LinearGroup p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, EventuallyMatchesGrowth G g β (u i)) (N : ℕ) : EventuallyMatchesGrowth G g β (prefixBarycenter u N) := by
  have off : ∀ i, AvoidsOddCoordinates p j (u i) := fun i => (hu i).exists.choose_spec.1.1
  have ev : ∀ᶠ d in atTop, ∀ i ∈ Finset.range (N + 1), IsShearCompatible d g β (u i) ∧ pairing2 (truncatedSum G d) (u i) = pairing2 (truncatedSum G d) (weightedBoxSum W evenEmbedding g β) :=
    (eventually_all_finset _).2 fun i _ => hu i
  filter_upwards [ev, eventually_supported_range g β] with d hd ⟨hg, hβ⟩
  have P := isShearCompatible_frobeniusLift off fun i hi => (hd i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).1
  refine ⟨P, le_antisymm (gram_le_gram_weightedSum h hG hg hβ P) ?_⟩
  have low := (uniform_barycenter_properties u N).1 (truncatedSum G d)
  rw [Finset.sum_congr rfl fun i hi => by rw [inner_comm, (hd i hi).2], Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ (by positivity)] at low
  linarith [inner_comm (weightedBoxSum W evenEmbedding g β) (truncatedSum G d), inner_comm (prefixBarycenter u N) (truncatedSum G d)]

theorem EventuallyMatchesGrowth.eval2 {g : LinearGroup p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, EventuallyMatchesGrowth G g (β v) (z v)) (s) :
    EventuallyMatchesGrowth G g (∑ v ∈ C, β v) (fibreInterp p C z s) := by
  have ev := (eventually_supported_range g (∑ v ∈ C, β v)).and ((eventually_all_finset C).2 fun v hWitness =>
    (hz v hWitness).and (eventually_supported_range g (β v)))
  filter_upwards [ev] with d ⟨⟨hd, hs⟩, hWitness⟩
  have P := isShearCompatible_fibreInterp (fun v hv' => (hWitness v hv').1.1) s
  refine ⟨P, le_antisymm (gram_le_gram_weightedSum h hG hd hs P) ?_⟩
  rw [pairing_growthSum_signedCoordSum h hG hd hs, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl), Finset.sum_mul]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun v hv' => ?_) (sum_gram_le_projective_op_gram _)
  rw [(hWitness v hv').1.2, pairing_growthSum_signedCoordSum h hG hd (hWitness v hv').2.2]

theorem EventuallyMatchesGrowth.move {g : LinearGroup p j} {β} {u : W.M.F} (hu : EventuallyMatchesGrowth G g β u) (g' : LinearGroup p j) :
    EventuallyMatchesGrowth G (g' * g) β (rho2 _ evenEmbedding g' • u) := by
  have hN := growth_up_massNormalized h hG
  filter_upwards [hu, eventually_supported_range g β, finitaryLinearGroup.eventually_supportedOn g', finitaryLinearGroup.eventually_supportedOn (g' * g)] with d ⟨hp, e⟩ ⟨hd, hβ⟩ hd' hdAux4
  refine ⟨isShearCompatible_rho_smul hd hβ hd' hp, ?_⟩
  have fix : rho2 (p ^ (j + 1)) evenEmbedding g' • truncatedSum G d = truncatedSum G d := by
    show rho2 _ evenEmbedding g' • V evenEmbedding (LevelFunction.up (j + 1) G) 1 (Finset.range d) = V evenEmbedding (LevelFunction.up (j + 1) G) 1 (Finset.range d)
    rw [rho_smul_columnBox hN.symmetric2.eqv, mul_one, ← columnBox_one_eq hN hd']
  rw [pairing_growthSum_signedCoordSum h hG hdAux4 hβ, ← pairing_growthSum_signedCoordSum h hG hd hβ, ← e, ← inner_smul_smul2 (rho2 (p ^ (j + 1)) evenEmbedding g') (truncatedSum G d) u, fix]

theorem EventuallyMatchesGrowth.congr {g g' : LinearGroup p j} {β β'} {u : W.M.F} (hu : EventuallyMatchesGrowth G g β u) (e : weightedBoxSum W evenEmbedding g β = weightedBoxSum W evenEmbedding g' β') :
    EventuallyMatchesGrowth G g' β' u := by
  filter_upwards [hu, eventually_supported_range g β, eventually_supported_range g' β'] with d hd ⟨hg, hβ⟩ ⟨hg', hβ'⟩
  obtain ⟨τ, hτ⟩ := exists_renaming_even_to_odd W j d
  have hO : weightedBoxSum W oddEmbedding g β = weightedBoxSum W oddEmbedding g' β' := by rw [← hτ g β hg hβ, ← hτ g' β' hg' hβ', e]
  obtain ⟨⟨hoff, hOffCondition, hshift⟩, hip⟩ := hd
  exact ⟨⟨hoff, hOffCondition, fun σ hσ => hO ▸ hshift σ hσ⟩, e ▸ hip⟩

theorem weightedSum_eq_of_span_eq (g g' : LinearGroup p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (survives g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (survives g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : weightedBoxSum W evenEmbedding g β = weightedBoxSum W evenEmbedding g' β' := by
  have hind : ∀ (t : Finset ℕ) (γ : ℕ →₀ ℝ), (∀ i, γ i = if i ∈ t then (ϱ : ℝ) else 0) →
      γ = (ϱ : ℝ) • ∑ l ∈ t, Finsupp.single l 1 := by
    intro t γ hγ
    ext i
    rw [hγ, Finsupp.smul_apply, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have hSpanEq : ∀ {g g' : LinearGroup p j} {s s' : Finset ℕ}, Submodule.span (ZMod (p ^ (j + 1))) (survives g '' s) =
      Submodule.span (ZMod (p ^ (j + 1))) (survives g' '' s') → determinedBy (fun ω (l : s) => coordForm evenEmbedding g l ω) fun ω (l : s') => coordForm evenEmbedding g' l ω :=
    fun e ω ω' hz => funext fun l => determinedBy_coord_forms_of_mem_span (by rw [← e]; exact Submodule.subset_span ⟨l, l.2, rfl⟩) ω ω' hz
  rw [hind s β hβ, hind s' β' hβ', signedCoordinateSum_smul, signedCoordinateSum_smul, signedCoordinateSum_indicator_eq_partition, signedCoordinateSum_indicator_eq_partition, partitionElement_eq_of_refines (hSpanEq e) (hSpanEq e.symm)]

theorem isSubcone_and_isClosed (g : LinearGroup p j) : IsBoxCone (growthMatchingClosure G g) ∧ IsClosed (growthMatchingClosure G g) := by
  refine ⟨IsBoxCone.closure2 ⟨⟨0, ?_⟩, fun c u ⟨β, hu⟩ => ⟨_, EventuallyMatchesGrowth.smul h hG hu c⟩,
    fun u ⟨β, hu⟩ u' ⟨β', hu'⟩ => ⟨_, EventuallyMatchesGrowth.box h hG hu hu'⟩⟩, isClosed_closure⟩
  simpa [signedCoordinateSum_zero] using eventualEquality_weightedSum h hG g 0

private theorem eventually_pairing_eq_of_matches {g : LinearGroup p j} {β : ℕ →₀ ℝ} {u : W.M.F} (hu : EventuallyMatchesGrowth G g β u) :
    ∀ᶠ d in atTop, pairing2 (truncatedSum G d) u = (β.sum fun _ b => b) * (j * dyadicScale η) :=
  (hu.and (eventually_gram_weightedSum h hG g β)).mono fun _ hd => hd.1.2.trans hd.2

variable (T : EquivariantAsymptoticLimit (evenCoordinateAction W j) (truncatedSum G))

theorem map_preserves_cone_geometry {g : LinearGroup p j} {u u' : W.M.F} (hu : u ∈ growthMatchingClosure G g) (hu' : u' ∈ growthMatchingClosure G g) :
    dist (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u') = dist u u' ∧ T.inducedMap.toFiltration3 (u ⊞₂ u') = T.inducedMap.toFiltration3 u ⊞₂ T.inducedMap.toFiltration3 u' ∧
      pairing2 (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u') = pairing2 u u' := by
  set S : Set W.M.F := {u | ∃ β, EventuallyMatchesGrowth G g β u}
  have hS : ∀ x ∈ S ×ˢ S, dist (T.inducedMap.toFiltration3 x.1) (T.inducedMap.toFiltration3 x.2) = dist x.1 x.2 := by
    rintro ⟨x, y⟩ ⟨⟨β, hx⟩, ⟨β', hy⟩⟩
    refine (EquivariantAsymptoticLimit.transfer_dist_box_of_additivity T ?_).1
    filter_upwards [eventually_pairing_eq_of_matches h hG hx, eventually_pairing_eq_of_matches h hG hy, eventually_pairing_eq_of_matches h hG (EventuallyMatchesGrowth.box h hG hx hy)] with d e e' e''
    rw [e, e', e'', Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  have hmem : (u, u') ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hu, hu'⟩
  have hdist : dist (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u') = dist u u' :=
    Set.EqOn.closure (f := fun x : W.M.F × W.M.F => dist (T.inducedMap.toFiltration3 x.1) (T.inducedMap.toFiltration3 x.2)) (g := fun x => dist x.1 x.2) hS
      (by have := T.inducedMap.lipschitz_one_transfer.continuous; fun_prop) continuous_dist hmem
  have hip : pairing2 (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u') = pairing2 u u' := by
    have e := dist_sq_eq_norm_sq_sub_inner (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u')
    have e' := dist_sq_eq_norm_sq_sub_inner u u'
    rw [hdist, T.inducedMap.normOf_transfer, T.inducedMap.normOf_transfer] at e
    linarith
  exact ⟨hdist, T.inducedMap.transfer_add_of_inner_eq hip, hip⟩

theorem map_finite_average {g : LinearGroup p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ growthMatchingClosure G g) (N : ℕ) :
    T.inducedMap.toFiltration3 (prefixBarycenter u N) = prefixBarycenter (fun i => T.inducedMap.toFiltration3 (u i)) N :=
  map_barycenter_of_isometry_on ((isSubcone_and_isClosed h hG g).1.closed_convex_nonempty isClosed_closure) (fun _ hx _ hy => (map_preserves_cone_geometry h hG T hx hy).1) hu N

theorem map_projective_evaluation {g : LinearGroup p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, EventuallyMatchesGrowth G g (β v) (z v)) (s) :
    T.inducedMap.toFiltration3 (fibreInterp p C z s) = fibreInterp p C (fun v => T.inducedMap.toFiltration3 (z v)) s := by
  refine T.bot C z s ?_
  have hEventuallyGramEq : ∀ᶠ d in atTop, ∀ v ∈ C, pairing2 (truncatedSum G d) (z v) = ((β v).sum fun _ b => b) * (j * dyadicScale η) :=
    (eventually_all_finset C).2 fun v hWitness => eventually_pairing_eq_of_matches h hG (hz v hWitness)
  filter_upwards [hEventuallyGramEq, eventually_pairing_eq_of_matches h hG (EventuallyMatchesGrowth.eval2 h hG C hz s)] with d e e'
  rw [e', Finset.sum_congr rfl e, ← Finset.sum_mul, Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]

end AuxiliaryTheory.PrimeCoordinates
