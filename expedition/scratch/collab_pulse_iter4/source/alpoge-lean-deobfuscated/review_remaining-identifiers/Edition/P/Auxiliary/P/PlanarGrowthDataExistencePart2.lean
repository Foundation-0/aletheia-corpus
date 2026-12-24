/- Reading edition
Defines planar growth data with nodes, clusters and segments toward selected points,
together with a growth-function predicate, and constructs such data for finite point
samples inside compact convex sets.
-/

module

public import P.Auxiliary.G.GradedValuationBasicApiPart2
import P.Auxiliary.E.ExposedPointSeparatedApproximationPart2
import P.Auxiliary.P.PlanarSupportPairSelectorsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {B : Type} [Fintype B] [DecidableEq B]

structure PlanarGrowthData (B : Type) : Type 1 where
  A : Type
  C : Type
  J : Type
  [fintypeA : Fintype A]
  [decidableEqA : DecidableEq A]
  [fintypeC : Fintype C]
  [decidableEqC : DecidableEq C]
  [fintypeJ : Fintype J]
  [decidableEqJ : DecidableEq J]
  node : A → B
  pos : A → EuclideanPlane
  indexOf : A → Option C
  nodeOfIndex : C → B
  selectedPoint : J → A
  component3 : J → C
  position2 : J → EuclideanPlane
  γ : J → ℝ
  pt : B → Bool

attribute [instance] PlanarGrowthData.fintypeA PlanarGrowthData.decidableEqA PlanarGrowthData.fintypeC PlanarGrowthData.decidableEqC PlanarGrowthData.fintypeJ PlanarGrowthData.decidableEqJ

namespace PlanarGrowthData
variable (D : PlanarGrowthData B)

def nodePoints (b : B) : Set EuclideanPlane := nodePositions D.node D.pos b
def segmentNode (j : D.J) : B := D.node (D.selectedPoint j)
def segmentLength (j : D.J) : ℝ := dist (D.pos (D.selectedPoint j)) (D.position2 j)
def clusterWeight (i : D.C) : ℝ := ∑ j with D.component3 j = i, D.γ j
def segmentPoint (j : D.J) (t : ℝ) : EuclideanPlane := AffineMap.lineMap (D.pos (D.selectedPoint j)) (D.position2 j) t
def interpolatedPoints (t : D.J → ℝ) (b : B) : Set EuclideanPlane :=
  D.pos '' {a | D.node a = b ∧ D.indexOf a = none} ∪ (fun j => D.segmentPoint j (t j)) '' {j | D.segmentNode j = b}
def combined_hypotheses (i : D.C) : Set EuclideanPlane :=
  D.pos '' {a | D.node a = D.nodeOfIndex i ∧ D.indexOf a ≠ some i} ∪ D.position2 '' {j | D.component3 j = i}
def IsRetained (a : D.A) : Prop := D.indexOf a ≠ none ∨ D.pt (D.node a) = true

structure Good (ε γ₀ : ℝ) : Prop where
  jet_block_map_eq_top : Function.Surjective D.node
  hNodeOfIndex : ∀ a i, D.indexOf a = some i → D.node a = D.nodeOfIndex i
  hIndexOfEdge : ∀ j, D.indexOf (D.selectedPoint j) = some (D.component3 j)
  ptFalse : ∀ i, D.pt (D.nodeOfIndex i) = false
  hPtZero2 : ∀ b, D.pt b = true → halfSupportIntegral2 (D.nodePoints b) = 0
  segment_endpoint_mem_region : ∀ j, D.position2 j ∈ convexHull ℝ (D.nodePoints (D.segmentNode j))
  residueCount_pos2 : ∀ j, 0 < D.segmentLength j
  gamma_nonneg2 : ∀ j, 0 ≤ D.γ j
  hGammaLower : ∀ i, γ₀ ≤ D.clusterWeight i
  lin : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) → ∀ b,
    halfSupportIntegral2 (D.nodePoints b) - ∑ j with D.segmentNode j = b, t j * D.γ j ≤ halfSupportIntegral2 (D.interpolatedPoints t b)
  rem : ∀ i, halfSupportIntegral2 (D.combined_hypotheses i) ≤ halfSupportIntegral2 (D.nodePoints (D.nodeOfIndex i)) - D.clusterWeight i
  small : ∑ i, halfSupportIntegral2 (D.pos '' {a | D.indexOf a = some i}) ≤ ε
  scheme_base_of_smooth_curve_inputs : ∀ b, (∃ a, D.node a = b ∧ D.IsRetained a) ∧
    halfSupportIntegral2 (D.nodePoints b) - ε ≤ halfSupportIntegral2 (D.pos '' {a | D.node a = b ∧ D.IsRetained a})

end PlanarGrowthData

section PlanarGrowth2
open SeparatedPoints
variable {K : B → Set EuclideanPlane} {ε r γ₀ : ℝ} {P : B → Finset EuclideanPlane}

private theorem exists_ball_assignment (hC : SeparatedApproximation K ε P r γ₀) (V : B → Finset EuclideanPlane) :
    ∃ indexOf : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, indexOf a = some i ↔ a.1 = i.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i.2 : EuclideanPlane) r := by
  classical
  have uniq : ∀ (a : Σ b, V b) (i i' : Σ b, P b),
      a.1 = i.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i.2 : EuclideanPlane) r →
      a.1 = i'.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i'.2 : EuclideanPlane) r → i = i' := by
    rintro ⟨b, v⟩ ⟨c, p, hp⟩ ⟨c', q, hq⟩ ⟨rfl, h⟩ ⟨rfl, h'⟩
    rw [Metric.mem_ball] at h h'
    by_contra hNonzero
    have hpq : p ≠ q := fun e => hNonzero (by subst e; rfl)
    linarith [hC.separated4 _ p hp q hq hpq, dist_triangle_left p q (v : EuclideanPlane)]
  refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i.2 : EuclideanPlane) r
    then some h.choose else none, fun a i => ?_⟩
  dsimp only
  by_cases h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i.2 : EuclideanPlane) r
  · rw [dif_pos h, Option.some_inj]
    exact ⟨fun e => (by subst e; exact h.choose_spec), fun hi => uniq a _ _ h.choose_spec hi⟩
  · rw [dif_neg h]
    exact ⟨fun e => (nomatch e), fun hi => (h ⟨i, hi⟩).elim⟩

private theorem exists_growth_data_of_samples (hC : SeparatedApproximation K ε P r γ₀) (hε : 0 < ε)
    (hK : ∀ b, Bornology.IsBounded (K b)) (V : B → Finset EuclideanPlane) (hNonzero : ∀ b, (V b).Nonempty)
    (hPSubV : ∀ b, P b ⊆ V b) (hVK : ∀ b, (V b : Set EuclideanPlane) ⊆ K b)
    (hIntegralGap : ∀ b, halfSupportIntegral2 (K b) - γ₀ ≤ halfSupportIntegral2 (V b))
    (hout : ∀ b, ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D : PlanarGrowthData B, D.Good ε γ₀ ∧ ∀ b, D.nodePoints b = V b := by
  classical
  obtain ⟨indexOf, hcap⟩ := exists_ball_assignment hC V
  let pos : (Σ b, V b) → EuclideanPlane := fun a => a.2
  have hPosImageFiberEq : ∀ b, pos '' {a | a.1 = b} = V b := fun b => by
    ext q
    refine ⟨?_, fun hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩⟩
    rintro ⟨⟨c, v, hWitness⟩, rfl, rfl⟩
    exact hWitness
  have hPosImageBounded : ∀ T, Bornology.IsBounded (pos '' T) := fun T => ((Set.toFinite T).image _).isBounded
  have hFiberNonempty : ∀ b, {a : Σ b, V b | a.1 = b}.Nonempty := fun b =>
    let ⟨v, hWitness⟩ := hNonzero b; ⟨⟨b, v, hWitness⟩, rfl⟩
  have hValueNeNone : ∀ b, ∀ p (hp : p ∈ P b), indexOf ⟨b, p, hPSubV b hp⟩ ≠ none := fun b p hp => by
    rw [(hcap _ ⟨b, p, hp⟩).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩]
    exact Option.some_ne_none _
  have hFiberAtINonempty : ∀ i : Σ b, P b, (outsideClass Sigma.fst indexOf Sigma.fst i).Nonempty := fun i => by
    obtain ⟨q, hq, hqr⟩ := hout i.1 i.2 i.2.2
    exact ⟨⟨i.1, q, hq⟩, rfl, fun h => hqr ((hcap _ _).1 h).2⟩
  choose k hk using fun b => exists_support_selector pos (Set.toFinite _) (hFiberNonempty b)
  choose x hx using fun i => exists_support_selector pos (Set.toFinite _) (hFiberAtINonempty i)
  have hM : SupportSelectors Sigma.fst pos indexOf Sigma.fst k x :=
    ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  letI : Fintype (Pair (Sigma.fst : (Σ b, V b) → B) indexOf Sigma.fst) :=
    @Fintype.ofFinite _ Pair.finite_pairs
  refine ⟨{
      A := (Σ b, V b), C := (Σ b, P b), J := Pair (Sigma.fst : (Σ b, V b) → B) indexOf Sigma.fst,
      node := Sigma.fst, pos := pos, indexOf := indexOf, nodeOfIndex := Sigma.fst, selectedPoint := Pair.selectedPoint,
      component3 := Pair.classIndex, position2 := fun j => pos j.outsidePoint, γ := fun j => j.lossWeight pos k x,
      pt := fun b => decide (K b).Subsingleton },
    ⟨fun b => hFiberNonempty b, fun a i h => ((hcap a i).1 h).1, fun j => j.selected_class_eq, fun i =>
      decide_eq_false fun hs => Finset.ne_empty_of_mem i.2.2 (hC.point _ hs), fun b hb => ?_,
      fun j => subset_convexHull ℝ _ ⟨j.outsidePoint, j.outside_mem.1.trans (hM.selected_node_eq j).symm, rfl⟩, fun j => ?_,
      fun j => hM.averaged_pair_nonneg j, fun i => ?_, fun t _ b => hM.ratio_scalar_descends t b, fun i => ?_, ?_,
      fun b => ?_⟩, fun b => hPosImageFiberEq b⟩
  · obtain ⟨v, hWitness⟩ := hNonzero b
    dsimp only [PlanarGrowthData.nodePoints, nodePositions]
    rw [hPosImageFiberEq, ((of_decide_eq_true hb).anti (hVK b)).eq_singleton_of_mem hWitness, halfPerimeter_singleton]
  · refine dist_pos.2 fun he => j.outside_mem.2 ((hcap _ _).2 ⟨j.outside_mem.1, ?_⟩)
    rw [← show (j.selectedPoint.2 : EuclideanPlane) = j.outsidePoint.2 from he]
    exact ((hcap _ _).1 j.selected_class_eq).2
  · dsimp only [PlanarGrowthData.clusterWeight]
    rw [hM.sum_weights_eq_integral_sub i, hPosImageFiberEq]
    refine le_trans ?_ (sub_le_sub_left (halfPerimeter_mono ?_
      ((hK i.1).subset (Set.diff_subset (t := Metric.ball (i.2 : EuclideanPlane) r)))) _)
    · linarith [hIntegralGap i.1, hC.support_integral_gap i.1 i.2 i.2.2]
    · rintro _ ⟨⟨c, v, hWitness⟩, ⟨rfl, hc⟩, rfl⟩
      exact ⟨hVK _ hWitness, fun hb => hc ((hcap _ _).2 ⟨rfl, hb⟩)⟩
  · dsimp only [PlanarGrowthData.combined_hypotheses, PlanarGrowthData.nodePoints, PlanarGrowthData.clusterWeight, nodePositions]
    rw [hM.sum_weights_eq_integral_sub i, sub_sub_cancel]
    refine (congrArg halfSupportIntegral2 (Set.union_eq_left.2 ?_)).le
    rintro _ ⟨j, rfl, rfl⟩
    exact ⟨j.outsidePoint, j.outside_mem, rfl⟩
  · refine (Finset.sum_le_sum (g := fun _ => Real.pi * r) fun i _ => ?_).trans
      (le_of_eq_of_le ?_ hC.small)
    · refine (halfPerimeter_le_of_near (Bornology.isBounded_singleton (x := (i.2 : EuclideanPlane))) hC.r_pos.le
        ?_).trans (by rw [halfPerimeter_singleton, zero_add])
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_coe,
        nsmul_eq_mul, Nat.cast_sum]
  · dsimp only [PlanarGrowthData.nodePoints, nodePositions]
    rw [hPosImageFiberEq]
    by_cases hs : (K b).Subsingleton
    · obtain ⟨a, ha⟩ := hFiberNonempty b
      obtain ⟨v, hWitness⟩ := hNonzero b
      refine ⟨⟨a, ha, Or.inr (decide_eq_true (by subst ha; exact hs))⟩, ?_⟩
      rw [(hs.anti (hVK b)).eq_singleton_of_mem hWitness, halfPerimeter_singleton]
      exact le_trans (by linarith) (halfPerimeter_nonneg (hPosImageBounded _))
    · obtain ⟨⟨p, hp⟩, hPointProperty⟩ := hC.full b hs
      refine ⟨⟨⟨b, p, hPSubV b hp⟩, rfl, Or.inl (hValueNeNone b p hp)⟩,
        le_trans ?_ (halfPerimeter_mono (K := P b) (fun q hq => ?_) (hPosImageBounded _))⟩
      · linarith [halfPerimeter_mono (hVK b) (hK b)]
      · exact ⟨⟨b, q, hPSubV b hq⟩, ⟨rfl, Or.inl (hValueNeNone b q hq)⟩, rfl⟩

end PlanarGrowth2

theorem exists_uniform_growth_data (K : B → Set EuclideanPlane)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset EuclideanPlane, (∀ b, (S b : Set EuclideanPlane) ⊆ K b) →
      ∃ D : PlanarGrowthData B, D.Good ε γ₀ ∧ ∀ b, (S b : Set EuclideanPlane) ⊆ D.nodePoints b ∧ D.nodePoints b ⊆ K b := by
  classical
  have hK' : ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := SeparatedPoints.exists_separated_approximation K hK' hε
  refine ⟨γ₀, hC.hGammaPos, fun S hS => ?_⟩
  choose V hNonzero hSubset33 hPSubV hVK hIntegralGap hout using hC.exists_finite_enlargement hK' S hS
  obtain ⟨D, hD, hWitness⟩ :=
    exists_growth_data_of_samples hC hε (fun b => (hK b).2.1.isBounded) V hNonzero hPSubV hVK hIntegralGap hout
  exact ⟨D, hD, fun b => by rw [hWitness]; exact ⟨Finset.coe_subset.2 (hSubset33 b), hVK b⟩⟩

end AuxiliaryTheory.PlanarValuation
