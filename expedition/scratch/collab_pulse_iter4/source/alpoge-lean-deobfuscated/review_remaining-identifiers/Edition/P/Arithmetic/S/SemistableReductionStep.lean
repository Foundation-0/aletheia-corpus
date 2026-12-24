/- Reading edition
Constructs the trivial divisor specialization datum and finds an auxiliary transcendental
function controlling non-flat places, then proves the semistable property from the Serre
uniformity bundle.
-/

import P.Arithmetic.N.NearestNeighborForestSelection
import P.Arithmetic.S.SeparatedCentersAndResidueDegreeBounds

namespace ArithmeticCore.Pipeline
open coordinateData.V IsLocalRing IntermediateField Module
open scoped Classical

namespace SemistableReduction3
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {x : L}

noncomputable def triv (W : ValuationSubring K) (f : L) : Preliminaries5 W f where
  t _ := 1
  D := 0
  E _ := 0
  unit _ _ := map_one _
  generic2 Q := by simp [Place2.ord2]
  closed b _ := by simp [Place2.ord2, ResidualTranscendentalValuation.reduce_one4]

variable [IsAlgClosed K] [hasGraphSizeBound K L] [CharZero K] (h : HypFiniteUnionOfResidualLoci) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem exists_transcendental_genus_bound (hx : Transcendental K x) (T : Finset K) (hT : 1 < T.card) :
    ∃ (f : L) (S : Finset (GoodReductionData L W)), Transcendental K f ∧
      (∀ b, b ∈ S ↔ b.1 ∈ residualTranscendenceLocus W f ∧ ¬ Flat x T b.ring.toSubring) ∧
      (∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → Flat x T b.ring.toSubring → Flat x T (b.localizedCoordinateSubring f)) ∧
      (finrank K⟮x⟯ L : ℤ) * (T.card - 1) ≤ ∑ᶠ V ∈ residualTranscendenceLocus W f, (2 * V.g - 2) + S.card := by
  obtain ⟨C, a, c1, c2, hFirstProp, hMidProp, hLastProp⟩ := exists_nearest_neighbor_forest (fun c c' : K => W.valuation (c - c')) T (Finset.card_pos.1 (by omega))
  let z : K → L := fun c => baseChange3 x (a c) (c - a c)
  have ne : ∀ c ∈ C, c - a c ≠ 0 := fun c hc => sub_ne_zero.2 (hFirstProp c hc).2.symm
  have hTranscendental : ∀ c ∈ C, Transcendental K (z c) := fun c hc => transcendental_scaled_generator hx (ne c hc)
  obtain ⟨f, hf, hJoinProp, hJoinSpec⟩ := h.join K L W hq (C.image z) (.image (Finset.card_pos.1 (by omega)) _)
    (Finset.forall_mem_image.2 hTranscendental)
  have j : ∀ V, V ∈ residualTranscendenceLocus W f ↔ ∃ c ∈ C, HasTranscendentalResidue K V.V (z c) := fun V => by
    rw [hJoinProp]; simp [residualTranscendenceLocus]
  have fin := (h.closure K L W hq f hf).1
  choose S hS using finite_nonflat_residue_places h hq hx T
  refine ⟨f, fin.toFinset.sigma S, hf, fun b => ?_, fun b hb => ?_, ?_⟩
  · rw [Finset.mem_sigma, fin.mem_toFinset, hS]
  · obtain ⟨c, hc, m⟩ := (j _).1 hb
    exact flat_of_flat_ring h hq hf b (hFirstProp c hc).1 m (hJoinSpec _ ((h.basic K L W hq).2.2.2.1 b).1 _ (Finset.mem_image_of_mem z hc))
  have e1 : ∀ c ∈ C, (finrank K⟮x⟯ L : ℤ) = ∑ V ∈ fin.toFinset with HasTranscendentalResidue K V.V (z c),
      (finrank (ResidueField W)⟮V.reduce2 (z c)⟯ V.residueField4 : ℤ) := fun c hc => by
    have s : residualTranscendenceLocus W (z c) = ↑(fin.toFinset.filter fun V => HasTranscendentalResidue K V.V (z c)) := Set.ext fun V => by
      rw [Finset.mem_coe, Finset.mem_filter, fin.mem_toFinset, j]
      exact ⟨fun m => ⟨⟨c, hc, m⟩, m⟩, fun m => m.2⟩
    rw [← adjoin_scaled_generator_eq (a := a c) (ne c hc), ← (h.frame K L W hq _ (hTranscendental c hc)).1, s, finsum_mem_coe_finset,
      Nat.cast_sum]
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, Finset.card_sigma, Nat.cast_sum, ← Finset.sum_add_distrib, ← c2,
    Nat.cast_add_one, add_sub_cancel_right, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_congr rfl e1]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun V hV => ?_
  rw [← Finset.sum_filter]
  obtain ⟨c, hc⟩ := (j V).1 (fin.mem_toFinset.1 hV)
  have sub := Finset.filter_subset (fun c => HasTranscendentalResidue K V.V (z c)) C
  obtain ⟨c₀, d1, d2, d3⟩ := hLastProp _ sub ⟨c, Finset.mem_filter.2 hc⟩
  exact weightedComponent h hq V a _ (fun c hc => ⟨c1 (sub hc), (hFirstProp c (sub hc)).1⟩) (fun c hc => (Finset.mem_filter.1 hc).2)
    (fun c hc c' hc' => hMidProp c (sub hc) c' (sub hc')) d1 d2 d3 (S V) fun P => (hS V P).2

end SemistableReduction3
open SemistableReduction3

theorem semistable_of_serre_uniformity (h : HypFiniteUnionOfResidualLoci) : MarkedReductionExistence := by
  intro K L _ _ _ _ _ _ W hq m Q hQ
  obtain ⟨x, hx, -⟩ := hasGraphSizeBound.ex (k := K) (F := L)
  obtain ⟨T₀, H⟩ := h.fiberCardinality K L x hx
  let T : Finset K := {0, 1} ∪ T₀ ∪ Finset.univ.image fun j => (Q j).ev x
  have hT : 1 < T.card := Finset.one_lt_card.2 ⟨0, by simp [T], 1, by simp [T], zero_ne_one⟩
  obtain ⟨A, hA⟩ := exists_finset_poles_or_values hx T
  have hQMem : ∀ j, Q j ∈ A := fun j => (hA _).2 (.inr (by simp [T]))
  obtain ⟨f, S, hf, s1, s2, hSpec⟩ := exists_transcendental_genus_bound h hq hx T hT
  rw [(H T A hA).2 fun t ht => by simp [T, ht]] at hSpec
  have hApplied := h.sublatticeTriv K L W hq f hf (triv W f) S fun b hb => ((s1 b).1 hb).1
  have fin := (h.closure K L W hq f hf).1
  have e : ∑ᶠ V ∈ residualTranscendenceLocus W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ residualTranscendenceLocus W f, (V.g - 1) := by
    simp only [finsum_mem_eq_finite_toFinset_sum _ fin, Finset.mul_sum, mul_sub, mul_one]
  simp only [triv, map_zero, finsum_zero, zero_add] at hApplied
  have up : ∀ U, LiesOver3 W U → ¬ Flat x T U.toSubring → ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → b.localizedCoordinateSubring f = localizedCoordinateSubring W f U →
      b ∈ S := fun U hU n b hMem176 hNotMem72 =>
    (s1 b).2 ⟨hMem176, fun c => n (Flat.mono (h.valuationBounds K L W hq f hf U hU).2.2.1 (hNotMem72 ▸ s2 b hMem176 c))⟩
  obtain ⟨-, -, -, hBasicProp, hBasicSpec⟩ := h.basic K L W hq
  have a1 : ∀ P ∈ A, ∃ b ∈ S, b.localizedCoordinateSubring f = localizedCoordinateSubring W f (compositeValuationSubring W P) := fun P hP => by
    obtain ⟨b, hMem176, hNotMem72⟩ := (h.basisBounds K L W hq f hf _ (hBasicSpec P).1 ((hBasicSpec P).2 f).1).1
    exact ⟨b, up _ (hBasicSpec P).1 (not_flat_of_pole_or_exceptional h hq (Finset.card_pos.1 (by omega)) P ((hA P).1 hP)) b hMem176 hNotMem72, hNotMem72⟩
  obtain ⟨inj, N, n1, hRankProp, hRankBound, hRankSpec⟩ := injOn_and_paired_subset_of_card_le S A (fun b => b.localizedCoordinateSubring f) (fun P => localizedCoordinateSubring W f (compositeValuationSubring W P)) a1 (fun b hb => by
    have n := ((s1 b).1 hb).2
    exact by_contra fun c => n (flat_of_unique_cover h hq hx hf b
      (fun b' hMem176 hNotMem72 => by_contra fun d => c (.inl ⟨b', up _ (hBasicProp b).1 n b' hMem176 hNotMem72, d, hNotMem72⟩))
      fun P p1 p2 => c (.inr ⟨P, (hA P).2 p2, p1⟩))) (by omega)
  choose μ m1 hTagEq4 using fun j => a1 _ (hQMem j)
  exact ⟨f, ⟨⟨N, μ, hf, fun b hb => ((s1 b).1 (n1 hb)).1, fun j => ((s1 _).1 (m1 j)).1, hRankBound,
    fun j c => hRankSpec _ c _ (hQMem j) (hTagEq4 j).symm,
    fun j j' c => hQ (inj (hQMem j) (hQMem j') ((hTagEq4 j).symm.trans (c ▸ hTagEq4 j'))), hTagEq4, by omega⟩⟩⟩

end ArithmeticCore.Pipeline
