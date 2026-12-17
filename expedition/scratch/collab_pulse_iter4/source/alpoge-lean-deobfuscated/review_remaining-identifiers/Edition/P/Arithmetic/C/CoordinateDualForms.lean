/- Reading edition
Combines multiplicity comparisons with the grid boundary hypothesis to build differential
forms of weight sixteen that are units in the marked subring, establishing the coordinate
dual hypothesis.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain

namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V IsLocalRing WithZero
open scoped Classical
namespace CoordinateDualForms
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ} {Q : Fin m → Place2 K L}

theorem uniform_approx_bound (ν : MarkedReductionData W f Q) (V : ResidualTranscendentalValuation L W) : ν.componentBranchCount V ≤ ν.formally_smooth_special_fiber V := by
  unfold MarkedReductionData.formally_smooth_special_fiber; omega

theorem count_lt_imported_of_marked (ν : MarkedReductionData W f Q) (i : Fin m) : ν.componentBranchCount (ν.points9 i).1 < ν.formally_smooth_special_fiber (ν.points9 i).1 := by
  have : 0 < (Finset.univ.filter fun j => (ν.points9 j).1 = (ν.points9 i).1).card := Finset.card_pos.2 ⟨i, by simp⟩
  unfold MarkedReductionData.formally_smooth_special_fiber; omega

variable [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L]

theorem genus_zero_and_injective_of_weight (h : WithGridBoundary) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : MarkedReductionData W f Q) (hGenusBound4 : 3 < 2 * genus2 K L + m)
    {V₀ : ResidualTranscendentalValuation L W} (h₀ : V₀ ∈ residualTranscendenceLocus W f) (wt : 2 * V₀.g - 2 + ν.formally_smooth_special_fiber V₀ ≤ 1) (lt : ν.componentBranchCount V₀ < ν.formally_smooth_special_fiber V₀) :
    V₀.g = 0 ∧ ∀ a ∈ ν.N, ∀ a' ∈ ν.N, a.1 = V₀ → a'.1 = V₀ → a.localizedCoordinateSubring f = a'.localizedCoordinateSubring f → a = a' := by
  have two := (h.exact K L W hW f m Q ν).2.1
  have hCount := ν.count
  obtain ⟨b, b', hb, mb', l, hCompare⟩ : ∃ b b' : GoodReductionData L W, b.1 = V₀ ∧ b'.1 ∈ residualTranscendenceLocus W f ∧ b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f ∧
      b'.1 ≠ V₀ := by
    by_contra! c
    have e := h.connected K L W hW f ν.tr {V₀} (by simpa using h₀) ⟨_, rfl⟩ c
    rw [MarkedReductionData.formally_smooth_special_fiber, MarkedReductionData.componentBranchCount, Finset.filter_true_of_mem fun b a => show b.1 = V₀ from e.ge (ν.on b a),
      Finset.filter_true_of_mem fun j _ => show (ν.points9 j).1 = V₀ from e.ge (ν.memCover j), Finset.card_univ,
      Fintype.card_fin] at wt
    rw [← e, finsum_mem_singleton] at hCount
    omega
  have ne : b ≠ b' := fun e => hCompare (e ▸ hb)
  obtain ⟨bN, only⟩ := two b b' (hb ▸ h₀) mb' l ne
  unfold MarkedReductionData.componentBranchCount at lt
  set A := ν.N.filter fun b => b.1 = V₀
  have hMemA : ∀ b, b ∈ A ↔ b ∈ ν.N ∧ b.1 = V₀ := fun b => Finset.mem_filter
  have hbMem := (hMemA b).2 ⟨bN, hb⟩
  have pos := Finset.card_pos.2 ⟨b, hbMem⟩
  have : 0 ≤ V₀.g := Int.natCast_nonneg _
  refine ⟨by omega, fun c a c' a' p p' q => by_contra fun n => ?_⟩
  have key : ∀ d ∈ ν.N, d.1 = V₀ → b.localizedCoordinateSubring f = d.localizedCoordinateSubring f → d = b := fun d x y z =>
    (only d (ν.on d x) z).resolve_right fun e => hCompare (e ▸ y)
  have : 2 < A.card := Finset.two_lt_card.2 ⟨b, hbMem, c, (hMemA _).2 ⟨a, p⟩, c', (hMemA _).2 ⟨a', p'⟩,
    fun e => n (e.symm.trans (key c' a' p' (by rw [e]; exact q)).symm),
    fun e => n ((key c a p (by rw [e]; exact q.symm)).trans e), n⟩
  omega

theorem scaleParameter (h : WithGridBoundary) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : MarkedReductionData W f Q) (T : ν.HasSimpleMarkedFibersAndDivisor) (i : Fin m)
    (c : Preliminaries5 W f) (e : ∀ P, isAboveMarked ν i P → c.D P = 0) {z : L} (hz : z ∈ riemannRochSpace c.D) (hV : z ∈ (ν.points9 i).1.V)
    (v : (ν.points9 i).2.1 ((ν.points9 i).1.reduce2 z) = exp (c.E (ν.points9 i).1 (ν.points9 i).2)) : IsSubringUnit (markedSubring ν i) z := by
  obtain ⟨-, -, hPointBound, -, hPointEq⟩ := h.hExistsPoint K L W hW f m Q ν T i
  obtain ⟨-, -, -, hb, -⟩ := h.basic K L W hW
  obtain ⟨-, -, le, inv, -⟩ := h.valuationBounds K L W hW f ν.tr _ (hb (ν.points9 i)).1
  have u := c.unit _ (ν.memCover i)
  have t0 : c.t (markedSubring ν i) ≠ 0 := fun q => by simp [q] at u
  have a : (c.t (markedSubring ν i))⁻¹ ∈ markedSubring ν i := (hPointBound _).2 ⟨(ValuationSubring.valuation_le_one_iff _ _).1 (by simp [u]),
    fun P q => by rw [map_inv₀, P.v_eq_sum_V t0, ← q, ← c.generic2, e P q]; simp⟩
  have a' := (hPointEq _ a).2.2.1
  rw [(ν.points9 i).1.reduce_inv3 u, map_inv₀, (ν.points9 i).2.v_eq_sum_V ((ν.points9 i).1.reduce_ne_zero_iff.2 u), ← c.closed _ (ν.memCover i),
    ← v] at a'
  have m : z ∈ markedSubring ν i := (hPointBound _).2 ⟨hV, fun P q => by simpa [e P q] using mem_riemann_roch_iff_valuation_le.1 hz P⟩
  refine ⟨fun q => by simpa [q, ResidualTranscendentalValuation.residue_zero] using v.symm, m, inv _ m
    (((ValuationSubring.valuation_le_one_iff _ _).2 (le m)).antisymm (not_lt.1 fun s => ?_))⟩
  exact (((hb _).2 _).2.2.1 s).2.not_ge ((inv_le_one₀ (by simp [v, pos_iff_ne_zero])).1 a')

end CoordinateDualForms
open CoordinateDualForms

theorem coordDual_of_gridBoundary (h : WithGridBoundary) : CurveHeightHypotheses.ExistsIntegralDerivativeForm := by
  intro K L _ _ _ _ _ _ W hW f m Q ν T i st hGenusBound4 d C hd hC
  obtain ⟨-, p2, -, hP2Prop, -⟩ := h.hExistsPoint K L W hW f m Q ν T i
  obtain ⟨-, ⟨c₁, D₁, E₁⟩, -⟩ := h.toImportedCharts K L W hW f m Q ν T d C hd hC
  obtain ⟨⟨c₂, D₂, E₂, E₂'⟩, -⟩ := (h.residueGluingAndLifting K L W hW f m Q ν).2 _ (ν.memCover i) (ν.off i) (Q i) (ν.centre i).symm
  have add := (h.sections K L W hW f ν.tr).2.2
  obtain ⟨c₃, -, D₃, E₃⟩ := add c₁ c₂ (-1)
  obtain ⟨c, -, D, E⟩ := add c₃ c₃ 15
  have deg : ∀ V ∈ residualTranscendenceLocus W f, (c.E V).degree = 16 * (2 * V.g - 2 + ν.formally_smooth_special_fiber V - (c₂.E V).degree) := fun V a => by
    simp only [E, E₃, map_add, map_zsmul, E₁ V a, smul_eq_mul]; ring
  have val : ∀ P, c.D P = (16 • (C + ∑ j, point2 (Q j) - point2 (Q i)) : Divisor3 K L) P + 16 * P.ord2 (d f) := fun P => by
    simp only [D, D₃, D₁, D₂, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, principal_divisor_apply, smul_eq_mul,
      nsmul_eq_mul]
    push_cast; ring
  obtain ⟨z, hz, r, v⟩ := h.gridBoundary K L W hW f m Q ν c _ (ν.memCover i) (ν.off i) (fun V a q => by
    have := st V a
    have := uniform_approx_bound ν V
    rw [deg V a, E₂' V q, map_zero]; omega) (by
    have := st _ (ν.memCover i)
    have lt := count_lt_imported_of_marked ν i
    rw [deg _ (ν.memCover i), E₂, Finsupp.degree_single]
    by_cases q : 2 * (ν.points9 i).1.g - 2 + ν.formally_smooth_special_fiber (ν.points9 i).1 ≤ 1
    · obtain ⟨g, s⟩ := genus_zero_and_injective_of_weight h hW ν hGenusBound4 (ν.memCover i) q lt
      exact .inr ⟨g, by omega, s⟩
    · exact .inl (by omega))
  have d0 := derivation_ne_zero_of_transcendental3 hd ν.tr
  refine ⟨z * d f ^ 16, mem_riemann_roch_iff_valuation_le.2 fun P => ?_, ?_⟩
  · rw [map_mul, map_pow, P.v_eq_sum_V d0, ← exp_nsmul, eq_sub_of_add_eq (val P).symm, sub_eq_add_neg, exp_add]
    exact mul_le_mul' (mem_riemann_roch_iff_valuation_le.1 hz P) (by simp)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ d0)]
  refine ⟨r, scaleParameter h hW ν T i c (fun P q => ?_) hz (r _ (ν.memCover i)) v⟩
  have o : P.ord2 (d f) = -C P := by
    have := (deriv_uniformizer_ne_zero_and_val_eq hd P (hP2Prop P q).1).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at this
    rw [hC P, neg_neg, Place2.ord2, this, Place2.ord2]
  have s : (∑ j, point2 (Q j) : Divisor3 K L) P = point2 (Q i) P := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_single i (fun j _ n => Finsupp.single_eq_of_ne' fun e => n (ν.inj ?_)) (by simp)
    exact p2 _ (ν.memCover j) ((ν.centre j).trans (e ▸ q))
  rw [val, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.add_apply, s, o]
  simp

end ArithmeticCore.Pipeline.CurveHeightHypotheses
