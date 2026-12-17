/- Reading edition
Proves invariance of irreducible components and preservation of local ring equality when
replacing a transcendental parameter by a locally integral alternative, and transfers
nodal reduction data to the new parameter.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.NodalParameterChange
open coordinateData.V IsLocalRing

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]
  {W : ValuationSubring K}

theorem composite_valuation_ring_properties (h : HypChangeOfDerivations) (hW : ∀ q : ℚ, (q : K) ∈ W) (b : GoodReductionData L W) :
    LiesOver3 W b.ring ∧ ∀ x, ¬ HasTranscendentalResidue K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.reduce2 x) ≤ 1) ∧
      (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.reduce2 x) < 1) :=
  (h.basic K L W hW).2.2.2.1 b

theorem normalized_sections_generate_unit_ideal (h : HypChangeOfDerivations) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} (hf : Transcendental K f)
    (c : Preliminaries5 W f) {x₀ x₁ : L} (h₀ : x₀ ∈ riemannRochSpace c.D) (h₁ : x₁ ∈ riemannRochSpace c.D) (m₀ : ∀ V ∈ residualTranscendenceLocus W f, x₀ ∈ V.V)
    (m₁ : ∀ V ∈ residualTranscendenceLocus W f, x₁ ∈ V.V) (hDichotomy10 : ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f →
      b.2.1 (b.1.reduce2 x₀) = WithZero.exp (c.E b.1 b.2) ∨ b.2.1 (b.1.reduce2 x₁) = WithZero.exp (c.E b.1 b.2))
    (U : ValuationSubring L) (hU : LiesOver3 W U) (hm : ¬ HasTranscendentalResidue K U f) :
    x₀ / c.t (localizedCoordinateSubring W f U) ∈ localizedCoordinateSubring W f U ∧ x₁ / c.t (localizedCoordinateSubring W f U) ∈ localizedCoordinateSubring W f U ∧
      ((x₀ / c.t (localizedCoordinateSubring W f U))⁻¹ ∈ localizedCoordinateSubring W f U ∨ (x₁ / c.t (localizedCoordinateSubring W f U))⁻¹ ∈ localizedCoordinateSubring W f U) := by
  obtain ⟨-, s2⟩ := (h.sections K L W hW f hf).1 c
  refine ⟨(s2 x₀ h₀ m₀).1 U hU hm, (s2 x₁ h₁ m₁).1 U hU hm, ?_⟩
  obtain ⟨b, hb1, hb⟩ := (h.basisBounds K L W hW f hf U hU hm).1
  rw [← hb]
  obtain ⟨hBase, hB⟩ := composite_valuation_ring_properties h hW b
  have key : ∀ x, x ∈ riemannRochSpace c.D → (∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V) →
      b.2.1 (b.1.reduce2 x) = WithZero.exp (c.E b.1 b.2) → (x / c.t (b.localizedCoordinateSubring f))⁻¹ ∈ b.localizedCoordinateSubring f := by
    intro x hx hxMem ex
    have mem : x / c.t (b.localizedCoordinateSubring f) ∈ b.localizedCoordinateSubring f := by rw [hb]; exact (s2 x hx hxMem).1 U hU hm
    obtain ⟨-, -, hValBoundFst, hValBoundSnd, -⟩ := (h.valuationBounds K L W hW f hf) b.ring hBase
    refine hValBoundSnd _ mem ?_
    have hu := c.unit b hb1
    have hDecompNeZero : b.1.reduce2 (c.t (b.localizedCoordinateSubring f)) ≠ 0 := b.1.reduce_ne_zero_iff.2 hu
    have hValExp : b.2.1 (b.1.reduce2 (c.t (b.localizedCoordinateSubring f))) = WithZero.exp (c.E b.1 b.2) := by
      rw [b.2.v_eq_sum_V hDecompNeZero, c.closed b hb1]
    have r : b.1.reduce2 (x / c.t (b.localizedCoordinateSubring f)) = b.1.reduce2 x / b.1.reduce2 (c.t (b.localizedCoordinateSubring f)) := b.1.reduce_div (hxMem _ hb1) hu
    have v1 : b.2.1 (b.1.reduce2 (x / c.t (b.localizedCoordinateSubring f))) = 1 := by
      rw [r, map_div₀, ex, hValExp, div_self WithZero.exp_ne_zero]
    have norm_lt_iff_entries : ¬ b.ring.valuation (x / c.t (b.localizedCoordinateSubring f)) < 1 := fun l => by
      have := ((hB _).2.2.1 l).2
      rw [v1] at this
      exact lt_irrefl _ this
    exact le_antisymm ((b.ring.valuation_le_one_iff _).2 (hValBoundFst mem)) (not_lt.1 norm_lt_iff_entries)
  rcases hDichotomy10 b hb1 with e | e
  · exact .inl (key x₀ h₀ m₀ e)
  · exact .inr (key x₁ h₁ m₁ e)

theorem irreducible_cover_eq_of_local_mem (h : HypChangeOfDerivations) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} (hf : Transcendental K f)
    (hf' : Transcendental K f') (hl : ∀ U, LiesOver3 W U → ¬ HasTranscendentalResidue K U f → f' ∈ localizedCoordinateSubring W f U ∨ f'⁻¹ ∈ localizedCoordinateSubring W f U)
    (hWitness : ∀ V ∈ residualTranscendenceLocus W f, HasTranscendentalResidue K V.V f') : residualTranscendenceLocus W f' = residualTranscendenceLocus W f := by
  ext V
  refine ⟨fun hV => ?_, hWitness V⟩
  by_contra hn
  have hValAux := ((h.valuationBounds K L W hW f hf) V.V V.above).2.2.2.2.2.2.1 hn
  have nm : ∀ x ∈ localizedCoordinateSubring W f V.V, ¬ HasTranscendentalResidue K V.V x := fun x hx hSym => by
    obtain ⟨a, -, ha⟩ := hValAux x hx
    exact not_le.2 ha (hSym.2 a)
  rcases hl V.V V.above hn with e | e
  · exact nm _ e hV
  · have := (h.closure K L W hW f' hf').2.2.1
    exact nm _ e (show V ∈ residualTranscendenceLocus W f'⁻¹ by rw [this]; exact hV)

theorem local_ring_eq_transfer (h : HypChangeOfDerivations) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} (hf : Transcendental K f)
    (hf' : Transcendental K f') (hl : ∀ U, LiesOver3 W U → ¬ HasTranscendentalResidue K U f → f' ∈ localizedCoordinateSubring W f U ∨ f'⁻¹ ∈ localizedCoordinateSubring W f U)
    {U U' : ValuationSubring L} (hU : LiesOver3 W U) (hm : ¬ HasTranscendentalResidue K U f) (hU' : LiesOver3 W U')
    (e : localizedCoordinateSubring W f U = localizedCoordinateSubring W f U') : localizedCoordinateSubring W f' U = localizedCoordinateSubring W f' U' :=
  (((h.valuationBounds K L W hW f hf) U hU).2.2.2.2.2.2.2.2 f' hf' (hl U hU hm)).2 U' hU' e

def transfer (h : HypChangeOfDerivations) (hW : ∀ q : ℚ, (q : K) ∈ W) {f f' : L} {m : ℕ} {Q : Fin m → Place2 K L}
    (ν : MarkedReductionData W f Q) (hf' : Transcendental K f') (hc : residualTranscendenceLocus W f' = residualTranscendenceLocus W f)
    (hl : ∀ U, LiesOver3 W U → ¬ HasTranscendentalResidue K U f → f' ∈ localizedCoordinateSubring W f U ∨ f'⁻¹ ∈ localizedCoordinateSubring W f U) : MarkedReductionData W f' Q where
  N := ν.N
  points9 := ν.points9
  tr := hf'
  on b hb := hc ▸ ν.on b hb
  memCover j := hc ▸ ν.memCover j
  pair b hb := by
    obtain ⟨b', hb', ne, e⟩ := ν.pair b hb
    exact ⟨b', hb', ne, local_ring_eq_transfer h hW ν.tr hf' hl (composite_valuation_ring_properties h hW b').1 ((composite_valuation_ring_properties h hW b').2 f).1
      (composite_valuation_ring_properties h hW b).1 e⟩
  off := ν.off
  inj := ν.inj
  centre j := local_ring_eq_transfer h hW ν.tr hf' hl (composite_valuation_ring_properties h hW _).1 ((composite_valuation_ring_properties h hW _).2 f).1
    ((h.basic K L W hW).2.2.2.2 (Q j)).1 (ν.centre j)
  count := by rw [hc]; exact ν.count

end ArithmeticCore.Pipeline.NodalParameterChange
