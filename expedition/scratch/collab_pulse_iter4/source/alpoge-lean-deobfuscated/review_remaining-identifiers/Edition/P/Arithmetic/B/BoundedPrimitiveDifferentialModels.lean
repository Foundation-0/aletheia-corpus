/- Reading edition
Proves the bounded primitive differential model property from the change-of-derivations
bundle, building a new transcendental generator whose divisor, places and residue degrees
match the given divisor specialization data.
-/

import P.Arithmetic.S.SimpleParameterPencilExistence
import P.Arithmetic.N.NodalReductionParameterTransfer
import P.Arithmetic.C.ComponentSpecialPlacesFinset

noncomputable section
namespace ArithmeticCore.Pipeline
open coordinateData.V IsLocalRing NodalParameterChange
open scoped WithZero

theorem NodalParameterChange.valuation_eq_one_of_inv_le_one2 {F : Type} [Field F] {v : Valuation F ℤᵐ⁰} {y : F} (hyNe3 : y ≠ 0) (h1 : v y ≤ 1)
    (h2 : v y⁻¹ ≤ 1) : v y = 1 := by
  refine le_antisymm h1 ?_
  calc (1 : ℤᵐ⁰) = v y * v y⁻¹ := by rw [← map_mul, mul_inv_cancel₀ hyNe3, map_one]
    _ ≤ v y * 1 := mul_le_mul_right h2 _
    _ = v y := mul_one _

theorem NodalParameterChange.finish (h : HypChangeOfDerivations) {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L]
    [Algebra K L] [hasGraphSizeBound K L] {W : ValuationSubring K} (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} {m : ℕ}
    {Q : Fin m → Place2 K L} (ν : MarkedReductionData W f Q) (c : Preliminaries5 W f) {x₀ x₁ : L} (hx₀ : x₀ ∈ riemannRochSpace c.D) (hx₁ : x₁ ∈ riemannRochSpace c.D)
    (m₀ : ∀ V ∈ residualTranscendenceLocus W f, x₀ ∈ V.V) (m₁ : ∀ V ∈ residualTranscendenceLocus W f, x₁ ∈ V.V) {α β : ResidueField W} (hα : α ≠ 1)
    (hβ : β ≠ 1) {τ : ∀ V : ResidualTranscendentalValuation L W, Place2 (ResidueField W) V.residueField4 → V.residueField4}
    (hz : ∀ V ∈ residualTranscendenceLocus W f, IsAdaptedSectionPair (c.E V) (spec ν V) (τ V) α β (V.reduce2 x₀) (V.reduce2 x₁)) :
    ∃ (η f' : L) (ν' : MarkedReductionData W f' Q),
      principalDivisorOfFunction _ η + c.D = (principalDivisorOfFunction _ f')⁻ ∧ residualTranscendenceLocus W f' = residualTranscendenceLocus W f ∧ ν'.N = ν.N ∧ ν'.points9 = ν.points9 ∧ ν'.HasSimpleMarkedFibersAndDivisor ∧
        ∀ V ∈ residualTranscendenceLocus W f, V.V.valuation η = 1 ∧ (principalDivisorOfFunction (ResidueField W) (V.reduce2 f'))⁻.degree = (c.E V).degree := by
  have hB := h.basic K L W hW
  have u0 : ∀ V ∈ residualTranscendenceLocus W f, V.V.valuation x₀ = 1 := fun V hV => V.reduce_ne_zero_iff.1 (hz V hV).2.2.1
  have hValDiv : ∀ V ∈ residualTranscendenceLocus W f, V.reduce2 (x₁ / x₀) = V.reduce2 x₁ / V.reduce2 x₀ := fun V hV => V.reduce_div (m₁ V hV) (u0 V hV)
  have mv : ∀ V ∈ residualTranscendenceLocus W f, HasTranscendentalResidue K V.V (x₁ / x₀) := fun V hV =>
    ((hB.2.2.1 V).2.2.1 _).2 (by rw [hValDiv V hV]; exact (hz V hV).2.2.2.2.2.2.2)
  obtain ⟨V₀, hClosure2⟩ := (h.closure K L W hW f ν.tr).2.1
  have hTransDiv : Transcendental K (x₁ / x₀) := ((hB.2.2.1 V₀).2.2.2 _ (mv V₀ hClosure2)).1
  have x0 : x₀ ≠ 0 := fun e => hTransDiv (by rw [e, div_zero]; exact isAlgebraic_zero)
  have x1 : x₁ ≠ 0 := fun e => hTransDiv (by rw [e, zero_div]; exact isAlgebraic_zero)
  have un := normalized_sections_generate_unit_ideal h hW ν.tr c hx₀ hx₁ m₀ m₁ fun b hb => (hz b.1 hb).2.2.2.1 b.2
  have t0 := ((h.sections K L W hW f ν.tr).1 c).1
  have hl : ∀ U, LiesOver3 W U → ¬ HasTranscendentalResidue K U f → x₁ / x₀ ∈ localizedCoordinateSubring W f U ∨ (x₁ / x₀)⁻¹ ∈ localizedCoordinateSubring W f U := by
    intro U hU hm
    obtain ⟨a0, a1, e⟩ := un U hU hm
    have t := t0 U hU hm
    rcases e with e | e
    · left
      rw [show x₁ / x₀ = x₁ / c.t (localizedCoordinateSubring W f U) * (x₀ / c.t (localizedCoordinateSubring W f U))⁻¹ by field_simp]
      exact mul_mem a1 e
    · right
      rw [show (x₁ / x₀)⁻¹ = x₀ / c.t (localizedCoordinateSubring W f U) * (x₁ / c.t (localizedCoordinateSubring W f U))⁻¹ by field_simp]
      exact mul_mem a0 e
  have hc := irreducible_cover_eq_of_local_mem h hW ν.tr hTransDiv hl mv
  have gen : ∀ P : Place2 K L, P.1 x₀ = WithZero.exp (c.D P) ∨ P.1 x₁ = WithZero.exp (c.D P) := by
    intro P
    obtain ⟨hU, hS⟩ := hB.2.2.2.2 P
    obtain ⟨a0, a1, e⟩ := un _ hU (hS f).1
    have t := t0 _ hU (hS f).1
    have le := ((h.valuationBounds K L W hW f ν.tr) _ hU).2.2.1
    have key : ∀ x, x ≠ 0 → x / c.t (localizedCoordinateSubring W f (compositeValuationSubring W P)) ∈ localizedCoordinateSubring W f (compositeValuationSubring W P) →
        (x / c.t (localizedCoordinateSubring W f (compositeValuationSubring W P)))⁻¹ ∈ localizedCoordinateSubring W f (compositeValuationSubring W P) → P.1 x = WithZero.exp (c.D P) := by
      intro x hx a b
      have v := valuation_eq_one_of_inv_le_one2 (v := P.1) (div_ne_zero hx t) (((hS _).2.1.1 (le a)).1) (((hS _).2.1.1 (le b)).1)
      rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 t)] at v
      rw [v, P.v_eq_sum_V t, c.generic2]
    exact e.imp (key x₀ x0 a0) (key x₁ x1 a1)
  refine ⟨x₀, x₁ / x₀, transfer h hW ν hTransDiv hc hl, (ratio_pole_divisor_eq_add hx₀ hx₁ x0 x1 gen).symm, hc, rfl, rfl, ⟨?_, ?_⟩,
    fun V hV => ⟨u0 V hV, by rw [hValDiv V hV]; exact (hz V hV).2.2.2.2.2.2.1⟩⟩
  · intro b hb
    have hb' : b ∈ ν.N ∨ b ∈ Set.range ν.points9 := hb
    have hV : b.1 ∈ residualTranscendenceLocus W f := by
      rcases hb' with e | ⟨j, rfl⟩
      · exact ν.on b e
      · exact ν.memCover j
    obtain ⟨a, ha⟩ := residue_surjective (R := W) ((1 - β) / (1 - α))
    have a0 : residue W a ≠ 0 := by
      rw [ha]; exact div_ne_zero (sub_ne_zero.2 hβ.symm) (sub_ne_zero.2 hα.symm)
    refine ⟨a, ?_, ?_⟩
    · rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff, not_lt] at a0
      exact le_antisymm (W.valuation_le_one a) a0
    · rw [b.1.reduce_sub5 (mv _ hV).1 ((b.1.above _).2 a.2), hValDiv _ hV, b.1.reduce_algebraMap3, ha]
      exact ((hz b.1 hV).2.2.2.2.1 b.2 ((mem_spec_iff ν).2 hb')).2.2
  · intro b hb
    rw [hc] at hb
    rw [hValDiv _ hb]
    exact (hz b.1 hb).2.2.2.2.2.1 b.2

theorem primitive_model_of_change_of_derivations (h : HypChangeOfDerivations) : PrescribedPoleDegreeReduction := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c hc
  classical
  have hB := h.basic K L W hW
  haveI := hB.1
  haveI := hB.2.1
  have hClosure := h.closure K L W hW f ν.tr
  let τ : ∀ V : ResidualTranscendentalValuation L W, Place2 (ResidueField W) V.residueField4 → V.residueField4 := fun V P => V.reduce2 (c.t (GoodReductionData.localizedCoordinateSubring ⟨V, P⟩ f))
  have hτ : ∀ V ∈ residualTranscendenceLocus W f, ∀ P, P.1 (τ V P) = WithZero.exp (c.E V P) := fun V hV P => by
    rw [P.v_eq_sum_V (V.reduce_ne_zero_iff.2 (c.unit ⟨V, P⟩ hV)), c.closed ⟨V, P⟩ hV]
  have st : ∀ V : ResidualTranscendentalValuation L W, ∃ T : Finset (ResidueField W), V ∈ residualTranscendenceLocus W f → ∀ α β, α ∉ T → β ∉ T → α ≠ β →
      α ≠ 1 → β ≠ 1 → ∃ z₀ z₁, IsAdaptedSectionPair (c.E V) (spec ν V) (τ V) α β z₀ z₁ := fun V => by
    by_cases hV : V ∈ residualTranscendenceLocus W f
    · haveI := (hB.2.2.1 V).1
      have e1 := card_spec_le_special_count ν V
      have e2 := hc V hV
      simp only [ResidualTranscendentalValuation.g] at e2
      obtain ⟨T, hT⟩ := exists_adapted_section_pair_off_finite_set h.hCombination4 h.fiberCardinality (E := c.E V) (S := spec ν V) (τ := τ V) (fun P _ => hτ V hV P)
        (by omega)
      exact ⟨T, fun _ => hT⟩
    · exact ⟨∅, fun h => absurd h hV⟩
  choose T hT using st
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset (insert 1 (hClosure.1.toFinset.biUnion T))
  obtain ⟨β, hβ⟩ := Infinite.exists_notMem_finset (insert α (insert 1 (hClosure.1.toFinset.biUnion T)))
  simp only [Finset.mem_insert, Finset.mem_biUnion, Set.Finite.mem_toFinset, not_or, not_exists, not_and] at hα hβ
  have fin : ∀ V : ResidualTranscendentalValuation L W, ∃ z : V.residueField4 × V.residueField4, V ∈ residualTranscendenceLocus W f → IsAdaptedSectionPair (c.E V) (spec ν V) (τ V) α β z.1 z.2 :=
    fun V => by
      by_cases hV : V ∈ residualTranscendenceLocus W f
      · obtain ⟨z₀, z₁, hz⟩ := hT V hV α β (hα.2 V hV) (hβ.2.2 V hV) (Ne.symm hβ.1) hα.1 hβ.2.1
        exact ⟨(z₀, z₁), fun _ => hz⟩
      · exact ⟨(0, 0), fun h => absurd h hV⟩
  choose z hz using fin
  have hlift := h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) fun V hV _ => by
    have e2 := hc V hV
    have : ν.componentBranchCount V ≤ ν.formally_smooth_special_fiber V := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have : 0 ≤ ν.componentBranchCount V := Nat.cast_nonneg _
    omega
  have glue : ∀ (s : ∀ V : ResidualTranscendentalValuation L W, V.residueField4) (a : ResidueField W), (∀ V ∈ residualTranscendenceLocus W f, s V ∈ riemannRochSpace (c.E V)) →
      (∀ V ∈ residualTranscendenceLocus W f, ∀ P ∈ spec ν V, P.ev (s V / τ V P) = a) → c.IsCompatibleSection s := by
    intro s a hs ha
    refine ⟨hs, fun b b' hb hb' e => ?_⟩
    by_cases hNe66 : b = b'
    · subst hNe66; rfl
    · have ex := (h.exact K L W hW f m Q ν).2.1
      have n1 := (ex b b' hb hb' e hNe66).1
      have hIdxNe := (ex b' b hb' hb e.symm (Ne.symm hNe66)).1
      exact (ha b.1 hb b.2 ((mem_spec_iff ν).2 (.inl n1))).trans (ha b'.1 hb' b'.2 ((mem_spec_iff ν).2 (.inl hIdxNe))).symm
  obtain ⟨x₀, hx₀, hVProp5⟩ := hlift (fun V => (z V).1) (glue _ (1 - α) (fun V hV => (hz V hV).1)
    fun V hV P hP => ((hz V hV).2.2.2.2.1 P hP).1)
  obtain ⟨x₁, hx₁, hxOneReduction⟩ := hlift (fun V => (z V).2) (glue _ (1 - β) (fun V hV => (hz V hV).2.1)
    fun V hV P hP => ((hz V hV).2.2.2.2.1 P hP).2.1)
  refine finish h hW ν c hx₀ hx₁ (fun V hV => (hVProp5 V hV).1) (fun V hV => (hxOneReduction V hV).1) hα.1 hβ.2.1 (τ := τ)
    fun V hV => ?_
  rw [(hVProp5 V hV).2, (hxOneReduction V hV).2]
  exact hz V hV

end ArithmeticCore.Pipeline
