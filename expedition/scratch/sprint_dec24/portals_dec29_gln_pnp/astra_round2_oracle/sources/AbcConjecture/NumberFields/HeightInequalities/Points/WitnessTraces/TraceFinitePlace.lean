import AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.AlgebraicStatements

namespace AbcNumberFields.Extra.Points.TraceWitnessOf

open NumberField Module Polynomial IsDedekindDomain

private lemma le_one_iff_valuation {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : F) :
    w a ≤ 1 ↔ (FinitePlace.maximalIdeal w).valuation F a ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem traceFinite : TraceFinite := by
  intro F E _ _ _ _ _ _ w n m x ω e f he hf hω hx
  set v := (FinitePlace.maximalIdeal w).valuation F
  have hO : Valuation.Integers v v.integer := Valuation.integer.integers v
  have hZ : ∀ {y : E}, IsIntegral ℤ y → IsIntegral v.integer y := fun hy => hy.tower_top
  have hfO : ∀ k j, IsIntegral v.integer (algebraMap F E (f k j)) := fun k j => by
    have hmem : f k j ∈ v.integer := (le_one_iff_valuation w _).1 (hf k j)
    have := isIntegral_algebraMap (R := v.integer) (A := E) (x := ⟨f k j, hmem⟩)
    rw [IsScalarTower.algebraMap_apply v.integer F E] at this
    exact this
  have hc : ∀ k, IsIntegral v.integer (∑ j, e k j * algebraMap F E (f k j)) := fun k =>
    IsIntegral.sum _ fun j _ => (hZ (he k j)).mul (hfO k j)
  have hxO : IsIntegral v.integer x := by
    let c : Fin n → integralClosure v.integer E := fun k => ⟨_, hc k⟩
    have hmon : (X ^ n + ∑ k : Fin n, C (c k) * X ^ (k : ℕ)).Monic :=
      monic_X_pow_add (degree_sum_fin_lt _)
    have hxA : IsIntegral (integralClosure v.integer E) x :=
      ⟨_, hmon, by simpa [eval₂_finsetSum, c] using hx⟩
    exact isIntegral_trans x hxA
  have htr := Algebra.isIntegral_trace (L := F) ((hZ hω).mul hxO)
  exact (le_one_iff_valuation w _).2 (hO.isIntegral_iff_v_le_one.1 htr)

end AbcNumberFields.Extra.Points.TraceWitnessOf
