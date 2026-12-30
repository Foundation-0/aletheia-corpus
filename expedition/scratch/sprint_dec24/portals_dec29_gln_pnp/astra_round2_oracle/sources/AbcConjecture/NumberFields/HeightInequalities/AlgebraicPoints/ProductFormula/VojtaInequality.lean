import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.Descent
import AbcConjecture.NumberFields.HeightInequalities.Effective.VojtaInequality.ArbitraryBasis

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
open AbcVojtaHyperbolicity MvPolynomial AbcNumberFields.V

theorem vojtaWithOf : VojtaWithOf := by
  intro hD hE G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hbt, hb⟩ := AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities.VojtaWith.exists_dualBasis hD hE
    (AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities.VojtaWith.isTranscendenceBasis P T hP)
  have hδ := AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities.VojtaWith.det_ne_zero P.der b hbt
  set δ := (Matrix.of fun l j => P.der j ((P.x ∘ T) l)).det
  let P' : Pair := { P with der := b }
  have hjac : ∀ u, P.logJacobian u = P'.logJacobian u * δ := fun u =>
    AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities.VojtaWith.det_logDeriv P.der b hb u
  let 𝒞' : Charts.Cover P' m k fun i => f i / δ ^ m :=
    { pieces := 𝒞.pieces, terms := 𝒞.terms, chart := 𝒞.chart, s := 𝒞.s, r := 𝒞.r, den := 𝒞.den,
      den_pos := 𝒞.den_pos, partition := 𝒞.partition, c := 𝒞.c, u := 𝒞.u, unit := 𝒞.unit,
      expand := fun t i => by
        have h := 𝒞.expand t i
        simp only [hjac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        change Charts.onChart P (𝒞.chart t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.chart t) ^ k) = _
        rw [show Charts.onChart P (𝒞.chart t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.chart t) ^ k) =
          Charts.onChart P (𝒞.chart t) (𝒞.s t) * (f i / P.x (𝒞.chart t) ^ k) / δ ^ m by ring, h, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero _ hδ), mul_one]
        rfl }
  refine hV g P' T m k N _ 𝒞' p (q * δ ^ m) (fun i j => ?_) hP h𝒞 hp (fun i => ?_) F y hy
  · change b j (P.x (T i)) = _
    rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
    exact if_congr eq_comm rfl rfl
  · change q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i)
    rw [← hq i]
    field_simp

end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
