module
public import AbcConjecture.NumberFields.IntegralCoordinates.Statements
public import AbcConjecture.NumberFields.IntegralCoordinates.ChangeOfTowers
public import AbcConjecture.NumberFields.IntegralCoordinates.PrimitiveElement

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField

theorem calcOOf_of_parts (h1 : ExistsThetaData) (h2 : ExistsNormForm) (h3 : ExistsBasisRelations) (h4 : ExistsConjugateEmbeddings) (h5 : CalcAppliesInBasis) (h6 : TransportToConjugates) :
    CalcOOf integralCoordDegreeBound := by
  classical
  refine ⟨sq_le_integralCoordDegreeBound, ?_⟩
  intro d ι κ _ _ n s k J₀ Q hι hκ hd hn0 hn hs hC
  intro F _ _ hF J z ρ u g τ γ M hJ₀ hJQ hz hρ hu hM hlpM
  obtain ⟨θ, f, Δ, co, hT⟩ := h1 F d hF
  obtain ⟨Nf, hNd, hNc, hNe⟩ := h2 F d θ f Δ co hT
  have hQPositive : (0 : ℝ) < (((Q + 1) * integralCoordDegreeBound k : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos Q) (integralCoordDegreeBound_pos k))
  obtain ⟨ρ', hρd, hρc, hρe⟩ := h3 F d k θ f Δ co hT ι κ ρ (J / (((Q + 1) * integralCoordDegreeBound k : ℕ) : ℝ))
    (fun i => (hρ i).1) (fun i a => (le_div_iff₀' hQPositive).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, hpΔ, hpk, hvan⟩ := h5 F d ι κ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M hT hι hκ hd hn0 hn hs
    hNd hNc hNe hρd hρc hρe hC hJ₀ hJQ hz hρ hu hM hlpM
  have hΔ : ¬ (p : ℤ) ∣ Δ := fun h => hpΔ (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := h4 F d θ f Δ co hT p hΔ
  refine ⟨p, hp, σ, fun h => hpΔ (dvd_mul_of_dvd_left h Δ),
    lt_of_le_of_lt (le_trans (Nat.le_self_pow two_ne_zero k) (sq_le_integralCoordDegreeBound k)) hpk, hσ, ?_⟩
  exact h6 F d ι κ n s k θ f Δ co Nf ρ' z ρ u g τ γ p σ hT hd hn0 hNe (fun i => (hρ i).1) hρe hΔ hσ hvan

theorem calcOOf_of_leaves (t0 : ThetaDataOfParts) (t1 : ExistsSmallPrimitive) (t2 : MinpolyData) (t3 : ExistsDenominator) (t4 : CoordBound)
    (n1 : ExistsNormForm) (r1 : ExistsBasisRelations) (e0 : EmbeddingsOfHensel) (e1 : HenselWitt) (a1 : CalcAppliesInBasis)
    (x0 : TransportOfParts) (x1 : ChangeTowersIsobaric) (x2 : ChangeTowersEval) (x3 : ChangeTowersBar) (x4 : NullMapOfAlgHom) (x5 : DLeWeightShift) (x6 : NullZeroOfWittLinear)
    (x7 : ConjugateRelationsWittLinear) (x8 : NormFormSplits) : CalcOOf integralCoordDegreeBound :=
  calcOOf_of_parts (t0 t1 t2 t3 t4) n1 r1 (e0 e1) a1 (x0 x1 x2 x3 x4 x5 x6 x7 x8)

end AbcNumberFields
