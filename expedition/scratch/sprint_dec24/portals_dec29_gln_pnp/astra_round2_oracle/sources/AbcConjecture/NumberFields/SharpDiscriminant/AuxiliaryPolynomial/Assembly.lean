module
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.Statements

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Aux

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

theorem massTails_of (hN : MassNormalized p) (hU : MassTailUpper p) (hL : MassTailLower p) : MassTails p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hxp, hne, htop⟩ := hN s l hl
  exact ⟨x, hx0, hx1, hxp, hne, htop, fun i y => ⟨hU s l x hl hx0 hx1 hxp i y, hL s l x hl hx0 hx1 hxp i y⟩⟩

theorem auxiliary_of_leaves (hB : WittBall p) (hT : TaylorBound) (hTop : TopCoeffLinearOf p)
    (hC : SlopeDegreeCostFiltrationLaws p K) (hH : HenselBallOf p K) (hE : ExchangeBoundOf p K) (hLog : LogTwistBound p K)
    (hZ : ChartSubst p K) (hN : MassNormalized p) (hU : MassTailUpper p) (hL : MassTailLower p)
    (hCt : CountTypicalOf p) (hK : SequentialKernel K) (hX : ExpansionIdentity p K) (hA : AuxiliaryOf p K) :
    Auxiliary p K :=
  hA (hH hB hT (hTop hT) hC) (hE hC) hLog hZ (hCt (massTails_of p hN hU hL)) hK hX

end AbcNumberFields.SharpDiscriminant.Aux
