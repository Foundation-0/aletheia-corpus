import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

theorem curveJet : CurveJet := by
  intro p _ _ W _ n j k l η Δ D L c E Z y h hj hc hE hi hy α s
  have hc' : Function.Injective fun i => ((c i : ℤ) : AlgebraicClosure (ZMod p)) := fun i i' e =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e))
  have hE' : Unif (red p j ∘ E) := hE.comp (balanced_red hj)
  have hi' : Indep (red p j ∘ E) Z := hi.mono (fun _ _ e => congrArg (red p j) e) fun _ _ e => e
  obtain ⟨B, hB, hZ'⟩ := hE'.exists_blk hi'
  have hG := L.good j
  have isNormalPoint₂ : IsNormalPoint (LevelPoint₆ D η l j) := isNormalPoint_digitSum fun _ => (IsBoundedBorelProfile.const 1).sub (isBoundedBorelProfile_windowIndicator (p := p) η l).1
  obtain ⟨opp, inN, on, -⟩ := cmp ⟨hG.isNormalPoint₂.inN _ hE', (hG.isNormalPoint₂.eqv.fix hE').on hB.ge⟩
    ⟨isNormalPoint₂.inN _ hE', (isNormalPoint₂.eqv.fix hE').on hB.ge⟩ ((hG.compl h hE').1.trans hB.top.symm)
  have keep := integerNodeFiber_box_smul_level p hc' opp (fun v => (N'_keeps opp ⟨hG.isNormalPoint₂.inN _ hE', (hG.isNormalPoint₂.eqv.fix hE').on hB.ge⟩
    ⟨inN, on⟩ ((hy v).off hZ')).1) α s
  simp only [UniformVariablePoint.up, box_comm (α • _), box_comm (((k : ℝ≥0) * α) • _)]
  exact keep

end AbcNumberFields.E.LiftsP
