import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.ActionStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

theorem planeAction_of (tori : PairToriOfLevels) (unipotent : PairUnipotentOfTori)
    (product : PairProductOfUnipotent) (levels : PlaneLevelsOfRule) (base : PlaneBase) :
    ForAllDense fun S U lam _ => PlaneAction S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.p7; omega
  obtain ⟨unif, lev⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := tori p W (o + 1) _ ξ _ (fm ι (eA 0 : AA p o)) (fm ι (eA 1 : AA p o)) (fun y => (X.plane y).map hφ)
    hξ.2 hξ.1.1 unif lev
  have Un := unipotent p W (o + 1) _ ξ _ _ odd hξ.1.1 unif T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 unif Un z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx

theorem wittActionOf_of (tori : PairToriOfLevels) (unipotent : PairUnipotentOfTori)
    (product : PairProductOfUnipotent) (levels : PlaneLevelsOfRule) (base : PlaneBase) (planes : ActionOfPlanes) :
    WittActionOf := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact planes p W Dg S U lam m hU hI ok full agree
    (planeAction_of tori unipotent product levels base p W Dg S U lam m hU hI ok) ξ hξ

end AbcNumberFields.DegreeFree.Continued
