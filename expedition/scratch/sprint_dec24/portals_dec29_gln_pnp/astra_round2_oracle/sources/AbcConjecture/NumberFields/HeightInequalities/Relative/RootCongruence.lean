import AbcConjecture.NumberFields.RelativeDiscriminant.Symbols
import AbcConjecture.NumberFields.HeightInequalities.Relative.Roots.CoprimeNaturalsUnits
import AbcConjecture.NumberFields.HeightInequalities.Relative.Roots.TwoLargestTerms
import AbcConjecture.NumberFields.HeightInequalities.Relative.Roots.LogarithmicDerivativeCongruence
import AbcConjecture.NumberFields.HeightInequalities.Relative.Roots.CongruenceStep
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots.TaylorJet
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots.UnitRoot
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots.NearestCriticalPoint
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots.CriticalPoint

namespace AbcNumberFields.Relative
open Polynomial AbcNumberFields.TorusTowers AbcNumberFields.Extra.Towers.Symbols

private theorem rootCongruenceOf_of (hU : UnitRoot) (hT : TaylorJet) (hN : NearestCritical) (hP : CriticalPointOf)
    (hC : NatCastUnit) (h₂ : TwoTermsTo) (h₃ : CongJetTo) (hS : CongStepToOf) : RootCongruenceOf := by
  intro hCR hSp hB L _ _ _ w d n q N ρ g x hn hg hdeg hx hx0 hsym hq hdq hna hwq hN1 hρ hcong
  have step := hS hC hB hU hT hN (hP hSp hCR hU) h₂ h₃
  have base : RootCongruentTo w q N ρ 0 := by
    intro g hg hd _ _ x hx _
    rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
    exact absurd hx one_ne_zero
  have all : ∀ m ≤ d, RootCongruentTo w q N ρ m := by
    intro m
    induction m with
    | zero => intro _; exact base
    | succ m ih => intro hm; exact step L w q m N ρ hq (by omega) hna hwq hN1 hρ (ih (by omega))
  exact all n hn g hg hdeg (fun s hs => hsym s hs) (fun s hs h => hcong s hs h) x hx hx0

theorem rootCongruenceOf : RootCongruenceOf :=
  rootCongruenceOf_of unitRoot taylorJet nearestCritical criticalPointOf natCastUnit twoTermsTo congJetTo congStepToOf

end AbcNumberFields.Relative
