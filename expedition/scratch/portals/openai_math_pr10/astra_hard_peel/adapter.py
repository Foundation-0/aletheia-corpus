"""Make explicit the two inputs to the terminal proof, leaving its conversion steps intact."""
from pathlib import Path
import sys
root=Path(sys.argv[1] if len(sys.argv)>1 else "../checkout")/"lean/OAI/NumberTheory"
w=(root/'BSD/WeakBSD.lean').read_text()
w=w[:w.index('module\n')]+'''module
public import Mathlib
public import OAI.NumberTheory.BSD.Assembly
import OAI.NumberTheory.EllipticRank.UpperOfArithmetic
import OAI.NumberTheory.RankCircuits.Analytic.HW.Radial
'''+w[w.index('@[expose] public section'):]
w=w.replace('theorem weakBSD :','''theorem weakBSD_of_inputs
    (rankInput : OAI.NumberTheory.BSD.MainStatement)
    (seriesInput : ∀ {L : ℂ → ℂ}, OAI.NumberTheory.EllipticRank.IsLFunction E L →
        ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) :''').replace('OAI.NumberTheory.BSD.RADCOM.main','rankInput').replace('OAI.NumberTheory.BSD.lSeries_eq E','seriesInput')
w+='''\n#print axioms WeierstrassCurve.Affine.Rat.weakBSD_of_inputs
#print axioms OAI.NumberTheory.EllipticRank.upper_of_arithmetic
#print axioms OAI.NumberTheory.RankCircuits.HW.Radial.rankBound
#print axioms OAI.NumberTheory.RankCircuits.HW.Radial.ellipticRH
#print axioms OAI.NumberTheory.RankCircuits.HW.IsCompletion.radial_iff
'''
Path('Adapter.lean').write_text(w)
