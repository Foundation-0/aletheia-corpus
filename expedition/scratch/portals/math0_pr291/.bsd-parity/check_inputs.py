from pathlib import Path
import os,re
W=Path(os.environ['W'])
for mod in ('FE','Parity','Zeros','RealAxis'):
 f=(W/f'HasseWeil{mod}Draft.lean').read_text()
 f=f.replace('import OAI.NumberTheory.RankCircuits.LT.Coda\n','')
 f=re.sub(r'^#print axioms.*\n','',f,flags=re.M)
 f=f.replace('import HasseWeil','import CheckHW').replace('Draft\n','\n')

 arg='[modularityInput : Fact OAI.NumberTheory.RankCircuits.XL.Modularity]'
 f=f.replace('RankCircuits.LT.modularity E','modularityInput.out E')
 for th in ('certified','functionalEquation','raw_impossible','analyticParity'):
  f=f.replace('theorem '+th+' ', 'theorem '+th+' '+arg+' ')
 if mod in ('Zeros','RealAxis'):
  f=f.replace('variable (E : WeierstrassCurve ℚ)', 'variable '+arg+' (E : WeierstrassCurve ℚ)')
 f=f.replace('private theorem reciprocal_gamma_deriv','omit modularityInput in\nprivate theorem reciprocal_gamma_deriv')
 f=f.replace('private theorem arch_two','omit modularityInput in\nprivate theorem arch_two')
 f=f.replace('/-- The archimedean factor at 2 is exactly N/(4π²). -/\n','')
 f=f.replace('/-- The conjugation identity is preserved by every complex derivative. -/\nprivate theorem iteratedDeriv_conj','omit modularityInput in\nprivate theorem iteratedDeriv_conj')
 Path('CheckHW'+mod+'.lean').write_text(f)
