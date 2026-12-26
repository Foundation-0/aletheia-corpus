from pathlib import Path
import os,re
W=Path(os.environ['W'])
R=Path(os.environ['R'])
# Mirror the repository's check-endpoint.sh logic. These are explicit inputs to the check.
s=(R/'OAI/NumberTheory/BSD/WeakBSD.lean').read_text()
s=s.replace('import OAI.NumberTheory.BSD.RADCOM.Join.Part24\n','').replace('import OAI.NumberTheory.RankCircuits.LT.Coda','import OAI.NumberTheory.RankCircuits.XL.Modularity')
s=s.replace('theorem weakBSD :', '''theorem weakBSD_of_inputs (modularity : RankCircuits.XL.Modularity)
    (arithmetic : RankCircuits.Arithmetic) (lower : BSD.RADCOM.LowerShort) :''')
s=s.replace('RankCircuits.LT.modularity E','modularity E').replace('BSD.RADCOM.Join.arithmetic E','arithmetic E').replace('BSD.RADCOM.Join.LowerShort E','lower E')
s=s.replace('import OAI.NumberTheory.RankCircuits.XL.Modularity','public import OAI.NumberTheory.RankCircuits.XL.Modularity').replace('import OAI.NumberTheory.BSD.RADCOM.HasOrder','public import OAI.NumberTheory.BSD.RADCOM.HasOrder')
Path('CheckBSDEndpoint.lean').write_text(s)
f=(W/'GlobalParityConjectureDraft.lean').read_text()
f=f.replace('import OAI.NumberTheory.BSD.WeakBSD','import CheckBSDEndpoint\nimport OAI.NumberTheory.BSD.RADCOM.HasOrder\nimport OAI.NumberTheory.RankCircuits.XL.Modularity')
f=f.replace('import OAI.NumberTheory.BSD.RADCOM.Join.Part24\n','').replace('import OAI.NumberTheory.RankCircuits.LT.Coda\n','')
f=f.replace('import HasseWeil','import CheckHW').replace('Draft\n','\n')
f=f.replace('variable (E :', '''variable [hm : Fact RankCircuits.XL.Modularity] [har : Fact RankCircuits.Arithmetic]
  [hlo : Fact BSD.RADCOM.LowerShort]
variable (E :''')
f=f.replace('Affine.Rat.weakBSD E.toAffine','Affine.Rat.weakBSD_of_inputs E.toAffine hm.out har.out hlo.out')
f=f.replace('RankCircuits.LT.modularity E','hm.out E').replace('BSD.RADCOM.Join.arithmetic E','har.out E')
f=f.replace('/-- Taking the natural', 'omit hlo in\n/-- Taking the natural').replace('/-- In the derivative','omit har hlo in\n/-- In the derivative')
Path('CheckGlobalParity.lean').write_text(f)
