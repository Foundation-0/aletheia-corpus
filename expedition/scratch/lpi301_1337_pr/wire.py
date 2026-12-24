from pathlib import Path
p=Path('lean/Conjectures/Erdos361OddTarget.lean')
s=p.read_text()
f=Path('../../lpi297_1337_solved_conjectures/lean_freiman/Conjectures/FreimanSparse.lean').read_text()
d=s[s.index('/-- **Freiman'):s.index('lemma card_le_of_bound')]
s=s.replace(d,'')
d=d[:d.index(' This published')]+' -/\n'+d[d.index('def FreimanSparseLemma'):]
f=f[:f.index('/-- **Conjecture 9.4')].replace('import Conjectures.Erdos361OddTarget\n','')
f=f[:f.index('Discharges')] + """We prove `FreimanSparseLemma` from `PlagneExactOrder.kneserHypothesis_holds`.
This supplies the sparse sumset bound used in the odd-target theorem.

""" + f[f.index('Reduce'):]
f=f.replace('section\nvariable',d+'section\nvariable').replace('have h10 := (hne b₁ hb₁).card_pos','have h10 := (hne b₁ hb₁).card_pos')
p.with_name('FreimanSparse.lean').write_text(f+'end Erdos361OddTarget\n')
s='import Conjectures.FreimanSparse\n'+s[:s.index('**Conditional')]+'For fixed '+s[s.index('fixed `0 < c < 1` and all sufficiently'):].split('fixed ',1)[1]
s=s[:s.index("  Freiman's lemma")] + """  `freimanSparseLemma_holds` from `Conjectures.FreimanSparse` for the sparse case
  and `card_add_dense` for the dense case;
""" + s[s.index('* complementary'):]
s=s[:s.index('/-- **The size formula for')] + """/-- **The size formula for `0 < c ≤ 1`.** At `c = 1`, `F_self_of_odd` applies to every odd target. -/
""" + s[s.index('theorem size_formula_of_'):]
s=s.replace(" (conditional on Freiman's lemma)",'').replace(' (hF : FreimanSparseLemma)','').replace('core hF B','core B').replace('hFr := hF B','hFr := freimanSparseLemma_holds B').replace('_of_freimanSparse hF','').replace('_of_freimanSparse','')
p.write_text(s.rstrip()+'\n')
for file,orig,rep in [('lean/ProofAudit.lean','    `Erdos361OddTarget.F_self_of_odd,','    `Erdos361OddTarget.freimanSparseLemma_holds,\n'),('lean/Conjectures.lean','import Conjectures.Erdos361OddTarget','import Conjectures.FreimanSparse\n'),('scripts/verify_lean.sh','  Conjectures.Erdos361OddTarget','  Conjectures.FreimanSparse\n')]:
 p=Path(file)
 s=p.read_text()
 if s.count(orig)!=1: raise ValueError(orig)
 p.write_text(s.replace(orig,rep+orig).replace('_of_freimanSparse',''))
