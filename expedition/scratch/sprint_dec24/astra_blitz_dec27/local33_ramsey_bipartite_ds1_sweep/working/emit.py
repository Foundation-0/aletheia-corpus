from pathlib import Path
import sys
def emit(name):
 n={'j58':66,'j67':66,'k8':70,'k9':75}[name]
 m=name.capitalize()
 with open(m+'.lean','w') as file:
  def w(*a):print(*a,file=file)
  w('import Search\nopen Check\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192\nnamespace',m)
  w(Path('../../'+name+'.inc').read_text())
  w(f'def red := adj {n} {name}\ndef blue := nonedge {n} {name}')
  w(f'theorem valid : reflected {n} {name} = true := by decide +kernel')
  def calc(title,g,b,d,k,l):
   tp=f'{g} {b} {k} {d-1} {l}'
   for i in range(l):
    w(f'private theorem {title}{i} : row {tp} {i} = true := by decide +kernel')
   w(f'theorem {title} : Free {g} {b} {d} {l} :=')
   w('  assemble '+('(makeCut base)' if k else '(noCut _)')+' (')
   for i in reversed(range(l)):w('    addRow '+title+str(i)+' (')
   w('    rfl'+')'*(l+1))
   w('#print axioms',title)
  calc('left','red','true',4 if name=='j67' else 3,0,n)
  if name.startswith('k'):
   calc('base','blue','false',7,0,64)
   calc('right','blue','false',int(name[1]),64,n)
  else:calc('right','blue','true',int(name[-1])-2,0,n)
  w('end',m)
for name in sys.argv[1:]:emit(name)
