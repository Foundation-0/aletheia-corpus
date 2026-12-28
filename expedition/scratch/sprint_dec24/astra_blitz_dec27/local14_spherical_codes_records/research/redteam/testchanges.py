from pathlib import Path
from subprocess import run
for filename,changes in [('points.txt',[(0,0,1),(16,1,1),(48,3,1)]),('factors.txt',[(5,8,1),(1,1,1)]),('duals.txt',[(0,5,1),(3,10,-1),(3,10,1)])]:
 path=Path(filename)
 blob=path.read_text()
 try:
  for row,col,delta in changes:
   vals=[l.split() for l in blob.splitlines()]
   vals[row][col]=str(int(vals[row][col])+delta)
   path.write_text(''.join(' '.join(r)+'\n' for r in vals))
   for name in ('oracle_a','oracle_b','audit'):
    p=run(['python3','-I','-O','-B',name+'.py'],text=True,capture_output=True)
    expect=(name!='audit' and filename=='duals.txt' and col==10 and delta==1)
    print(filename,row,col,delta,name,'feasible weaker bound' if p.returncode==0 else p.stderr.splitlines()[-1])
    if (p.returncode==0)!=expect:raise RuntimeError('unexpected')
 finally:path.write_text(blob)
