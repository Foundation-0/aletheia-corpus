import sys,os,tempfile,time,pathlib,subprocess;sys.path.insert(0,'.')
from torture import *
with tempfile.TemporaryDirectory() as tmp:
 sim=compile_sim(tmp)
 s=pathlib.Path('sim.cpp').read_text()
 s=s[:s.index('// Heap of time buckets')]+'priority_queue<Ev> q; '+s[s.index('ll now_,'):]
 s=s.replace('q.clear();','q = {};')
 subprocess.run(['g++','-std=c++17','-O3','-x','c++','-','-o',tmp+'/heap'],input=s,text=True,check=True)
 nl,tile,_=setup(sim)
 p=Pool()
 tr=[[batch(i,2,1),d,f'R 71 {i} 0','N'] for i in range(12) for d in ('U',f'J {i} 1000 100',f'L {i} 7',f'H {i} 10000 7',f'G {i}')]
 def check(t):
  a=tile.run(t)
  bt=Bench(tmp+'/heap',nl)
  return a==bt.run(t)
 print('same counters and timing',sum(p.pool.map(check,tr)),len(tr),flush=True)
 split=Bench(sim,nl,split=True)
 local=[i for i,(_,_,sc,pins) in enumerate(split.arcs) if sc==V and nl["cells"][pins[0][0]][1].startswith(S7)]
 for mode in ["split","all","alllog"]:
  data=[["Q 500000","S 1 1 4 0 0 0 1 2 3", "Y 128", "U",f"A {a} 100000" if mode=="split" else f"G {i}" if mode=="all" else f"L {i} 6", "R 98 0 0"] for i,a in enumerate(local)]
  rows=p.rows(split,data)
  print(mode, Counter((judge(r),r['broken'],r['verdict']) for r in rows),flush=True)
  print([i for i,r in enumerate(rows) if r['verdict']==1][:8])
