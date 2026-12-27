import sys,time;sys.path.insert(0,'.')
from torture import *
exe=compile_sim('../work/r2/debug2')
nl,b,a=setup(exe)
print(len(b.arcs),len(a({V,ENV})))
print(b.rows(['S 1 1 4 0 0 0 1 2 3','Y 2147483647','U','R 34 0 0','R 98 0 0','S 2 1 4 1 10 10 0 1 2 3 0 1 2 3','Y 11 9','R 34 0 0','R 98 0 0']))
p=Pool()
for l in ('U','L {} 7','G {}','J {} 1000 100'):
 t=time.time()
 r=p.rows(b,[[batch(i),l.format(i),f'R 7 {i} 0'] for i in range(20)])
 print(l, time.time()-t, Counter(map(judge,r)),sum(x['violations'] for x in r),max(x['events'] for x in r))
 print(r[0],flush=True)
for n,k,cmd in [('reference_nrz',1,'R 1 1 0'),('sync_tile_clockgated',2,'C 80000'),('di_mac8',3,'D')]:
 b=Bench(exe,load(n),k)
 print(n,b.rows([batch(5),'U',cmd,'G 1',cmd]))
