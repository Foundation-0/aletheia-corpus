import sys,time; sys.path.insert(0,'../deliverable'); import run_all as r
g=sys.argv[1]; T=[]
def go(f,*a):
    w,c=time.time(),time.process_time(); f(*a); T.append((time.process_time()-c,time.time()-w,f.__name__,a[:6]))
if g=='cell':
    for n in r.KINDS: go(r.task_cell,n,.1)
if g=='dmg':
    for n in r.KINDS: go(r.task_damage,n,.1,.02,.05)
if g=='K':
    for n,R in (('triangular',32.),('kagome',64.),('hexagonal',32.),('braced 0.1',32.),('braced 0.1',12.),('every third 0.1',12.)): go(r.task_K,n,.1,R,0,0.,0.,0)
if g=='spec':
    for n in ('triangular','kagome','braced 0.1','braced 0.2'):
        for m in (('tension',1,16,3),('compression',0,8,5),('compression',0,8,3)): go(r.task_specimen,n,.1,*m,'./solver_new')
for t in sorted(T,key=lambda x:-x[1])[:12]: print('cpu %5.2f wall %5.2f %s %s'%t)
