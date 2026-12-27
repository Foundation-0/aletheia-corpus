import sys,time,tempfile; sys.dont_write_bytecode=True; sys.path.insert(0,'../deliverable')
from torture import *
from collections import Counter
what=sys.argv[1]
nl,tile,scope=setup(sys.argv[2])
def go(b,name,trials):
    ev=[];t0=time.time();o=[]
    for t in trials:
        t1=time.time(); r=b.rows(t)[0]; ev.append((round(time.time()-t1,2),r['events'],judge(r),r['verdict'],r['wrong'])); 
        if time.time()-t0>9: break
    ev.sort(reverse=True); print(name,len(ev),'trials',round(time.time()-t0,1),'s; slowest',ev[:3],'median',ev[len(ev)//2],flush=True)
if what=='claims':
    rows=Pool().rows(tile,[[batch(i),f"L {i} 6",f"R {CLAIMS} {i} 0"] for i in range(400)]); print('claims (verdict, wrong>0):',Counter((r['verdict'],r['wrong']>0) for r in rows))
if what=='skew':
    for k,cmds in list(skews(1,100,5000).items())[int(sys.argv[3])::5]: go(tile,'datapath '+k,[[batch(i),c,f"R {FULL} {i} 0"] for i,c in enumerate(cmds)])
    for k,cmds in list(skews(6,60,30000).items())[int(sys.argv[3])::5]: go(tile,'trusted '+k,[[batch(i),c,f"R {FULL} {i} 0"] for i,c in enumerate(cmds)])
if what=='sab':
    for k in list(SABOTAGE)[int(sys.argv[3])::4]:
        b=Bench(sys.argv[2],edit(nl,SABOTAGE[k])); go(b,'sab '+k,[[batch(i),f"L {i} 6",f"R {CHECK} {i} 0"] for i in range(16)])
