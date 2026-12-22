import sys,time,random; sys.path.insert(0,'.'); sys.dont_write_bytecode=True
from bridge5_fibre_pricing import *
P=lambda *a,**k: print(*a,flush=True,**k)
# brute force n=3,4: all fibres vs oracle with random orbit weights
random.seed(1)
def brute(L,n):
    N=1<<n; out=[]
    def rec(m,G,mm):
        if m<0:
            if G: out.append(G)
            return
        rec(m-1,G,mm)
        if all(G>>(m|g)&1 for g in mm) and all((m|l)==m or G>>(m|l)&1 for l in L): rec(m-1,G|1<<m,mm+[m])
    rec(N-1,0,[]); return out
for L in (parse('123'),parse('123,124'),parse('123,124,134'),parse('12,34'),parse('123,4')):
    n=max(L).bit_length(); fs=brute(L,n); O=Oracle(L,n); C=O.C; bad=0
    for _ in range(300):
        w=[0]*n
        for o in O.orbits:
            x=random.choice([0,1,2,3,5,8,13])
            for i in o: w[i]=x
        if not sum(w): continue
        v=Fr(sum(w)*random.randint(20,70),100)
        tr=min(sum(a*b for a,b in zip(w,C.freqs(G)))-v*G.bit_count() for G in fs)
        mn,G=O.solve(w,v); bad+= Fr(mn,O.D)!=min(tr,0)
    P(show(L),len(fs),'mismatch',bad)
for k in (1,2,3):
    for L in all_systems(k):
        n=max(L).bit_length(); 
        t=time.time(); r=solve_lp(L,n); dt=time.time()-t
        P(show(L),'n',n,'aut',len(r['oracle'].auts),'v',r['v'],'w',[str(x) for x in r['w']],'gen',r['generated'],'nodes',r['nodes'],'final',r['final_nodes'],'t %.2f'%dt)
        if n<=7:
            p,tot=period(r); P('    period',len(p),sum(c for _,c in p),tot, end=' ')
            if r['v']<Fr(1,2):
                t=time.time(); s=strictness(r); P('strict',s[0],s[2],'tight',len(s[1]),'empty in all',all(G&1 for G in s[1]),'t %.2f'%(time.time()-t))
            else: P()
