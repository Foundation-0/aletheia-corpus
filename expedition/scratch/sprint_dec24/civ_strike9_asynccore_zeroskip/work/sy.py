import sys,random; sys.path.insert(0,'.')
import yosys_verify_zeroskip as Y
from collections import Counter,deque
from heapq import heappush,heappop
src=Y.read_rtl()
FL={'base':None,
 'maccmap':"alumacc\nshare\nmaccmap -unmap\nopt\n",
 'booth':"booth\nopt\n",
 'boothlow':"booth -lowpower\nopt\n",
 'wmacc':"alumacc\nopt\n",
 'synth':"synth -flatten -run coarse:fine\nopt\n",
 'synthbooth':"synth -booth -flatten -run coarse:fine\nopt\n"}
def flow(name,extra,abc):
    orig=Y.yosys
    ys="read_verilog -sv -DSYNTHESIS %s\nhierarchy -top %s\nproc\nflatten -noscopeinfo\nopt\n%stechmap\nopt\n%s\nopt_clean\nwrite_json n.json\n"%(" ".join(Y.RTL),'sync_mac8_baseline',extra or '',abc)
    _,o=orig(ys,src); m=o['n.json']['modules']['sync_mac8_baseline']
    cells=[];
    for _,c in sorted(m['cells'].items()):
        k=c['connections']
        if 'DFF' in c['type']: cells.append(('DFF',[k['D'][0]],k['Q'][0]))
        else: cells.append((c['type'].strip('$_'),[k[p][0] for p in('A','B','S') if p in k],k['Y'][0]))
    return m,cells
def sim(m,cells,ops,dl):
    st={'0':0,'1':1}; comb={y:(t,i) for t,i,y in cells if t!='DFF'}; ff={y:i[0] for t,i,y in cells if t=='DFF'}
    for t,i,y in cells:
        for b in i+[y]: st.setdefault(b,0)
    A=m['ports']['a']['bits'];B=m['ports']['b']['bits']
    for b in A+B: st.setdefault(b,0)
    fan={}
    for y,(t,i) in comb.items():
        for b in set(i): fan.setdefault(b,[]).append(y)
    for _ in range(300):
        ch=False
        for y,(t,i) in comb.items():
            v=Y.GATE[t](*[st[b] for b in i])
            if v!=st[y]: st[y]=v; ch=True
        if not ch: break
    R=random.Random(1); d={y:R.randint(1,5) if dl=='r' else 1 for y in comb}
    cnt=0; func=0
    def settle(ch):
        nonlocal cnt,func
        before={y:st[y] for y in comb}
        h=[];n=0; pend={}
        for b,v in ch.items():
            if st[b]!=v: st[b]=v; [heappush(h,(0,0,y)) for y in ()]; 
        q=[]
        def ev(t,b):
            nonlocal n
            for y in fan.get(b,()):
                ty,i=comb[y]; v=Y.GATE[ty](*[st[x] for x in i])
                if pend.get(y,(None,st[y]))[1]!=v:
                    n+=1; 
                    if v==st[y]: pend.pop(y,None)
                    else: pend[y]=(n,v); heappush(q,(t+d[y],n,y))
        for b in ch: ev(0,b)
        while q:
            t,k,y=heappop(q)
            if pend.get(y,(None,))[0]!=k: continue
            st[y]=pend.pop(y)[1]; cnt+=1; ev(t,y)
        func+=sum(before[y]!=st[y] for y in comb)
    for a,b in ops:
        settle({**{x:a>>i&1 for i,x in enumerate(A)},**{x:b>>i&1 for i,x in enumerate(B)}})
        settle({q:st[dd] for q,dd in ff.items()})
    return cnt/len(ops),func/len(ops)
r=random.Random(3); ops=[(r.randint(1,255),r.randint(1,255)) for _ in range(300)]; sm=[(r.randint(1,15),r.randint(1,15)) for _ in range(300)]
def job(a):
    n,ab,abn=a
    try:
        m,c=flow(n,FL[n],ab); return n,abn,len(c),[tuple(round(x,1) for x in sim(m,c,o,'r')) for o in (ops,sm)]
    except Exception as e: return n,abn,str(e)[-200:]
if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    A=[('abc -g '+Y.LIB,'g'),('abc -fast -g '+Y.LIB,'fast'),('opt_expr','none')]
    with ProcessPoolExecutor(4) as P:
        for x in P.map(job,[(n,a,b) for n in FL for a,b in A]): print(x)
