import sys,re
sys.path.insert(0,'.'); import yosys_verify_asynccore as v
from concurrent.futures import ThreadPoolExecutor
def one(t):
    nl=v.synth(t,v.read_rtl()); c=v.core_of(nl); T,G,P=v.acknowledgement(c)
    r=v.sat_run('\n'.join(T),G); out=[t]
    M={x.split('(')[0].split()[1]:x for x in T}
    for k,m,_,_ in G:
        if not r[k]:
            out.append(k+'\n'+M[m][:1500])
            ids=set(map(int,re.findall(r'f\[(\d+)\]',M[m].split('hyp = ')[1].split('assign ok')[1]))) if 'code' in m else set()
            for n,b in c.nets.items():
                h=[i for i,x in enumerate(b) if c.src.get(x if not isinstance(x,str) else None) in {('s',i) for i in ids}]
                if h: out.append('   net %s bits %s of %s'%(n,h,b if len(b)<20 else ''))
    return '\n'.join(out)
with ThreadPoolExecutor(2) as p:
    for o in p.map(one,['di_cca8','di_mac8']): print(o[:5000]); print('=====')
