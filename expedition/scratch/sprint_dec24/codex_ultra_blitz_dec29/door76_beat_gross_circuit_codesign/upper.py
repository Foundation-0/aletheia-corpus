"""Find one-hook distance witnesses by translating a minimum data logical."""
from distance import shifts
from lift import *
def single(c,t,p,side):
 static,_,_=sector(c,t,p,side,True)
 F,stat=run(static,c['d'],0)
 cols,pair,T=sector(c,t,p,side)
 opts,zero=options(c,t,side,cols,pair,T)
 lookup={f[3]:j for j,f in enumerate(cols)}
 for a in F:
    arr=[static[j][3].bit_length()-1 for j in a]
    for i in range(p):
      support={shifts(c['n'],p,q,i) for q in arr}
      for j,(_,_,_,mask) in enumerate(cols):
        if mask.bit_count()!=2:continue
        two=set(bits(mask))
        if not two<=support:continue
        path=[j]+[lookup[1<<q] for q in sorted(support-two)]
        w=lift(path,opts,zero,0)
        if w:return sorted(arr),sorted(w)
 return None
if __name__=='__main__':
 from gross_orders import *
 c,t,p=read('144-12-12')
 for x,z in json.loads(Path('.work/ranked').read_bytes())[:15]:
    t=expand(x,z)
    print(x,z,flush=True)
    pair=[single(c,t,p,side) for side in 'XZ']
    print(pair,flush=True)
    if all(pair):break
