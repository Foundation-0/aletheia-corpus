import schedule,sys,json
from pathlib import Path
from lift import evaluate
from collections import Counter
from itertools import combinations
def hunt(slug,cap,total):
    n=int(slug.split('-')[0])
    c=json.loads(Path('results/codes',slug+'.json').read_bytes())
    m=len(c['hx'])
    L=json.loads(Path('inputs','logicals'+('132' if n==132 else '')+'.json').read_bytes()) if n in (132,144) else [[],[]]
    W=[Counter(pair for f in side for pair in combinations(f,2)) for side in L]
    unique={}
    for seed in range(total):
        t=next(schedule.search(slug,1,1,seed=seed),None)
        if not t:continue
        r=[[] for h in c['hx']+c['hz']]
        for l in t['ticks']:
            for a,b in l:r[max(a,b)-n].append(min(a,b))
        key=tuple(tuple(sorted([tuple(sorted(h[:2])),tuple(sorted(h[-2:]))])) for h in r[::t['lift']])
        score=sum(W[i*t['lift']//m][pair] for i,ends in enumerate(key) for pair in ends)
        if key not in unique:unique[key]=score,seed,t
    print('unique',len(unique),flush=True)
    for score,seed,t in sorted(unique.values()):
        f=Path('.work')/(slug+'.hunt'+str(seed))
        f.write_text(json.dumps(t,separators=(',',':'))+'\n')
        for side in 'XZ':
            h,b=evaluate(slug,str(f),side,cap-1,False)
            print(f,score,side,h,len(b) if b else 'pass',flush=True)
            if b or min(h,default=cap)<cap-2:break
        else:break
if __name__=='__main__':hunt(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
