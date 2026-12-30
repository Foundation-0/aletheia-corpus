"""Search shared schedules with flags at the first and last free slots."""
import json, sys, os
from pathlib import Path
path = Path(__file__).resolve().parent
os.chdir(path.parent)
sys.path.insert(0,str(path.parent))
import hook


def constrain(x,z,T,fresh,cnf,variables):
    for i, row in enumerate(x+z):
        for t in (0,T-2):
            for a in row:
                for b in row:
                    if a!=b:
                        cnf.append([-variables[i,a][t],-variables[i,b][t+1]])
        if len(row)==T-2:
            for t in range(2,T-2):
                cnf.append([variables[i,q][t] for q in row])
            for t in (0,T-2):
                cnf.append([variables[i,q][t+k] for k in (0,1) for q in row])
    if T==8:
        positions = [[0,1],[2],[3],[4],[5],[6,7]]
        keys=hook.bad|{k for pair in hook.pairs for k in pair}
        names={k:fresh() for k in sorted(keys)}
        cnf.extend([-names[k]] for k in sorted(hook.bad))
        cnf.extend([-names[k],-names[j]] for k,j in sorted(hook.pairs))
        for key,lit in names.items():
            i,sub=key
            for start in range(6):
                window = {t for p in range(start,start+3) for t in positions[p%6]}
                cnf.append([lit]+[variables[i,q][t] for q in sub for t in range(T) if t not in window])
    else:
        hook.more(x,z,T,fresh,cnf,variables)

def run(slug,depth,seed,budget):
    doc = json.loads(Path('designs',slug+'.json').read_bytes())
    x,z=doc['X'],doc['Z']
    d=int(slug.split('-')[2])
    hook.flags=1
    hook.bad,hook.pairs=hook.constraints(x,z,d)
    hook.namespace['more']=constrain
    slots=hook.namespace['attempt'](x,z,depth,seed,budget)
    if not slots: return False
    if len(slots)!=depth: raise ValueError('Common flag window collapsed')
    flags=[[] for _ in slots]
    for i,row in enumerate(x+z):
        tt=[t for t,slot in enumerate(slots) if any(r==i for r,q in slot)]
        for t in [min(set(range(depth))-set(tt)),max(set(range(depth))-set(tt))]:
            flags[t].append([i,0])
        if len(tt)==6:
            order=[q for slot in slots for j,q in slot if j==i]*2
            for start in range(6):
                key=(i,tuple(sorted(order[start:start+3])))
                if key in hook.bad:raise ValueError('Window rejected')
    doc['schedule']=slots
    doc['flag_schedule']=flags
    out=path/f'{slug}.optimized.json'
    out.write_text(json.dumps(doc,indent=1)+'\n')
    print(slug,depth,list(map(len,slots)),list(map(len,flags)),seed,flush=True)
    return True

if __name__=='__main__':
    for slug in sys.argv[1:]:
        for t in range(8,10):
            if run(slug,t,0,18000):break
