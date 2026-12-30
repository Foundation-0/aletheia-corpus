"""Compress first and last two slots into one virtual column each."""
import json, sys, os
from pathlib import Path
path=Path(__file__).resolve().parent
os.chdir(path.parent)
sys.path.insert(0,str(path.parent))
import hook
from itertools import combinations
from pysat.solvers import Solver

def run(slug,depth,seed,budget,name="cadical195"):
    doc=json.loads(Path('designs',slug+'.json').read_bytes())
    x,z=doc['X'],doc['Z']
    hook.flags=1
    hook.bad,hook.pairs=hook.constraints(x,z,6)
    source=Path('scheduling/slots.py').read_text().split('if __name__')[0]
    source=source.replace('        conflict([(i, q) for i in col])','''        for t in range(depth):
            active = [indices[i,q][t] for i in col]
            if t in (0,depth-1):
                for tri in combinations(active,3):cnf.append([-j for j in tri])
            else:amo(active)
    rel={}''')
    source=source.replace('        for t in range(depth):\n            cnf.append(([-when]', '        for t in range(1,depth-1):\n            cnf.append(([-when]')
    source=source.replace('                precedes((i, q), (j, q), cond)','''                rel[i,j,q]=cond
                precedes((i, q), (j, q), cond)''')
    source=source.replace('    with Solver','    more(x,z,depth,fresh,cnf,indices)\n    with Solver')
    source=source.replace('return [layer for layer in schedule if layer]','return schedule,model,rel')
    env={'more':hook.more}
    exec(source,env)
    result=env['attempt'](x,z,depth-2,seed,budget,name)
    if not result:return False
    slots,model,rel=result
    def split(layer):
        early=[];late=[]
        byq={}
        for i,q in layer:byq.setdefault(q,[]).append(i)
        for q,group in sorted(byq.items()):
            if len(group)>2:raise ValueError
            if len(group)==2:
                i,j=group
                if (i,j,q) in rel and rel[i,j,q] not in model:group.reverse()
                late.append([group[1],q])
            early.append([group[0],q])
        return early,late
    slots=[*split(slots[0]),*slots[1:-1],*split(slots[-1])]
    flags=[[]for _ in slots]
    for i,row in enumerate(x+z):
        tt=[t for t,slot in enumerate(slots) if any(r==i for r,q in slot)]
        for t in [min(set(range(depth))-set(tt)),max(set(range(depth))-set(tt))]:
            flags[t].append([i,0])
    times={(i,q):t for t,slot in enumerate(slots) for i,q in slot}
    if any(sum(times[i,q]<times[j,q] for q in set(a)&set(b))%2 for i,a in enumerate(x) for j,b in enumerate(z,len(x))):raise ValueError('transfer')
    doc['schedule']=slots
    doc['flag_schedule']=flags
    out=path/f'{slug}.{depth}slots.json'
    out.write_text(json.dumps(doc,indent=1)+'\n')
    print(slug,depth,list(map(len,slots)),list(map(len,flags)),seed,name,flush=True)
    return True

if __name__=='__main__':
    for slug in sys.argv[1:]:
        for t in range(8,10):
            if run(slug,t,0,15000):break
