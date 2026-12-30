from itertools import combinations, permutations, product
from pathlib import Path
import json
import sys
from pysat.solvers import Solver



def encode(code, witnesses,p):
    rows = code['hx']+code['hz']
    logicals = [list(map(set,family)) for family in witnesses]
    m, d = len(code['hx']), len(rows[0])+1
    names = {}
    def opposite(i):
        return range(m,2*m) if i<m else range(m)
    def time(i,q,t):
        return names.setdefault((i//p,q//p,(q-i)%p,t),len(names)+1)
    def lt(i,j,q):
        if j<i:
            return -lt(j,i,q)
        return names.setdefault(('order',i//p,j//p,q//p,(i-q)%p,(j-q)%p),len(names)+1)
    clauses = set()
    def add(*values):
        clauses.add(tuple(sorted(values)))
    for i,row in enumerate(rows):
        for q in row:
            add(*(time(i,q,t) for t in range(d)))
            for u,v in combinations(range(d),2):
                add(-time(i,q,u),-time(i,q,v))
        for t in range(d):
            for u in range(t):add(*(time(i,q,v) for q in row for v in (t,u)))
            for a,b in combinations(row,2):
                add(-time(i,a,t),-time(i,b,t))
    for q in range(code['n']):
        incident = [i for i,row in enumerate(rows) if q in row]
        for j,k in combinations(incident,2):
            for t in range(d):
                add(-time(j,q,t),-time(k,q,t))
                for r,s in ((j,k),(k,j)):
                    add(-time(r,q,t),-lt(r,s,q),*(time(s,q,u) for u in range(t+1,d)))
                    add(-time(r,q,t),lt(r,s,q),*(time(s,q,u) for u in range(t)))
    for i in range(m):
        for j in opposite(i):
            shared = sorted(set(rows[i])&set(rows[j]))
            if shared:
                a,b = shared
                add(lt(i,j,a),-lt(i,j,b))
                add(-lt(i,j,a),lt(i,j,b))
    def var(*key):return names.setdefault(key,len(names)+1)
    for i in range(0,len(rows),p):
        h=rows[i]
        adj=lambda q:[j for j in opposite(i) if q in rows[j]]
        for size in range(2,3+(d==7)):
          for P in combinations(h,size):
            fam=[f-set(P) for f in logicals[i//m] if set(P)<=f]
            if not fam:continue
            sel=var('prefix',i,P)
            for sign in [1,-1]:
                timeat=lambda q,u:time(i,q,u if sign==1 else d-1-u)
                add(sel,*(-var('in',i,q,sign,size) for q in P))
                for q in P:
                    for t in range(size):add(-timeat(q,t),var('in',i,q,sign,size))
                for vacancy in range(size):
                    for q in P:
                        add(sel,-timeat(q,size),*(timeat(b,vacancy) for b in h),
                            *(-var('in',i,a,sign,size) for a in P if a!=q))
            cut={j:lt(j,i,q) for q in P for j in adj(q) if len(set(P)&set(rows[j]))==1}
            for sign in [1,-1]:
                add(-sel,*(sign*b for b in cut.values()))
                for j in cut:
                    block=[-sel]+[sign*b for k,b in cut.items() if k!=j]
                    if size>2:
                        add(*block);continue
                    for q in rows[j]:
                        support=[f for f in fam if q in f]
                        if not support:continue
                        other=set(adj(q))-{j}
                        add(*block,*(sign*lt(k,j,q) for k in other))
                        for sz in range(1,len(other)+1):
                          for more in combinations(sorted(other),sz):
                            extra=[*block,*(sign*lt(k,r,q) for r in (j,*more) for k in other-set(more))]
                            for f in support:
                              for partners in product(*[sorted((set(rows[r])&f)-{q}) for r in more]):
                                if len(set(partners))==sz:
                                  add(*extra,*(sign*lt(k,r,u) for r,u in zip(more,partners) for k in adj(u) if k!=r))
    if strong:
        for i in range(0,len(rows),p):
            own=i//m
            h=rows[i]
            near=lambda q:[k for k in opposite(i) if q in rows[k]]
            for a,b in permutations(h,2):
                fam=[f-{a,b} for f in logicals[own] if {a,b}<=f]
                if not fam:continue
                for t,u,sign in [(0,1,1),(d-1,d-2,-1)]:
                    gate=[-time(i,a,t),-time(i,b,u)]
                    add(*gate,*(time(j,b,t) for j in near(b)))
                    for j in near(b):
                        ban=gate+[-time(j,b,t)]
                        for q in rows[j]:
                            if not any(q in f for f in fam):continue
                            add(*ban,*(sign*lt(k,j,q) for k in near(q) if k!=j))
                            add(*ban,-time(j,q,u),*(time(k,q,t) for k in near(q) if k!=j))
                            if any({b,q}<=g for g in logicals[1-own]):add(*ban,-time(j,q,u))
        # Every ejection of two or three discrepancies has to fail.
        for i in range(0,len(rows),p):
            own=i//m
            near=lambda q:[k for k in opposite(i) if q in rows[k]]
            for size in range(2,3+(d==7)):
              for P in combinations(rows[i],size):
                fam=[f-set(P) for f in logicals[own] if set(P)<=f]
                if not fam:continue
                sel=var('prefix',i,P)
                cut={j:lt(j,i,q) for q in P for j in near(q) if len(set(P)&set(rows[j]))==1}
                for S in (z for k in [2,3] for z in combinations(cut,k)):
                  for C in combinations(S,len(S)-(size-2)):
                   for f in fam:
                    for Q in product(*(sorted(f&set(rows[j])) for j in C)):
                        if len(set(Q))!=len(C):continue
                        for z in [-1,1]:
                            add(-sel,*(z*b for j,b in cut.items() if j not in S),
                                *(-z*cut[j] for j in S),
                                *(z*lt(k,j,q) for j,q in zip(C,Q) for k in near(q) if k!=j))
    return len(names),sorted(clauses)
if __name__=='__main__':
 s,p=sys.argv[1:3]
 strong=len(sys.argv)>3
 tag='.work/h'+s+'_'+p+('_S' if strong else '')
 c=json.loads(Path('results/codes',s+'.json').read_bytes())
 l=json.loads(Path('inputs','logicals'+('132' if s.startswith('132') else '')+'.json').read_bytes())
 n,f=encode(c,l,int(p))
 print(tag,n,len(f),flush=True)
 with Solver("cadical195" if strong else "g4",bootstrap_with=f,with_proof=True) as sol:
    sol.conf_budget(400000)
    ok=sol.solve_limited()
    print(ok,sol.accum_stats(),flush=True)
    if ok is False:
      Path(tag+'.drup').write_text('\n'.join(sol.get_proof())+'\n')
      with open(tag+'.cnf','w') as out:
        print('p cnf',n,len(f),file=out)
        for cl in f:print(*cl,0,file=out)
