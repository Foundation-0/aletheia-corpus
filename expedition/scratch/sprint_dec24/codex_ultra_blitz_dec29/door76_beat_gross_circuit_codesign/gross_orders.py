import itertools
def orders():
 for x in itertools.permutations(range(7),6):
  if not(x[0]<x[1]<x[2] and x[3]<x[4]<x[5]):continue
  for z in itertools.permutations(range(7),6):
   if not all(x[i]!=z[j] and x[j]!=z[i] and (x[i]<z[j])==(x[j]<z[i]) for i in range(3) for j in range(3,6)):continue
   if len(set(x+z))==7:yield x,z
if __name__=='__main__':
 import collections
 s=list(orders());print(len(s),len(s)*36,collections.Counter(''.join('A' if i in x[:3] else 'B' if i in x else '.' for i in range(7)) for x,z in s))

from distance import read,shifts,sector,run,bits
from lift import options
import collections,json,sys
from pathlib import Path

def testread(C,choices,r,slack=0):
    a={r};b={0}
    for j in C:
        if len(a)>len(b):a,b=b,a
        a={x^y for x in a for y in choices[j]}
    return not a.isdisjoint(b) or (slack>0 and any((x^y).bit_count()<=slack for x in a for y in b))

def move(q,g):return shifts(144,72,q,g)
def dual(q):return (1-q//72)*72+(-(q//6))%12*6+(-q)%6
def expand(x,z):
    T=[[] for _ in range(7)]
    for i,q in enumerate([1,2,18,75,78,84]):
        T[x[i]].extend([[144+j,move(q,j)] for j in range(72)])
        T[z[i]].extend([[move(dual(q),j),216+j] for j in range(72)])
    return list(map(sorted,T))

def all_orders():
    for x,z in orders():
        for a in itertools.permutations(range(3)):
            for b in itertools.permutations(range(3,6)):
                yield tuple(x[i] for i in a+b),tuple(z[i] for i in a+b)

def find():
    c,t,p=read('144-12-12')
    F=run(sector(c,t,p,'X',True)[0],12,0)[0]
    mins={frozenset(move(q,g) for q in f) for f in F for g in range(p)}
    row=c['hx'][0]
    groups={}
    for a in itertools.combinations(row,2):
        A=set(a);G=[]
        for f in sorted((f for f in mins if A<=f),key=sorted):
            for g in range(1,72):
                B={move(q,g) for q in A}
                if B<=f-A:G.append((g,sorted(f-A-B)))
        groups[a]=G
    cache={}
    def viable(x,z):
        o=sorted(range(6),key=x.__getitem__)
        zrank=tuple(sum(z[j]<t for j in range(i//3*3,i//3*3+3)) for i,t in enumerate(z))
        key=(tuple(o),zrank,tuple(x[i]<z[j] for i in range(3) for j in range(3,6)))
        if key in cache:return cache[key]
        U=[[] for _ in range(144)]
        for i,q in enumerate(row):
            for g in range(72):U[move(dual(q),g)].append((z[i],g))
        choices=[[0] for _ in U]
        for j,r in enumerate(U):
            for t,g in sorted(r,reverse=True):choices[j].append(choices[j][-1]^(1<<g))
        for pair in [o[:2],o[-2:]]:
            A=tuple(sorted(row[i] for i in pair))
            r=0
            for i in pair:
                for t,g in U[row[i]]:
                    if t>x[i]:r^=1<<g
            for g,f in groups[A]:
                if testread(f,choices,r^sum(1<<move(q,g) for q in bits(r))):
                    cache[key]=False
                    return False
        cache[key]=True
        return True
    possible=[(x,z) for x,z in all_orders() if viable(x,z) and viable(z,x)]
    print('surviving orders',len(possible),'cache',len(cache),flush=True)
    Path('.work/gross_pairs').write_text(json.dumps(possible))
if __name__=='__main__':find()

def key(x):
    o=sorted(range(6),key=x.__getitem__)
    return tuple(sorted([tuple(sorted(o[:2])),tuple(sorted(o[-2:]))])+[min(tuple(sorted(o[:3])),tuple(sorted(o[-3:])))])
def trial(group):
   g,v=group
   c,t,p=read('144-12-12')
   paths=None;passed=[]
   for x,z in v:
      T=expand(x,z);C,pair,times=sector(c,T,p,'X')
      if paths is None:
          F,stat=run(C,10,0)
          paths=[tuple(C[i][1] for i in f) for f in sorted(F,key=lambda f:sum(j<144 for j in f))]
      opts,zero=options(c,T,'X',C,pair,times)
      O={e[1]:tuple(o) for e,o in zip(C,opts)}
      if not any(testread(f,O,0,10-len(f)) for f in paths):
          passed.append((x,z))
   print(g,len(v),len(paths),len(passed),flush=True)
   return passed

def finalists():
 import multiprocessing
 possible=json.loads(Path('.work/gross_pairs').read_bytes())
 def canonical(x,z):
    return min((tuple(x),tuple(z)),(tuple(6-j for j in x),tuple(6-j for j in z)))
 orders=set(canonical(x,z) for x,z in possible)
 groups=collections.defaultdict(list)
 for x,z in sorted(orders): groups[key(x)].append((x,z))
 print('groups',len(groups),len(orders),flush=True)
 with multiprocessing.Pool(3) as pool:
    ok=set(sum(pool.map(trial,groups.items(),chunksize=1),[]))
 both=[(x,z) for x,z in sorted(ok) if canonical(z,x) in ok]
 print('both',len(both),both[:2],flush=True)
 Path('.work/gross_final').write_text(json.dumps(both))
