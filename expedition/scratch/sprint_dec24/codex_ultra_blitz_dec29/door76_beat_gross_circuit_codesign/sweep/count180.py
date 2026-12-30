"""Independent static check for both 180-site metacyclic codes, counting distinct minimum supports."""
import csv
import json
from pathlib import Path
import sys

BASE=Path(__file__).resolve().parents[1]/'results'/'sweep'

def check(ok,message):
    if not ok:
        raise ValueError(message)

def matrix(value):
    return json.loads(value.read_bytes())

def count(stem,sector):
    code=matrix(BASE/(stem+'.code.json'))
    permutations=matrix(BASE/(stem+'.permutations.json'))
    generators=code['h'+sector]
    dual=code['hz' if sector=='x' else 'hx']
    group={tuple(p[:180]) for p in permutations}
    check(tuple(range(180)) in group and len(group)==45,'automorphism count')
    for p in permutations:
        check(sorted(p[:180])==list(range(180)),'data permutation')
        check(all(tuple(p[i] for i in q) in group for q in group),'closure')
        for h in ('hx','hz'):
            rows=code[h]
            check(sorted(sorted(p[i] for i in row) for row in rows)==sorted(rows),'stabilizer symmetry')
    def mask(row):
        return sum(1<<q for q in row)
    pivots={}
    for row in generators:
        v=mask(row)
        while v and v.bit_length() in pivots:
            v^=pivots[v.bit_length()]
        if v:pivots[v.bit_length()]=v
    check(len(pivots)==84,'rank')
    syndrome=[sum(1<<i for i,row in enumerate(dual) if q in row) for q in range(180)]
    check(all(v.bit_count()==3 for v in syndrome),'column degree')
    check(all(len(set(row)&set(other))%2==0 for row in generators for other in dual),'CSS')
    rows=[mask(row) for row in dual]
    tails={}
    for i,v in enumerate(syndrome):
        tails.setdefault(v,[]).append(1<<i)
        for j in range(i):
            tails.setdefault(v^syndrome[j],[]).append((1<<i)|(1<<j))
    found=set()
    def hit(e):
        v=e
        while v and v.bit_length() in pivots:
            v^=pivots[v.bit_length()]
        if not v:return
        check(e.bit_count()==12,'smaller static support')
        sites=[q for q in range(180) if e>>q&1]
        for p in permutations:
            found.add(mask(p[q] for q in sites))
    def walk(e,v,r,free):
        if not v:
            hit(e)
            return
        if v.bit_count()>3*r:return
        if r==2:
            for z in tails.get(v,()):
                if z&free==z:hit(e|z)
            return
        todo=rows[v.bit_length()-1]&free
        while todo:
            q=todo.bit_length()-1
            bit=1<<q
            todo^=bit;free^=bit
            walk(e|bit,v^syndrome[q],r-1,free)
    free=(1<<180)-1
    while free:
        q=free.bit_length()-1
        orb={p[q] for p in permutations}
        check(q in orb and all(p[i] in orb for p in permutations for i in orb),'orbit')
        walk(1<<q,syndrome[q],11,free^(1<<q))
        free^=mask(orb)
    check(found,'missing logical')
    return len(found)

if __name__=='__main__':
    writer=csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(['code','distance','X_supports','Z_supports'])
    for stem in ('180-12-12','180-12-12-b'):
        writer.writerow([stem,12,count(stem,'x'),count(stem,'z')])
