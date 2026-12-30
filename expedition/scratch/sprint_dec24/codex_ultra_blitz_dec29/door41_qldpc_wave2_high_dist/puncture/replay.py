"""Independently apply the punctures and appended checks in provenance.json."""
from pathlib import Path
import json
here = Path(__file__).resolve().parent
official = here.parent / 'official'
def select(rows):
    pivots = {}
    indices = []
    for i,row in enumerate(rows):
        v=sum(1<<q for q in row)
        while v:
            j=v.bit_length()-1
            if j not in pivots:
                pivots[j]=v
                indices.append(i)
                break
            v ^= pivots[j]
    return indices

def outcome(parent,moves):
    a=json.loads((official/'codes'/(parent+'.json')).read_text())
    checks=a['checks']
    n=a['n']
    for side,q in moves:
        if side not in 'XZ' or not 0<=q<n:raise ValueError((side,q))
        for c in 'XZ':
            rows=[[j-int(j>q) for j in r if j!=q] for r in checks[c] if c==side or q not in r]
            checks[c]=[rows[i] for i in select(rows)]
        n-=1
    return checks

def replay(recipe):
    if 'collapse' in recipe:
        p,q=recipe['collapse']
        parent=json.loads((official/'codes'/(recipe['parent']+'.json')).read_text())['checks']
        checks={}
        for c in 'XZ':
            rows=parent[c]
            if c=='Z':rows=sorted(rows,key=lambda r:(len(r),sum(1<<j for j in r)))
            kept=[]
            for row in rows:
                if c=='Z' and (p in row)!=(q in row):continue
                sites=set(row)
                if c=='X' and q in sites:sites.symmetric_difference_update({p})
                kept.append(sorted(j-int(j>q) for j in sites if j!=q))
            checks[c]=[kept[i] for i in select(kept)]
    else:
        checks=outcome(recipe['parent'],recipe['moves'])
    for c in 'XZ':
        checks[c].extend(recipe['add'][c])
    return checks

def records():
    return json.loads((here/'provenance.json').read_text())

def main():
    for label,r in records().items():
        me=replay(r)
        if me!=json.loads((here/r['file']).read_text()):
            raise ValueError(label)
        print('PASS',label)
if __name__=='__main__':main()
