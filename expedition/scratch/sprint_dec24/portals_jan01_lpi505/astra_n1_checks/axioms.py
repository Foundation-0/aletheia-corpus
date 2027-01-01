"""Check cyclic graphs and recount tables from ordinal-determinacy 945131d4bd17d50454a94099e61a6e927960883f."""
import csv,sys
from collections import Counter
from itertools import product
from pathlib import Path

def closure(edges,own):
    labels=list(own)
    while True:
        old=labels.copy()
        for i,row in enumerate(edges):
            for j in row:
                labels[i] |= labels[j]
        if labels==old:
            return labels

def reachable(edges,own,root):
    todo=[root]
    seen=set()
    result=0
    while todo:
        i=todo.pop()
        if i not in seen:
            seen.add(i)
            todo.extend(edges[i])
            result |= own[i]
    return result

def premature(edges,own):
    cache={}
    def dfs(i):
        if i not in cache:
            cache[i]=0
            v=own[i]
            for j in edges[i]:
                v |= dfs(j)
            cache[i]=v
        return cache[i]
    return [dfs(i) for i in range(len(edges))]

def toy():
    edges=[[1,2],[0],[]]
    assert premature(edges,[0,0,2])==[2,0,2]
    assert closure(edges,[0,0,2])==[2,2,2]
    failures=0
    for mask in range(1<<9):
        edges=[[j for j in range(3) if mask & (1<<(3*i+j))] for i in range(3)]
        for own in product([0,1,2,4],repeat=3):
            correct=[reachable(edges,own,i) for i in range(3)]
            assert closure(edges,own)==correct
            failures += premature(edges,own)!=correct
    print('toy graphs with labels',32768,'premature-cache failures',failures)

def recount(path,n):
    print(path.name,n)
    for name in ('differences','roots'):
        with (path/(name+'.tsv')).open() as source:
            rows=list(csv.DictReader(source,delimiter='\t'))
        assert all(r['uncached']==r['audit']==r['package'] for r in rows)
        changed=[r for r in rows if r['stored']!=r['audit']]
        assert all((int(r['stored']) | int(r['audit']))==int(r['audit']) for r in changed)
        print(name,len(rows),len(changed),Counter((r['stored'],r['audit']) for r in changed))
        if name=='differences':
            assert len(rows)==len(changed)==n
            print(Counter(r['kind'] for r in changed))
        else:
            print([r['name'] for r in changed])
            if n==121: assert rows[0]['audit_count']=='33771' and rows[0]['stored']=='7'

if __name__=='__main__':
    toy()
    if len(sys.argv)>1:
        base=Path(sys.argv[1])/'evidence'
        recount(base/'v3/paper/live',121)
        recount(base/'clean-logs/aggregate/live',118)
