"""Check the ring task using the typed-graph reference as an exact oracle."""
import json
from pathlib import Path
import runpy
import sys

def adjacent(i,j):
    return max(abs(i//8-j//8),abs(i%8-j%8))==1


def main(path):
    api = runpy.run_path(str(Path(path)))
    edges = [api['Edge'](str(i),'near',str(j)) for i in range(64)
             for j in range(64) if adjacent(i,j)]
    store = api['Memory'](edges)
    hits = total = 0
    for i in range(64):
        square = str(i)
        two = store.compose(square,('near','near'))
        one = store.compose(square,('near',))
        shell = set(two)-set(one)-{square}
        for j in range(64):
            gold = max(abs(i//8-j//8),abs(i%8-j%8))==2
            path = store.shortest(square,str(j),'near',2)
            hits += int((str(j) in shell)==gold==(path is not None and len(path)==2))
            total += 1
    if hits!=total:
        raise ValueError('frontier mismatch')
    print(json.dumps(dict(arcs=len(edges),pairs=total,agree=hits)))


if __name__=='__main__':
    main(sys.argv[1])
