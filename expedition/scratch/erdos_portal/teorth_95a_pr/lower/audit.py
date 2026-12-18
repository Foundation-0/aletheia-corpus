"""Integer replay of logged elite values by an independent path relation."""
import glob
import re
from fractions import Fraction
from collections import Counter
from functools import lru_cache

@lru_cache(maxsize=None)
def matrices(h):
    width = 2*h+1
    diagonal = sum(1 << (i*(width+1)) for i in range(width))
    opposite = sum(1 << (i*(width-1)+width-1) for i in range(width))
    return width, diagonal, opposite, (1 << (width*width))-1

def attainable(pairs,h):
    width, graph, inverse, window = matrices(h)
    for u,v in pairs:
        graph = ((graph >> (2*u*width)) | (graph << (2*v*width))) & window
    return bool(graph & inverse)

def check(path):
    data=[]
    with open(path) as stream:
        for q,line in enumerate(stream):
            prefix, _, tail = line.partition(' (')
            fields = {k:int(v) for k,v in (field.split('=') for field in prefix.split())}
            pairs = [tuple(map(int,m)) for m in re.findall(r'\((\d+),(\d+)\)', '('+tail)]
            m,D,h = (fields[k] for k in ('m','D','value'))
            if q!=fields['q'] or len(pairs)!=m or min(min(u,v) for u,v in pairs)<0 or max(u+v for u,v in pairs)>D or h*8>D*9:
                raise ValueError(line)
            if attainable(pairs,h-1) or not attainable(pairs,h):
                raise ValueError(line)
            data.append((m,D,Fraction(h,D),fields['calls']))
    return data

if __name__=='__main__':
    all_results=[]
    for path in sorted(glob.glob('search[0-7].txt')):
        rows=check(path)
        print(path, len(rows),sum(c for m,d,v,c in rows),max(v for m,d,v,c in rows),sum(8*v==9 for m,d,v,c in rows))
        all_results.extend(rows)
    print('sweeps',len(all_results),'score calls',sum(c for m,d,v,c in all_results))
    print('m','#sweeps','best', 'best_strictly_below', '#ties')
    for n in range(12,25):
        vals=[v for m,d,v,c in all_results if m==n]
        print(n,len(vals),max(vals),max(v for v in vals if 8*v<9),sum(8*v==9 for v in vals))
    for D in sorted({d for m,d,v,c in all_results}):
        vals=[v for m,d,v,c in all_results if d==D]
        print('D=',D,len(vals),max(vals),sum(8*v==9 for v in vals))
