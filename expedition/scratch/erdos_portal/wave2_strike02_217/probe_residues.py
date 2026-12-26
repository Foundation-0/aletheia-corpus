"""Check the parabola family and distinguish exact labels from residue labels."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent / 'replay'))
import geometry
import oracle

rows = []
for n in (8,9,10,11,12,13,14):
    for M in (1,2,3,7,13,49,81,91):
        L = n*M
        sites = tuple((j-L*j*j,2*L*j*j) for j in range(n))
        exact = geometry.audit(sites)
        if exact!=oracle.audit(sites) or exact[1:]!=(0,0):
            raise AssertionError((n,M))
        labels = Counter()
        for i,j in combinations(range(n),2):
            d=geometry.distance(sites[i],sites[j])
            if d!=(j-i)**2*(1+3*L*L*(i+j)**2):
                raise AssertionError((n,M,i,j))
            labels[d % (L*L)] += 1
        if labels != {k*k:n-k for k in range(1,n)} or len(exact[0])!=n*(n-1)//2:
            raise AssertionError((n,M,labels))
        rows.append([n,M,len(labels),len(exact[0])])
print(json.dumps(rows))
