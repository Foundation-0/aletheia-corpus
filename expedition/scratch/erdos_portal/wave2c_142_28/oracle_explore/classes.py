from functools import reduce
from operator import xor
from itertools import combinations, permutations
from collections import Counter
def reps(d):
    frame = {0} | {2**i for i in range(d)}
    types = {}
    for extra in combinations(sorted(set(range(2**d)) - frame),7-d):
        holes=sorted(frame.union(extra))
        rel=[s for s in range(1,256) if not s.bit_count()%2 and reduce(xor,[x for i,x in enumerate(holes) if (s>>i)&1],0)==0]
        def canonical():
            for vectors in permutations(rel,7-d):
                sums={0}
                for x in vectors:
                    sums|={v^x for v in sums}
                if len(sums) != len(rel)+1:continue
                yield tuple(sorted(sum(((v>>i)&1)<<j for j,v in enumerate(vectors)) for i in range(8)))
        key= min(canonical()) if d!=3 else ()
        weights=tuple(sorted(x.bit_count() for x in rel))
        types.setdefault((weights,key),holes)
    return types
from normal_oracle import cover
for d in [4,3]:
    for key,val in reps(d).items():
        print(d,key,val,flush=True)
        print(cover(set(range(32))-set(val)),flush=True)
