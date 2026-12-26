"""Exact six-site specialization. See local notes for the coverage argument."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import json
import sys

base = Path(__file__).resolve().parent / 'replay'
sys.path.insert(0, str(base))
import geometry
import extensions
import oracle
from mutants import mutate
import rigidity

core = tuple(geometry.SEED[i] for i in (0,2,4,5,6,7))
full = mutate(rigidity, "c, i, j, k}) > 4", "c, i, j, k}) > 5")
second = mutate(oracle, 'len(sites) != 8 or len(set(sites)) != 8',
                'len(sites) != 6 or len(set(sites)) != 6')
rank, factor = full.certify(core)
if (rank, factor) != (42, (1,3)):
    raise AssertionError('global shape')
rat, irr = extensions.census(core)
if (rat,irr) != second.census(core):
    raise AssertionError('candidate comparison')
old = set(geometry.audit(core)[0])
if len(old)!=6 or max(irr.values()) > 2 or {len(t) for t in irr}!={4}:
    raise AssertionError('irrational bound')
rational = []
for p in sorted(rat):
    a = geometry.audit(core+(p,))
    if a != oracle.audit(core+(p,)):
        raise AssertionError(p)
    if a[1:] == (0,0):
        fresh = set(a[0])-old
        if not fresh or any({(d,0) for d in fresh}<=t for t in irr):
            raise AssertionError('mixed pair may fit')
        rational.append(p)
def keep(s):
    return {x:v for x,v in s.items() if v<=4}
found=keep(extensions.extensions(core,rational))
if found != keep(oracle.compatible_sets(core,rational)):
    raise AssertionError('extension comparison')
H=Counter((len(x),v) for x,v in found.items())
if {k:v for k,v in H.items() if k[0]>=3}!={(3,3):2,(3,4):9,(4,4):3}:
    raise AssertionError(H)
eleven=geometry.SEED+((-4,1),(-3,-2),(-3,4))
if geometry.audit(eleven) != oracle.audit(eleven) or len(geometry.audit(eleven)[0])!=11 or geometry.audit(eleven)[1:]!=(0,0):
    raise AssertionError(eleven)
result={'six_sites':core,'rank':rank,'factor':factor,'rational_candidates':len(rat),
        'irrational_candidates':sum(irr.values()),'max_irrational_group':max(irr.values()),
        'valid_rational':len(rational), 'rational_extensions':[[*k,v] for k,v in sorted(H.items())],
        'min_distances_9_to_11':[9,10,11], 'witness_11':eleven}
print(json.dumps(result,indent=2))
