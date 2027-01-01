"""Verify the four examples and the center formula over Q(sqrt(5))."""
from pathlib import Path
import sys
import json

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from verify import K, O, ONE, analyze, point, require, add, rotate

# Coefficients of a in the basis 1, phi.
SCALES = {397:(0,2), 2815:(-4,4), 4383:(6,-2), 9343:(4,0)}

def check(n):
    data = json.loads((here / f"{n}.json").read_text())
    require(data['rotation_steps']==2, "wrong turn")
    pivot = point(data['center'])
    A, B = SCALES[n]
    a = K(A+B, B)
    v = (ONE, O)
    require(tuple((a+a)*u for u in pivot) == add(v, rotate(v, 2)), "wrong center")
    cells = [list(map(point, poly)) for poly in data['convex_cells']]
    stats = analyze(cells, pivot, 2)
    require(stats == data['metrics'] and stats['interior_segments']==n, "wrong counts")
    print('PASS', n, data['center'], stats, flush=True)

if __name__=='__main__':
    for n in SCALES:
        check(n)
