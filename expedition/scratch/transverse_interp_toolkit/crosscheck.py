import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/.cache/aletheia-work/transverse_interp_toolkit')
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
import exact_stability as es

def segment_distance(p, left, right):
    dx, dy = right[0]-left[0], right[1]-left[1]
    a, b = p[0]-left[0], p[1]-left[1]
    lines = ((0,0),(a,-dx),(-a,dx),(b,-dy))
    ts = {Q(0),Q(1)}
    for (u,v),(w,z) in combinations(lines,2):
        if v != z:
            t = Q(w-u, v-z)
            if 0 < t < 1:
                ts.add(t)
    return min(max(c+m*t for c,m in lines) for t in ts)

# disputed example first
points = [(0,0),(1,2),(2,-2)]
j=1
rivals = points[:j]+points[j+1:]
print("oracle example:", min(segment_distance(points[j],u,v) for u,v in combinations(rivals,2))/2)

grid = tuple(product((-1,0,1), repeat=2))
bad = 0; total = 0
for pts in combinations_with_replacement(grid, 4):
    for j, p in enumerate(pts):
        rivals = pts[:j]+pts[j+1:]
        dist = min(segment_distance(p,u,v) for u,v in combinations(rivals,2))
        got = es.tropical_label_radius(pts, j)
        total += 1
        if got != dist/2:
            bad += 1
            if bad < 4:
                print("MISMATCH", pts, j, got, dist/2)
print(f"grid crosscheck: {total} cases, {bad} mismatches")
