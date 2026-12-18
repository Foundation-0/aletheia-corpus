import sys, time
sys.path.insert(0, '../verify')
import verifier_a as V
N = int(sys.argv[1])
t = time.time()
ds = V.defects(N)
print('time', round(time.time() - t, 1), file=sys.stderr)
eq1 = [n for n, d in ds if d == 1]
print('eq1', eq1)
best = max((d, -n) for n, d in ds if n >= 16)
print('max defect n>=16:', -best[1], best[0])
print('n=204 M=', V.exact_M(204) if N >= 204 else None)
print('maxdefect overall <=1:', all(d <= 1 for n, d in ds))
