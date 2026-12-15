import sys
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
sys.path.insert(0, '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_p11_faulhaber_walls')
import verify_faulhaber_walls as vfw


def lagrange_poly_mod_p(xs, ys, p):
    # Find minimal degree polynomial f(m) mod p matching (xs, ys)
    n = len(xs)
    coeffs = [0] * n
    for i in range(n):
        num = [1]
        den = 1
        for j in range(n):
            if i == j:
                continue
            # multiply num by (x - xs[j])
            nxt = [0] * (len(num) + 1)
            for k, c in enumerate(num):
                nxt[k] = (nxt[k] - c * xs[j]) % p
                nxt[k + 1] = (nxt[k + 1] + c) % p
            num = nxt
            den = (den * (xs[i] - xs[j])) % p
        inv_den = pow(den, -1, p)
        scale = (ys[i] * inv_den) % p
        for k, c in enumerate(num):
            coeffs[k] = (coeffs[k] + c * scale) % p
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs


def check_s_unit_poly(args):
    p, s = args
    K = p - 1
    r = p - 2
    base = vfw.naive(K, r)
    cap = base + 4
    q = p ** cap
    ys = []
    vals = []
    for m in range(p):
        v = vfw.sequence(p, m, s, 1, r, cap)
        z = vfw.filt(v, p, K)
        pair = vfw.angular(z[r], p, q)
        vals.append((m, pair))
        if pair is not None and pair[0] == base - 1:
            ys.append(pair[1])
        else:
            ys.append(0)
    poly = lagrange_poly_mod_p(list(range(p)), ys, p)
    return (p, s, base, vals, poly)


def check_cm_job(args):
    p, m, s, R, cap = args
    t0 = time.monotonic()
    v = vfw.sequence(p, m, s, 1, R, cap)
    dt = time.monotonic() - t0
    K = p - 1
    z, y = vfw.cm_filters(v, p, s, K)
    ts = vfw.traces(p, s)
    start = (2 * len(ts) + 1) * K - 2
    q = p ** cap
    out = []
    for r in range(start, R + 1):
        base = vfw.naive(K, r) - len(ts) * K * K
        out.append((r, base, vfw.angular(y[r], p, q)))
    return (p, m, s, ts, round(dt, 2), out)


if __name__ == '__main__':
    t0 = time.monotonic()
    with ProcessPoolExecutor(max_workers=6) as pool:
        # 1) Interpolate u(m) mod p at K = p-1, r = p-2 for s=1, 2 across p = 5, 7, 11, 13
        unit_jobs = [(p, s) for p in (5, 7, 11, 13) for s in (1, 2)]
        # 2) Check p=11, s=6 at m=-1, 1, 2 for r=28, 29, 30
        cm_jobs = [
            (11, -1, 6, 30, 196),
            (11, 1, 6, 30, 196),
            (11, 2, 6, 30, 196),
        ]
        f_units = pool.map(check_s_unit_poly, unit_jobs)
        f_cm = pool.map(check_cm_job, cm_jobs)
        for p, s, base, vals, poly in f_units:
            zeros = [m for m, pair in vals if pair is None or pair[0] >= base]
            print(f'UNIT POLY p={p} s={s} base={base} deg={len(poly)-1} poly={poly} zeros={zeros}')
        for res in f_cm:
            print('CM:', res)
    print(f'Total elapsed: {time.monotonic()-t0:.2f}s')
