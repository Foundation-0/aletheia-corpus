import sys, time
from concurrent.futures import ProcessPoolExecutor
sys.path.insert(0, '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_p11_faulhaber_walls')
import verify_faulhaber_walls as vfw

def check_m(args):
    s, m, n = args
    cap = 300
    v = vfw.sequence(5, m, s, n, 22, cap)
    z = vfw.filt(v, 5, 23)
    return s, m, n, vfw.angular(z[22], 5, 5**cap)

if __name__ == '__main__':
    jobs = (
        [(1, m, 1) for m in (-4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 11, 26, 126)]
        + [(1, 1, 2)]
        + [(2, m, 1) for m in (-4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 26)]
    )
    t0 = time.time()
    with ProcessPoolExecutor(max_workers=6) as pool:
        res = list(pool.map(check_m, jobs))
    print(f"H4 sweep ({len(jobs)} jobs) done in {time.time()-t0:.2f}s:")
    for s, m, n, pair in res:
        print(f"  s={s}, n={n}, m={m:4d} (m%5={m%5}, m%25={m%25:2d}): {pair}")
