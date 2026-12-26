"""Exploratory: minimax search of slope 2c over the asymptotic machine."""
from proto_model import machine, LOG2, GAMMA
from math import exp

def F(d, w, c):
    """Required c > F(d,w,c) for certificate closure (B-units)."""
    r = machine(d, w, c)
    # lhs < rhs  <=>  E2 + 3E3 + 2E1 < delta + T5 + T6
    # E2 = E1 + x - gamma/log2, delta = c - 2w, x = d + w
    # => c > 3E1 + x + 2w - gamma/log2 + 3E3 - T5 - T6
    return 3 * r["E1"] + r["x"] + 2 * w - GAMMA / LOG2 + 3 * r["E3"] - r["T5"] - r["T6"]

def min_c(d, w, lo=0.5, hi=12.0, iters=42):
    """Smallest c with c > F(d,w,c) by bisection on g(c) = c - F(d,w,c)."""
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        if mid - F(d, w, mid) > 0:
            hi = mid
        else:
            lo = mid
    return hi

if __name__ == "__main__":
    print("Lean point check: c =", 11799/3200, " F =", F(69/32, 9/32, 11799/3200))
    print("min c at Lean (d,w):", min_c(69/32, 9/32), " slope:", 2*min_c(69/32, 9/32))
    print()
    best = None
    # coarse grid
    import itertools
    ds = [i / 8 for i in range(4, 49)]      # 0.5 .. 6.0
    ws = [i / 16 for i in range(1, 33)]      # 0 .. 2.0
    for d in ds:
        for w in ws:
            if d + w > 7.5:
                continue
            c = min_c(d, w)
            if best is None or c < best[0]:
                best = (c, d, w)
    print("coarse grid best: c=%.6f d=%.4f w=%.4f slope=%.6f" % (best[0], best[1], best[2], 2*best[0]))
    # local refinement
    c0, d0, w0 = best
    step_d, step_w = 0.05, 0.05
    for it in range(60):
        improved = False
        for dd, dw in ((step_d,0),(-step_d,0),(0,step_w),(0,-step_w),
                       (step_d,step_w),(-step_d,-step_w),(step_d,-step_w),(-step_d,step_w)):
            d1, w1 = d0 + dd, w0 + dw
            if d1 < 0 or w1 < 0 or d1 + w1 > 7.5:
                continue
            c1 = min_c(d1, w1)
            if c1 < c0 - 1e-12:
                c0, d0, w1best = c1, d1, w1
                w0 = w1
                improved = True
        if not improved:
            step_d *= 0.5
            step_w *= 0.5
            if step_d < 1e-7:
                break
    print("refined best: c=%.8f d=%.6f w=%.6f slope=%.8f" % (c0, d0, w0, 2*c0))
    r = machine(d0, w0, c0)
    for k in ("x","mu","delta","E1","E2","E3","T5","T6","lhs","rhs","margin"):
        print(f"  {k:7s} = {r[k]:.6f}")
