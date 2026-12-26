"""Optional exact endpoint evaluation for dense layers and 3 <= r <= 6."""
import os
import sys

# Allow running under "python3 -I", which drops the script directory from sys.path.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_prefix import F, check, report  # noqa: E402
if not __debug__:raise RuntimeError("Enable assertions")

R = [F(3), F(220, 67), F(4), F(30, 7), F(5), F(21, 4), F(6)]


def Wm(r):
    if r <= 4:
        return max(2-r/2, (28-r)/69)
    if r <= 5:
        return max(2-2*r/5, r/15)
    return max(2-r/3, r/21)


def run():
    X = [(F(1, 2), F(1, 3), 10), (F(3, 5), F(1, 3), 10),
         (F(3, 5), F(1), 10), (F(1), F(1), 16)]
    for x, tau, m in X:
        rows = [check(r, x, x, z, tau, 0, r, Wm(r), False)
                for r in R for z in [F(0), F(1, m)]]
        report(f"x={x}, tau={tau}", rows, F(1, 4000))
    for p in (11, 13):
        rows = [check(r, x, 2-r/p-x, F(1, p-1), 1, 0, r, Wm(r), False)
                for r in R for x in [1-r/(2*p), F(1)]]
        report(f"p={p}", rows, F(1, 4000))


if __name__ == "__main__":
    run()
