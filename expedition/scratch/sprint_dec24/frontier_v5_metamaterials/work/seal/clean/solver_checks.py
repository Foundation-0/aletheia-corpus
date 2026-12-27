"""Black-box mechanical and input checks for a compiled lattice_solver executable."""
from math import isclose, pi
from pathlib import Path
import subprocess
import sys


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def execute(text, valid=True):
    result = subprocess.run([str(Path(sys.argv[1]).resolve())], input=text, capture_output=True,
                            text=True, timeout=20)
    check(result.returncode == (0 if valid else 1) and not result.stderr, result.stderr or result.stdout)
    if not valid:
        return
    return [list(map(float, row.split()[1:])) for row in result.stdout.splitlines() if row.startswith("H ")]


def close(a, b):
    check(isclose(a, b, rel_tol=1e-8, abs_tol=1e-12), f"observed {a}, expected {b}")


def single(increment, x, y, theta, failure=1., sy=2.):
    return f"""1 {sy} 0 {failure} 1 0
{increment} {increment} {increment} {increment} 0 1e-10 4
2 1 1 2
0 0 1 1 1 0 0 {theta} -1
1 0 1 1 1 {x} {y} {theta} -1
0 1 0 0 1 0.1
0
"""


def main():
    # Unit bar with rectangular area 0.1. Work is conjugate to load parameter.
    for x in (-1, 1):
        sample = single(.01, x, 0, 0)
        last = execute(sample)[-1]
        close(last[1], .001)
        close(last[3], .000005)
    # A finite rotation should have no stored energy.
    turned = execute(single(1, -1, 1, pi/2))[-1]
    close(turned[3], 0)
    yielded = execute(single(.02, 1, 0, 0, sy=.005))[-1]
    close(yielded[1], .0005)
    close(yielded[4], .1*.005*.015)
    broken = execute(single(.02, 1, 0, 0, failure=.01))[-1]
    close(broken[2], 1)
    close(broken[1], 0)
    close(broken[6], .1*.02**2/2)
    # A free midpoint must equilibrate. This exercises the constrained rows of the tangent.
    chain = sample.replace("2 1 1 2", "3 2 1 2").replace("0 1 0 0 1 0.1",
        "0.5 0 0 0 0 0 0 0 0\n0 2 0 0 2 0.1\n2 1 0 1 2 0.1")
    close(execute(chain)[-1][1], .001)
    # One approaching vertical bar, one stationary horizontal bar, one active contact.
    contact = """1 1 0 1 1 1
.15 .15 .15 .15 0 1e-10 4
4 2 2 4
0 0 1 1 1 0 0 0 -1
1 0 1 1 1 0 0 0 -1
.5 .2 1 1 1 0 -1 0 -1
.5 1.2 1 1 1 0 -1 0 -1
0 1 0 0 1 .1
2 3 1 0 1 .1
0
"""
    last = execute(contact)[-1]
    close(last[5], .05**2/2)
    close(last[1], .05)
    tests = [sample.replace("2 1 1 2", f"{n} 1 1 2") for n in (-1, 2147483647, 10**30)]
    tests += [sample.replace("0 1 0 0 1 0.1", e) for e in (
        "0 2 0 0 1 .1", "0 1 1 0 1 .1", "0 0 0 0 1 .1", "0 1 0 0 1 0",
        "0 1 0 0 1 nan", "0 1 0 0 1 inf", "0 1 0 1 2 .1")]
    tests += [sample.replace("\n1 0 1 1 1", "\n0 0 1 1 1"), sample[:-2]+"-1\n",
              sample.replace("0.01 0.01 0.01 0.01", "0.01 0 0 0"), chain[:-20]]
    for bad in tests:
        check(bad != sample, "control did not change input")
        execute(bad, False)
    print(f"7 mechanical cases passed, {len(tests)} invalid inputs rejected")


if __name__ == "__main__":
    main()
