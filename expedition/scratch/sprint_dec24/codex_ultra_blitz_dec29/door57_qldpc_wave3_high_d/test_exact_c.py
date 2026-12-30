"""Test the executable against literal enumeration on small CSS pairs."""

import subprocess
from css_io import cert
from test_verify_door57 import spaces, dual


def check_case(n, x, z):
    c = {
        k: [[i for i in range(n) if (a >> i) & 1] for a in sorted(rows) if a]
        for k, rows in [("X", x), ("Z", z)]
    }
    r = cert(n, c)
    for side, valid in [("X", dual(n, z) - x), ("Z", dual(n, x) - z)]:
        if (
            r["d" + side.lower()] != min(map(int.bit_count, valid))
            or sum(1 << i for i in r["L" + side]) not in valid
        ):
            raise ValueError((n, c, r))


def main():
    cases = 0
    for n in range(1, 6):
        pool = {s: dual(n, s) for s in spaces(n)}
        for x in pool:
            for z in pool:
                if x < pool[z]:
                    check_case(n, x, z)
                    cases += 1
    print("C literal test passed for", cases, "ordered CSS pairs including empty sides, n <= 5")
    for data in (
        "3 1 1 1 0 1 0",
        "3 1 1 2 1 1 1 0",
        "3 1 1 2 1 3 1 0",
        "3 1 1 1 0 1 1 bad",
        "2 1 1 1 0 1 1",
    ):
        r = subprocess.run([".work/exact"], input=data, text=True, capture_output=True)
        if r.returncode != 2:
            raise ValueError((data, r))
        print("Rejected:", r.stderr.strip())


if __name__ == "__main__":
    main()
