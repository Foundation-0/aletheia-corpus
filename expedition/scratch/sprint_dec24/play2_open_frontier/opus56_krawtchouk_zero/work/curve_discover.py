"""Scan exact zeros for fixed m using duality reduction (imports search.py)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from search import zeros_for, coeff_direct

def scan(m, Amax, kmin=0):
    out = []
    for A in range(0, Amax + 1):
        ks = zeros_for(A, m)
        if ks is None:
            out.append((A, None, None, 'IDENTICALLY_ZERO'))
            continue
        for k in ks:
            B = 2 * k + m - A
            if k < kmin or B < 0:
                continue
            assert coeff_direct(A, B, k) == 0
            out.append((A, B, k, 'ZERO'))
    return out

if __name__ == '__main__':
    m = int(sys.argv[1]); Amax = int(sys.argv[2])
    kmin = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    for row in scan(m, Amax, kmin):
        print(m, *row, flush=True)
