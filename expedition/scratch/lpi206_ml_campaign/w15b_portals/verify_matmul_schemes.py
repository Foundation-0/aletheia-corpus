#!/usr/bin/env python3
"""Independent sparse coefficient comparison; input is catalogue JSON, not executable code."""
import argparse
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import json
import math
import sys

ROOT = Path(__file__).resolve().parent / 'matmul-explicit-schemes'

def check(d, prime=None):
    m, n, p = d['n']
    rank = d['m']
    if min(m, n, p, rank) < 1:
        raise ValueError('invalid shape or rank')
    factors = []
    for name, size in [('u_sparse', m*n), ('v_sparse', n*p), ('w_sparse', m*p)]:
        raw = d[name]
        if set(raw) != {str(i) for i in range(rank)}:
            raise ValueError('missing or extra rank terms in ' + name)
        terms = []
        for r in range(rank):
            item = raw[str(r)]
            indices, coeffs = item['i'], item['c']
            if len(indices) != len(coeffs) or len(set(indices)) != len(indices):
                raise ValueError('malformed sparse vector')
            term = []
            for idx, coeff in zip(indices, coeffs):
                if not isinstance(idx, int) or not 0 <= idx < size:
                    raise ValueError('sparse index out of range')
                if not isinstance(coeff, (int, str)) or isinstance(coeff, bool):
                    raise ValueError('inexact coefficient')
                c = Fraction(coeff)
                if not c:
                    raise ValueError('explicit zero')
                if prime is not None and c.denominator % prime == 0:
                    raise ValueError('denominator not invertible modulo prime')
                term.append((idx, c))
            terms.append(term)
        factors.append(terms)
    u, v, w = factors
    by_output = [[] for _ in range(m*p)]
    for r, wr in enumerate(w):
        for z, c in wr:
            by_output[z].append((r,c))
    failures = 0
    example = None
    growth = 0.0
    additions = sum(max(0, len(t)-1) for ts in (u,v) for t in ts)
    additions += sum(max(0,len(terms)-1) for terms in by_output)
    coeffs = [c for ts in factors for t in ts for _,c in t]
    for r in range(rank):
        growth += math.prod(math.sqrt(float(sum(c*c for _,c in ts[r]))) for ts in factors)
    emax = Fraction(0)
    for z, terms in enumerate(by_output):
        sums = defaultdict(Fraction)
        e = Fraction(0)
        for r, wc in terms:
            e += abs(wc)*sum(abs(c) for _,c in u[r])*sum(abs(c) for _,c in v[r])
            for x, uc in u[r]:
                for y, vc in v[r]:
                    sums[(x,y)] += uc*vc*wc
        emax = max(emax,e)
        # A and B use row-major indexing, output uses column-major.
        a, b = z % m, z // m
        for j in range(n):
            sums[(a*n+j,j*p+b)] -= 1
        for (x,y), value in sums.items():
            if prime is None:
                bad = bool(value)
            else:
                bad = value.numerator % prime != 0
            if bad:
                failures += 1
                if example is None: example = [x,y,z,str(value)]
    denoms = sorted({c.denominator for c in coeffs})
    return {'shape':[m,n,p], 'rank':rank, 'domain':'Q' if prime is None else 'F'+str(prime),
            'pass':failures==0,'nonzero_residuals':failures,'example':example,
            'denominators':denoms,'dyadic':all(q & (q-1)==0 for q in denoms),
            'max_abs_coefficient':str(max(map(abs,coeffs))), 'direct_additions':additions,
            'frobenius_growth':growth, 'E_max_output_l1':str(emax)}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('files',nargs='*',help='JSON paths; default all tracked release files')
    ap.add_argument('--prime',type=int)
    args=ap.parse_args()
    if args.prime is not None and (args.prime < 2 or any(args.prime % k == 0 for k in range(2,math.isqrt(args.prime)+1))):
        ap.error('--prime must be prime')
    # A correct scalar identity and a deliberately corrupted coefficient exercise both outcomes.
    tiny={'n':[1,1,1], 'm':1, 'u_sparse':{'0':{'i':[0],'c':[1]}}, 'v_sparse':{'0':{'i':[0],'c':[1]}}, 'w_sparse':{'0':{'i':[0],'c':[1]}}}
    if not check(tiny)['pass']:
        raise RuntimeError('self-test rejected a valid identity')
    tiny['w_sparse']['0']['c'][0]=2
    if check(tiny)['pass'] or check(tiny,3)['pass']:
        raise RuntimeError('self-test accepted an incorrect identity')
    paths=[Path(x) for x in args.files] if args.files else sorted(ROOT.glob('r*/*.json'))
    if not paths: raise SystemExit('No scheme files found')
    ok=0
    for path in paths:
        try:
            result=check(json.loads(path.read_text()),args.prime)
            result['file']=str(path)
        except Exception as exc:
            result={'file':str(path),'pass':False,'error':str(exc)}
        print(json.dumps(result,sort_keys=True),flush=True)
        ok += result['pass']
    print(json.dumps({'passed':ok,'failed':len(paths)-ok,'total':len(paths)}),flush=True)
    return 0 if ok == len(paths) else 1
if __name__ == '__main__':
    sys.exit(main())
