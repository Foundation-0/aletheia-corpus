#!/usr/bin/env python3
# verify_prime_witnesses.py -- independent verification of the plane-diagonal
# and addition-chain witnesses claimed in PRIME_PROOF.md (plane lengths
# 28/32/36/30 at p=2/3/5/7; chain upper bounds L_p* <= 15h+9).
#
# DATA SOURCE: prime_family.py instance()/chain() are used ONLY to obtain the
# data literals (rows, cols, weights). Every check below is an independent
# re-implementation: term construction from the PRIME_PROOF.md "Term cost"
# spec, row/column balances, detector incidence, cancellation, divided
# pairing, and (for p=2,3) a full independent lift_test obstruction
# rediscovery. Exact stdlib int arithmetic only; no floats; no bare asserts.

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import verify_ultra_witt_fmm as V
import prime_family as PF  # DATA SOURCE ONLY

check = V.check
say = V.say


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def split_terms(w, p):
    # Re-implementation of the PRIME_PROOF.md term construction:
    # generic: (w, z) and (w_j e_j, e_j - z) for j in supp(w)  [d+1 terms]
    # d=4, p odd: columns of diag(w) B B^-1 with B_kh = (-1)^popcount(k&h)
    # d=3, p=1 mod 3: B_kh = root^(k*h) with root^3 = 1
    support = [i for i, z in enumerate(w) if z]
    d = len(support)
    out = []
    if d == 3 and p % 3 == 1:
        root = next(a for a in range(2, p) if pow(a, 3, p) == 1)
        for k in range(3):
            b = [0] * len(w)
            c = [0] * len(w)
            for h, j in enumerate(support):
                x = pow(root, k * h, p)
                b[j] = w[j] * x % p
                c[j] = pow(d * x, -1, p)
            out.append((b, c))
    elif d == 4 and p % 2 == 1:
        for k in range(4):
            b = [0] * len(w)
            c = [0] * len(w)
            for h, j in enumerate(support):
                x = -1 if ((k & h).bit_count() % 2) else 1
                b[j] = w[j] * x % p
                c[j] = pow(d * x, -1, p)
            out.append((b, c))
    else:
        u = [1 if z else 0 for z in w]
        out.append((list(w), u))
        for j in support:
            out.append(([w[j] if i == j else 0 for i in range(len(w))],
                        [(1 if i == j else 0) - u[i] for i in range(len(w))]))
    return out


def verify_witness_independent(p, data, expected_len, label, rediscover):
    rows, cols, weights = data
    active = sorted(set().union(*[set(wd.keys()) for wd in weights.values()]))
    normals = [cols[j] for j in active]
    a = len(active)
    terms = []
    for i in sorted(weights.keys()):
        row = weights[i]
        w = [row.get(j, 0) for j in active]
        for (b, c) in split_terms(w, p):
            terms.append((list(rows[i]), b, c))
    check(len(terms) == expected_len, label + ': term count == ' + str(expected_len))
    # row balances: sum_u w_su * u == 0 (mod p) for each occupied row s
    for i in sorted(weights.keys()):
        acc = [0, 0, 0]
        for j, wgj in weights[i].items():
            u = cols[j]
            for h in range(3):
                acc[h] += wgj * u[h]
        check(all(x % p == 0 for x in acc), label + ': row balance')
    # column balances: sum_s w_su * s == 0 (mod p) for each occupied column u
    colacc = {}
    for i, row in weights.items():
        for j, wgj in row.items():
            acc = colacc.setdefault(j, [0, 0, 0])
            s = rows[i]
            for h in range(3):
                acc[h] += wgj * s[h]
    for j in sorted(colacc.keys()):
        check(all(x % p == 0 for x in colacc[j]), label + ': column balance')
    # detector incidence: P(x,b,c) = sum_u (x.u) b_u c_u over active normals
    for (x, b, c) in terms:
        for j in range(a):
            check(dot(x, normals[j]) * b[j] % p == 0, label + ': partial b')
            check(dot(x, normals[j]) * c[j] % p == 0, label + ': partial c')
        for h in range(3):
            check(sum(normals[j][h] * b[j] * c[j] for j in range(a)) % p == 0,
                  label + ': partial x')
    # cancellation mod p on every tensor coordinate + divided pairing
    carry = 0
    for h in range(3):
        for j in range(a):
            for k in range(a):
                total = 0
                for (x, b, c) in terms:
                    total += x[h] * b[j] * c[k]
                check(total % p == 0, label + ': cancellation coordinate')
                if j == k:
                    carry += normals[j][h] * (total // p)
    check(carry % p != 0, label + ': divided pairing nonzero')
    say('    ' + label + ': terms=' + str(len(terms)) + ' active=' + str(a)
        + ' pairing=' + str(carry % p) + ' mod ' + str(p)
        + ' (detector certificate verified: incidence + balances + cancellation)')
    if rediscover:
        # independent obstruction rediscovery via the frozen lift_test
        dims = (3, a, a)
        res = V.lift_test(p, dims, terms, None, label)
        check(res['verdict'] == 'OBSTRUCTED', label + ': lift_test obstruction')
        check(res['singular_terms'] == len(terms), label + ': all terms singular')
        say('    ' + label + ': independent lift_test OBSTRUCTED; derivative rank '
            + str(res['rank']) + ' of ' + str(res['N']) + '; detector norm '
            + str(res['detector_norm']) + '; pairing ' + str(res['pairing'])
            + ' mod ' + str(p) + '; singular ' + str(res['singular_terms']) + '/' + str(len(terms)))
    else:
        say('    ' + label + ': obstruction certified by the verified detector'
            + ' (nonzero divided pairing); lift_test rediscovery skipped for p>' + str(3))
    return len(terms), a, carry % p


def main():
    say('== verify_prime_witnesses.py: independent check of PRIME_PROOF.md witnesses ==')
    say('   (data literals from prime_family.instance/chain; all checks re-implemented)')
    # plane-diagonal witnesses: claimed lengths 28/32/36/30 at p=2/3/5/7
    for p, expected in ((2, 28), (3, 32), (5, 36), (7, 30)):
        data = PF.instance(p)
        verify_witness_independent(p, data, expected, 'plane_p' + str(p), rediscover=(p <= 3))
    # addition-chain witnesses: claimed L_p* <= 15h+9
    for p in (3, 5, 7, 11, 13, 31, 257):
        size, data = PF.chain(p)
        weights = data[2]
        length = sum(len(w) + (0 if (len(w) == 4 or (len(w) == 3 and p % 3 == 1)) else 1)
                     for w in weights.values())
        check(length <= 15 * size + 9, 'chain bound 15h+9 at p=' + str(p))
        verify_witness_independent(p, data, length, 'chain_p' + str(p) + '_h' + str(size),
                                   rediscover=False)
        say('    chain_p' + str(p) + ': h=' + str(size) + ' length=' + str(length)
            + ' <= 15h+9=' + str(15 * size + 9) + ' OK')
    say('PASS checks=' + str(V.CHECKS[0]))


if __name__ == '__main__':
    main()
