#!/usr/bin/env python3
# verify_fmm_seeds.py -- independent verification of the fixed-target FMM
# seeds claimed in FMM_PROOF.md (43-term <3,3,3> mod 2, 56-term <3,3,4> mod 3).
# Parses the SEEDS data literal from fmm_family.py via AST (executes none of
# that file's logic) and re-checks every claim with the frozen exact toolkit
# in verify_ultra_witt_fmm.py. Exact int/Fraction arithmetic only.

import ast
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import verify_ultra_witt_fmm as V

check = V.check
say = V.say


def load_seeds(path):
    src = open(path).read()
    tree = ast.parse(src)
    for node in tree.body:
        if isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name) and tgt.id == 'SEEDS':
                    return ast.literal_eval(node.value)
    raise RuntimeError('SEEDS literal not found in ' + path)


def decode_terms(code, dims, q):
    terms = []
    for t in code:
        vecs = []
        for x, n in zip(t, dims):
            vecs.append([(x // (q ** k)) % q for k in range(n)])
        terms.append(tuple(vecs))
    return terms


def detector_incidence_ok(phi, terms, dims, q):
    # For each term and each mode l: contracting phi with the term's other
    # two factors must give the zero vector in mode l (mod q).
    dA, dB, dC = dims
    for t in terms:
        for l in range(3):
            i, j = (l + 1) % 3, (l + 2) % 3
            acc = {}
            for r, v in phi.items():
                key = r[l]
                acc[key] = acc.get(key, 0) + v * t[i][r[i]] * t[j][r[j]]
            for key, val in acc.items():
                check(val % q == 0, 'detector incidence mode ' + str(l))
    return True


def main():
    say('== verify_fmm_seeds.py: independent check of FMM_PROOF.md seed claims ==')
    seeds = load_seeds('fmm_family.py')
    for q in (2, 3):
        dims, phi, code = seeds[q]
        h = q + 1
        say('-- field p=' + str(q) + ' dims ' + str(dims) + ' h=' + str(h))
        check(tuple(dims) == ((9, 9, 9) if q == 2 else (9, 12, 12)), 'seed dims')
        terms = decode_terms(code, dims, q)
        nterms = len(terms)
        check(nterms == (43 if q == 2 else 56), 'seed term count')
        check(len(phi) == (12 if q == 2 else 15), 'detector support size')
        for t in terms:
            check(all(any(v) for v in t), 'nonzero term factors')
        # target: M_h = sum_{i,j<3, k<h} e_{3i+j} (x) e_{hj+k} (x) e_{3k+i}
        target, tdims = V.fmm_tensor(3, 3, h)
        check(tuple(tdims) == tuple(dims), 'target dims match seed dims')
        dA, dB, dC = dims
        n = dA * dB * dC

        def idx(x, y, z):
            return (x * dB + y) * dC + z

        # exact integer residual d per coordinate: sum of terms minus target
        d = [0] * n
        for (u, v, w) in terms:
            for x in range(dA):
                if not u[x]:
                    continue
                for y in range(dB):
                    if not v[y]:
                        continue
                    uv = u[x] * v[y]
                    base = (x * dB + y) * dC
                    for z in range(dC):
                        if w[z]:
                            d[base + z] += uv * w[z]
        for i in range(n):
            d[i] -= target[i]
        for i in range(n):
            check(d[i] % q == 0, 'seed cancellation mod p coordinate ' + str(i))
        # displayed detector: incidence + divided pairing
        detector_incidence_ok(phi, terms, dims, q)
        pairing = 0
        for r, v in phi.items():
            pairing += v * (d[idx(r[0], r[1], r[2])] // q)
        check(pairing % q != 0, 'displayed detector pairing nonzero')
        say('    displayed detector: support ' + str(len(phi)) + ', all '
            + str(nterms) + ' terms satisfy the three incidence conditions, divided pairing '
            + str(pairing % q) + ' mod ' + str(q) + ' (claimed 1)')
        check(pairing % q == 1, 'displayed detector pairing == 1 mod p')
        # term-column rank (linear independence of the term tensors)
        rows = []
        for (u, v, w) in terms:
            row = [0] * n
            for x in range(dA):
                if not u[x]:
                    continue
                for y in range(dB):
                    if not v[y]:
                        continue
                    uv = u[x] * v[y]
                    base = (x * dB + y) * dC
                    for z in range(dC):
                        if w[z]:
                            row[base + z] = (uv * w[z]) % q
            rows.append(row)
        trank = V.gf_rank_list(rows, q)
        check(trank == nterms, 'term columns independent')
        say('    term-column rank ' + str(trank) + ' == ' + str(nterms)
            + ' (no nonempty zero subsum)')
        # independent lift test: obstruction rediscovery + tangent rank
        res = V.lift_test(q, dims, terms, target, 'fmmseed_p' + str(q))
        check(res['verdict'] == 'OBSTRUCTED', 'seed must be obstructed p=' + str(q))
        check(res['singular_terms'] == nterms, 'all seed terms singular wrt independent detector')
        expected_tangent = 640 if q == 2 else 1057
        check(res['rank'] == expected_tangent,
              'tangent rank == ' + str(expected_tangent) + ' (got ' + str(res['rank']) + ')')
        say('    independent lift test: OBSTRUCTED; tangent (derivative) rank '
            + str(res['rank']) + ' of ' + str(res['N']) + ' (claimed ' + str(expected_tangent)
            + '); independent detector norm ' + str(res['detector_norm'])
            + '; pairing ' + str(res['pairing']) + ' mod ' + str(q)
            + '; singular terms ' + str(res['singular_terms']) + '/' + str(nterms))
        # rank with carry: derivative columns augmented with kappa
        kappa = [(d[i] // q) % q for i in range(n)]
        field = V.make_field(q, n)
        pack = field[4]
        cols = []
        for ti in range(nterms):
            u, v, w = terms[ti]
            for hh in range(dA):
                vals = [0] * n
                for y in range(dB):
                    if not v[y]:
                        continue
                    for z in range(dC):
                        if w[z]:
                            vals[idx(hh, y, z)] = (v[y] * w[z]) % q
                cols.append(vals)
            for hh in range(dB):
                vals = [0] * n
                for x in range(dA):
                    if not u[x]:
                        continue
                    for z in range(dC):
                        if w[z]:
                            vals[idx(x, hh, z)] = (u[x] * w[z]) % q
                cols.append(vals)
            for hh in range(dC):
                vals = [0] * n
                for x in range(dA):
                    if not u[x]:
                        continue
                    for y in range(dB):
                        if v[y]:
                            vals[idx(x, y, hh)] = (u[x] * v[y]) % q
                cols.append(vals)
        prows = [pack(c) for c in cols] + [pack(kappa)]
        pc, pr, f2 = V.packed_rref(prows, q, n, n)
        rank_with_carry = len(pc)
        check(rank_with_carry == expected_tangent + 1,
              'rank with carry == tangent+1 (got ' + str(rank_with_carry) + ')')
        say('    rank with carry ' + str(rank_with_carry) + ' == tangent rank + 1 (claimed '
            + str(expected_tangent + 1) + '): carry outside derivative image confirmed')
    say('PASS checks=' + str(V.CHECKS[0]))


if __name__ == '__main__':
    main()
