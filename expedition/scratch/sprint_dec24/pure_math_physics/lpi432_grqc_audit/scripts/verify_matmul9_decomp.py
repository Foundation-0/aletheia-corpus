#!/usr/bin/env python3
"""Independent zero-float checker for the only explicit bilinear decomposition found in
lukehutch/matmul-9-ov-4 @ 3ab70665 (the 2x2 rank-7 Strassen products in
verification/matmul_9_4_constant_check.py).

Clean-room: no code from the audited repo is imported, executed or vendored. The audited file
is read as TEXT DATA only; its `mN = (...) * (...)` product lines and its `c11 = ...` decoder
line are parsed by a small tokenizer (no eval) into integer coefficient vectors.

Checks (all exact integer arithmetic, no floats, no bare assert):
  1. exactly seven products m1..m7 are parsed; each is (linear form in a) * (linear form in b);
  2. the parsed c11 decoder reproduces the C11 slice of <2,2,2> exactly;
  3. the repo supplies no decoders for C12, C21, C22, so we search all w in {-1,0,1}^7 for each
     remaining output entry and require at least one exact decoder (=> full <2,2,2> rank <= 7);
  4. negative controls: every single sign flip inside any multi-term factor breaks the full
     identity (flips of single-variable factors are equivalent mutants and skipped); every
     6-product subset fails to admit {-1,0,1} decoders for all four outputs;
  5. re-checks a handful of concrete integer inequalities stated in the repo's Lean files
     (our own hardcoded numbers; Python big ints).

Usage: python3 -I -B verify_matmul9_decomp.py <path/to/matmul_9_4_constant_check.py> [out.json]
Exit 0 iff every check passes.
"""
import itertools
import json
import re
import sys

A_VARS = ["a11", "a12", "a21", "a22"]
B_VARS = ["b11", "b12", "b21", "b22"]
TOKEN_RE = re.compile(r"\s*(?:([ab][12][12])|(m[1-9])|([+\-*()]))")


class CheckError(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckError(msg)


def tokenize(s):
    toks, i = [], 0
    s = s.rstrip()
    while i < len(s):
        m = TOKEN_RE.match(s, i)
        if not m or m.end() == i:
            if s[i:].strip() == "":
                break
            raise CheckError("untokenizable input near: %r" % s[i:i + 20])
        toks.append(m.group(1) or m.group(2) or m.group(3))
        i = m.end()
    return toks


def parse_linear(toks, pos, varset):
    """linear := ['-'] var (('+'|'-') var)*  -> (coeff dict, new pos)"""
    coeffs = {v: 0 for v in varset}
    sign = 1
    if pos < len(toks) and toks[pos] == "-":
        sign, pos = -1, pos + 1
    require(pos < len(toks) and toks[pos] in varset, "expected variable at %d in %r" % (pos, toks))
    coeffs[toks[pos]] += sign
    pos += 1
    while pos < len(toks) and toks[pos] in ("+", "-"):
        sign = 1 if toks[pos] == "+" else -1
        pos += 1
        require(pos < len(toks) and toks[pos] in varset, "expected variable after sign in %r" % toks)
        coeffs[toks[pos]] += sign
        pos += 1
    return coeffs, pos


def parse_factor(toks, pos, varset):
    if toks[pos] == "(":
        c, pos = parse_linear(toks, pos + 1, varset)
        require(pos < len(toks) and toks[pos] == ")", "missing ')' in %r" % toks)
        return c, pos + 1
    return parse_linear(toks, pos, varset) if toks[pos] == "-" else _single(toks, pos, varset)


def _single(toks, pos, varset):
    require(toks[pos] in varset, "expected variable in %r" % toks)
    c = {v: 0 for v in varset}
    c[toks[pos]] = 1
    return c, pos + 1


def parse_product(rhs):
    toks = tokenize(rhs)
    u, pos = parse_factor(toks, 0, A_VARS)
    require(pos < len(toks) and toks[pos] == "*", "expected '*' in %r" % toks)
    v, pos = parse_factor(toks, pos + 1, B_VARS)
    require(pos == len(toks), "trailing tokens in %r" % toks)
    return [u[x] for x in A_VARS], [v[x] for x in B_VARS]


def parse_decoder(rhs):
    toks = tokenize(rhs)
    w = [0] * 7
    pos, sign = 0, 1
    if toks and toks[0] == "-":
        sign, pos = -1, 1
    while True:
        require(pos < len(toks) and re.fullmatch(r"m[1-7]", toks[pos] or ""), "bad decoder %r" % toks)
        w[int(toks[pos][1]) - 1] += sign
        pos += 1
        if pos == len(toks):
            break
        require(toks[pos] in ("+", "-"), "bad decoder op %r" % toks)
        sign = 1 if toks[pos] == "+" else -1
        pos += 1
    return w


def target(i, j):
    """Coefficient matrix T[a_idx][b_idx] of C_ij = sum_k a_ik b_kj (indices 1-based)."""
    t = [[0] * 4 for _ in range(4)]
    for k in (1, 2):
        t[A_VARS.index("a%d%d" % (i, k))][B_VARS.index("b%d%d" % (k, j))] = 1
    return t


def combine(U, V, w, idx=None):
    idx = range(len(U)) if idx is None else idx
    t = [[0] * 4 for _ in range(4)]
    for r, wr in zip(idx, w):
        if wr:
            for p in range(4):
                for q in range(4):
                    t[p][q] += wr * U[r][p] * V[r][q]
    return t


def decoders(U, V, tgt, idx=None):
    idx = list(range(len(U))) if idx is None else idx
    return [list(w) for w in itertools.product((-1, 0, 1), repeat=len(idx))
            if combine(U, V, w, idx) == tgt]


def main():
    require(len(sys.argv) in (2, 3), "usage: verify_matmul9_decomp.py <check.py path> [out.json]")
    with open(sys.argv[1], encoding="utf-8") as fh:
        text = fh.read()
    prods, dec_c11 = {}, None
    for line in text.splitlines():
        line = line.split("#", 1)[0].rstrip()
        m = re.fullmatch(r"(m[1-9])\s*=\s*(.+)", line)
        if m:
            require(m.group(1) not in prods, "duplicate product %s" % m.group(1))
            prods[m.group(1)] = parse_product(m.group(2))
            continue
        m = re.fullmatch(r"c11\s*=\s*(.+)", line)
        if m:
            require(dec_c11 is None, "duplicate c11 decoder")
            dec_c11 = parse_decoder(m.group(1))
    report = {"source": sys.argv[1], "checks": {}}
    require(sorted(prods) == ["m%d" % r for r in range(1, 8)], "expected m1..m7, got %s" % sorted(prods))
    U = [prods["m%d" % r][0] for r in range(1, 8)]
    V = [prods["m%d" % r][1] for r in range(1, 8)]
    report["parsed_U_rows_a11_a12_a21_a22"] = U
    report["parsed_V_rows_b11_b12_b21_b22"] = V
    report["checks"]["seven_products_parsed"] = True

    require(dec_c11 is not None, "no c11 decoder in source")
    require(combine(U, V, dec_c11) == target(1, 1), "repo c11 decoder does NOT reproduce C11")
    report["repo_c11_decoder"] = dec_c11
    report["checks"]["repo_c11_decoder_exact"] = True

    all_dec = {}
    for (i, j) in ((1, 1), (1, 2), (2, 1), (2, 2)):
        ds = decoders(U, V, target(i, j))
        require(len(ds) >= 1, "no {-1,0,1} decoder for C%d%d" % (i, j))
        all_dec["C%d%d" % (i, j)] = ds
    report["recovered_decoders_{-1,0,1}"] = all_dec
    report["checks"]["full_222_identity_rank7_exact_over_Z"] = True
    report["note"] = ("repo file supplies a decoder only for C11; C12/C21/C22 decoders were "
                      "recovered here by exhaustive search, so the full <2,2,2> rank-7 identity "
                      "is established by this checker, not by the repo's own test")

    # negative control 1: single sign flips in any factor coefficient break the identity
    flips_total, flips_broken = 0, 0
    for which in ("U", "V"):
        M = U if which == "U" else V
        for r in range(7):
            for p in range(4):
                # flipping the only entry of a single-variable factor just negates m_r,
                # which the decoder absorbs (equivalent mutant) -> skip those
                if M[r][p] == 0 or sum(1 for x in M[r] if x) < 2:
                    continue
                flips_total += 1
                M2 = [row[:] for row in M]
                M2[r][p] = -M2[r][p]
                UU, VV = (M2, V) if which == "U" else (U, M2)
                ok = all(decoders(UU, VV, target(i, j)) for (i, j) in ((1, 1), (1, 2), (2, 1), (2, 2)))
                flips_broken += (not ok)
    require(flips_total > 0 and flips_broken == flips_total,
            "sign-flip mutants survived: %d/%d broken" % (flips_broken, flips_total))
    report["checks"]["sign_flip_mutants_killed"] = "%d/%d" % (flips_broken, flips_total)

    # negative control 2: no 6-subset admits {-1,0,1} decoders for all four outputs
    surv = 0
    for drop in range(7):
        idx = [r for r in range(7) if r != drop]
        if all(decoders(U, V, target(i, j), idx) for (i, j) in ((1, 1), (1, 2), (2, 1), (2, 2))):
            surv += 1
    require(surv == 0, "a 6-product subset still decodes all outputs (unexpected)")
    report["checks"]["six_subsets_fail_{-1,0,1}_decoding"] = "7/7"

    # 5. concrete integer facts asserted in the repo's Lean (our own constants)
    facts = {
        "7^1000 < 2^2808": 7 ** 1000 < 2 ** 2808,
        "143640^5 < 70^14": 143640 ** 5 < 70 ** 14,
        "81^9 < 19684^4": 81 ** 9 < 19684 ** 4,
        "19684^1000 < 81^2251": 19684 ** 1000 < 81 ** 2251,
        "80^749 < 27^1000": 80 ** 749 < 27 ** 1000,
        "19683^4 == 81^9": 19683 ** 4 == 81 ** 9,
        "3*81^2 == 19683": 3 * 81 ** 2 == 19683,
        "control: 7^1000 < 2^2807 is FALSE": not (7 ** 1000 < 2 ** 2807),
    }
    for k, v in facts.items():
        require(v, "integer fact failed: " + k)
    report["checks"]["integer_facts"] = {k: bool(v) for k, v in facts.items()}

    report["status"] = "PASS"
    out = json.dumps(report, indent=1)
    if len(sys.argv) == 3:
        with open(sys.argv[2], "w", encoding="utf-8") as fh:
            fh.write(out + "\n")
    print(out)


if __name__ == "__main__":
    try:
        main()
    except CheckError as e:
        print(json.dumps({"status": "FAIL", "error": str(e)}))
        sys.exit(1)
