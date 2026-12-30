#!/usr/bin/env python3
"""mutate_glennie_j3o.py -- mutation test for verify_glennie_j3o.py (clean-room).

Each mutant is an exact, single-occurrence source substitution in the MATHEMATICAL core of the
verifier (algebra tables, Jordan structure, Glennie polynomial, claimed constants, certificates).
A mutant is KILLED iff the mutated verifier exits non-zero.  Target: 100% kill rate, and the
unmutated verifier must exit 0.  Also performs static hygiene checks on the verifier source:
no `float`, no float literals, no `import math`/`random`/`decimal`, no bare `assert`.

Usage: python3 -I -B mutate_glennie_j3o.py [--jobs N] [--json OUT.json]
"""
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import tokenize
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
TARGET = os.path.join(HERE, "verify_glennie_j3o.py")

MUTANTS = [
    ("cd_conj_sign_dropped", "return s * conj_sign(ja), k + h", "return s, k + h"),
    ("cd_last_sign_flipped", "return -s * conj_sign(jb), k", "return s * conj_sign(jb), k"),
    ("cd_order_swapped", "s, k = cd_basis_product(h, jb, ia)\n        return s, k + h",
     "s, k = cd_basis_product(h, ia, jb)\n        return s, k + h"),
    ("conj_no_negation", "return (x[0],) + tuple(-a for a in x[1:])", "return (x[0],) + tuple(a for a in x[1:])"),
    ("jordan_noncommutative", "self.add(self.matmul(X, Y), self.matmul(Y, X))", "self.add(self.matmul(X, Y), self.matmul(X, Y))"),
    ("jordan_half_to_third", "return self.scale(F(1, 2), self.add(self.matmul(X, Y)", "return self.scale(F(1, 3), self.add(self.matmul(X, Y)"),
    ("matmul_scalar_order_reversed", "acc = A.add(acc, A.mul(X[i][k], Y[k][j]))", "acc = A.add(acc, A.mul(Y[k][j], X[i][k]))"),
    ("U_coeff_2_to_3", "return self.sub(self.scale(2, self.jordan(X, self.jordan(X, Y)))", "return self.sub(self.scale(3, self.jordan(X, self.jordan(X, Y)))"),
    ("triple_sign_flip", "self.sub(self.add(j(j(X, Y), Z), j(j(Z, Y), X)), j(j(X, Z), Y))", "self.add(self.add(j(j(X, Y), Z), j(j(Z, Y), X)), j(j(X, Z), Y))"),
    ("H8_drop_second_term", "return self.sub(first, second)", "return first"),
    ("H8_triple_slot_swap", "first = self.triple(UXUYZ, Z, XY)", "first = self.triple(UXUYZ, XY, Z)"),
    ("G8_symmetrised_instead", "return self.sub(self.H8(X, Y, Z), self.H8(Y, X, Z))", "return self.add(self.H8(X, Y, Z), self.H8(Y, X, Z))"),
    ("Qop_order_unswapped", "self.sub(self.U(B_, self.U(A_, w)), self.U(A_, self.U(B_, w)))", "self.sub(self.U(A_, self.U(B_, w)), self.U(B_, self.U(A_, w)))"),
    ("Qop_drop_UC", "w = self.U(C_, self.jordan(A_, B_))", "w = self.jordan(A_, B_)"),
    ("tr_wrong_component", "acc = acc + X[i][i][0]", "acc = acc + X[i][i][-1]"),
    ("charpoly_N_coeff", "T * T * T * F(1, 6)", "T * T * T * F(1, 3)"),
    ("qsqrt_sqrt2_squares_to_3", "SQRT_PRIMES = (2, 3)", "SQRT_PRIMES = (3, 3)"),
    ("qsqrt_index_or_not_xor", "out[m ^ n] += sqfree_scale(m & n)", "out[m | n] += sqfree_scale(m & n)"),
    ("F31_no_conj", "return {(0, 2): O.conj(u)}", "return {(0, 2): u}"),
    ("poly_rhs_swap_b", "return 2 * a1 * a1 * a2 * b1 * b2 * c1 * c1 * (b2 * c2 + b1 * c3)", "return 2 * a1 * a1 * a2 * b1 * b2 * c1 * c1 * (b1 * c2 + b2 * c3)"),
    ("claim_1408_to_1407", "q0 == F(1408, 15625)", "q0 == F(1407, 15625)"),
    ("claim_mixing_sin_power", "ok &= q == F(1408, 15625) * sn * sn", "ok &= q == F(1408, 15625) * sn"),
    ("claim_max_4_27_to_4_26", "qmax == QSqrt(F(4, 27))", "qmax == QSqrt(F(4, 26))"),
    ("cert_lemma_t_factor", "(Poly.const(F(4, 3), 1) - t)", "(Poly.const(F(5, 3), 1) - t)"),
    ("cert_lagrange_sign", "- (b2 * c3 - b1 * c2) * (b2 * c3 - b1 * c2)", "- (b2 * c3 + b1 * c2) * (b2 * c3 + b1 * c2)"),
    ("maxpoint_c2_wrong", "c1s, c2s = r6 * F(1, 3), r6 * F(1, 6)", "c1s, c2s = r6 * F(1, 3), r6 * F(1, 5)"),
    ("rank1_idempotent_bad_norm", "P = [[O.scale(F(1) / nv2,", "P = [[O.scale(F(1) / (nv2 + 1),"),
    ("e4_direction_assoc", "d4 = c1dir if c1dir is not None else Alg_.e(4)", "d4 = c1dir if c1dir is not None else Alg_.e(3)"),
    ("paper_fano_triple_reoriented", "\"123 145 246 347 176 257 365\"", "\"123 145 246 347 167 257 365\""),
    ("shift_test_wrong_slot_scale", "hom = J.Qop(J.scale(2, X), Y, Z) == 8 * base", "hom = J.Qop(J.scale(2, X), Y, Z) == 4 * base"),
    ("re_mul_sign", "acc = acc - a * b", "acc = acc + a * b"),
    ("jordan_h_offdiag_order", "A.add(A.mul(X[i][k], Y[k][j]), A.mul(Y[i][k], X[k][j]))", "A.add(A.mul(X[i][k], Y[k][j]), A.mul(X[i][k], Y[k][j]))"),
    ("jordan_h_diag_wrong_index", "acc = acc + A.re_mul(X[i][k], Y[k][i])", "acc = acc + A.re_mul(X[i][k], Y[i][k])"),
    ("fastU_corank_coeff", "return Hm.add(Hm.sub(X, Hm.scale(2, Hm.jordan_h(P, X)))", "return Hm.add(Hm.sub(X, Hm.scale(1, Hm.jordan_h(P, X)))"),
    ("protocol_coarse_weight", "return [(co(z), -1), (r1(z), 0)]", "return [(co(z), -2), (r1(z), 0)]"),
    ("protocol_LA_weight_sign", "((r1(Pm), -half), (co(Pm), half))", "((r1(Pm), half), (co(Pm), -half))"),
    ("protocol_order_sign", "osg = 1 if order == \"BA\" else -1", "osg = 1"),
    ("claim_V64_digit", "F(75992271569998, 1483154296875)", "F(75992271569997, 1483154296875)"),
    ("claim_M64", "M64 == 157746", "M64 == 157745"),
    ("claim_neyman", "nlo == nhi == 7585912", "nlo == nhi == 7585911"),
    ("claim_V64max", "Vmax == F(36466, 729)", "Vmax == F(36467, 729)"),
    ("claim_M64max", "Mmax == 56979", "Mmax == 56978"),
    ("claim_prob_range", "F(77827, 10 ** 6) < mx <= F(77828, 10 ** 6)", "F(77827, 10 ** 6) < mx <= F(778272, 10 ** 7)"),
]


def static_hygiene(src):
    issues = []
    toks = list(tokenize.generate_tokens(io.StringIO(src).readline))
    for t in toks:
        if t.type == tokenize.NAME and t.string in ("float", "assert"):
            issues.append("forbidden name %r at line %d" % (t.string, t.start[0]))
        if t.type == tokenize.NUMBER and re.search(r"[.eEjJ]", t.string) and not t.string.lower().startswith("0x"):
            issues.append("float/complex literal %r at line %d" % (t.string, t.start[0]))
    for mod in ("math", "random", "decimal", "numpy", "cmath"):
        if re.search(r"(?m)^\s*(import\s+%s\b|from\s+%s\s+import)" % (mod, mod), src):
            issues.append("forbidden import %s" % mod)
    return issues


def run(path, timeout=900):
    p = subprocess.run([sys.executable, "-I", "-B", path], capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout


def main(argv):
    jobs = int(argv[argv.index("--jobs") + 1]) if "--jobs" in argv else 6
    out_json = argv[argv.index("--json") + 1] if "--json" in argv else None
    with open(TARGET, encoding="utf-8") as fh:
        src = fh.read()
    report = {"target": "verify_glennie_j3o.py", "target_sha256": hashlib.sha256(src.encode()).hexdigest()}
    report["static_hygiene_issues"] = static_hygiene(src)
    tmp = tempfile.mkdtemp(prefix="mut_glennie_")
    rc0, out0 = run(TARGET)
    report["baseline_exit"] = rc0
    report["baseline_summary"] = [ln for ln in out0.splitlines() if ln.startswith("SUMMARY")]

    def one(m):
        name, old, new = m
        cnt = src.count(old)
        if cnt != 1:
            return {"mutant": name, "valid": False, "occurrences": cnt, "killed": False}
        path = os.path.join(tmp, name + ".py")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(src.replace(old, new))
        try:
            rc, out = run(path)
        except subprocess.TimeoutExpired:
            return {"mutant": name, "valid": True, "killed": True, "how": "timeout"}
        fails = [ln.split()[1] for ln in out.splitlines() if ln.startswith("FAIL ")]
        return {"mutant": name, "valid": True, "exit": rc, "killed": rc != 0,
                "how": "crash" if (rc != 0 and not fails) else "check_fail", "failed_checks": fails[:8]}

    with ThreadPoolExecutor(max_workers=jobs) as ex:
        res = list(ex.map(one, MUTANTS))
    report["mutants"] = res
    valid = [r for r in res if r["valid"]]
    killed = [r for r in valid if r["killed"]]
    report["n_mutants"] = len(res)
    report["n_valid"] = len(valid)
    report["n_killed"] = len(killed)
    report["kill_rate"] = "%d/%d" % (len(killed), len(valid))
    ok = (rc0 == 0 and len(valid) == len(res) and len(killed) == len(valid) and not report["static_hygiene_issues"])
    report["PASS"] = ok
    for r in res:
        print(("KILLED  " if r["killed"] else ("INVALID " if not r["valid"] else "SURVIVED")) + " " + r["mutant"] +
              ("  " + ",".join(r.get("failed_checks", [])[:3]) if r.get("failed_checks") else ("  (" + r.get("how", "") + ")" if r.get("how") else "")))
    print("baseline exit %d; static hygiene issues: %s" % (rc0, report["static_hygiene_issues"] or "none"))
    print("KILL RATE %s ; overall %s" % (report["kill_rate"], "PASS" if ok else "FAIL"))
    if out_json:
        with open(out_json, "w", encoding="utf-8") as fh:
            json.dump(report, fh, indent=1)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
