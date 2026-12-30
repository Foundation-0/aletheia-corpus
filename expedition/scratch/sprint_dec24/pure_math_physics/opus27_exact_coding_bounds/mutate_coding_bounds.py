#!/usr/bin/env python3
"""Mutation suite for verify_coding_bounds.py (pure standard library).

Every certificate in certificates/ is attacked with a battery of semantic and
syntactic mutations; each mutant must be rejected by the verifier.  The
verifier source itself is also mutated (float literal, true division, assert,
foreign import) and the AST audit must reject each of those.

Usage:  python3 -I -B mutate_coding_bounds.py
"""
import copy
import importlib.util
import json
import os
import sys
import tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("verify_coding_bounds", os.path.join(HERE, "verify_coding_bounds.py"))
V = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(V)


def rat(s):
    return V.parse_rat(s, "mutator")


def r2s(x):
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


def relevant_entry(c):
    """(block, i, j) with i < j, Q_ij != 0 and a nonzero program coefficient at (i, j)."""
    prog = V.build(c["params"])
    for k in sorted(c["dual"]["blocks"]):
        Q = c["dual"]["blocks"][k]
        L, A = prog["blocks"][k]
        for i in range(L):
            for j in range(i + 1, L):
                if rat(Q[i][j]) != 0 and any(M[i][j] != 0 for M in A.values()):
                    return k, i, j
    return None


def largest_block(c):
    best = None
    for k in sorted(c["dual"]["blocks"]):
        Q = c["dual"]["blocks"][k]
        tr = sum(rat(Q[i][i]) for i in range(len(Q)))
        if best is None or tr > best[0]:
            best = (tr, k)
    return best[1]


def largest_mult(c):
    m = c["dual"]["multipliers"]
    return max(sorted(m), key=lambda k: rat(m[k]))


# --- mutation operators: each takes a dict and returns (json_text or None) -----------------
def m_tighten(eps):
    def f(c):
        c["claim"]["bound"] = r2s(rat(c["claim"]["bound"]) - eps)
        return c
    return f


def m_loosen(c):
    c["claim"]["bound"] = r2s(rat(c["claim"]["bound"]) + Fraction(1, 10 ** 9))
    return c


def m_int_minus(c):
    c["claim"]["integer_bound"] -= 1
    return c


def m_int_plus(c):
    c["claim"]["integer_bound"] += 1
    return c


def m_perturb_offdiag(c):
    e = relevant_entry(c)
    if e is None:
        return None
    k, i, j = e
    Q = c["dual"]["blocks"][k]
    v = rat(Q[i][j]) * Fraction(1000000001, 1000000000)
    Q[i][j] = r2s(v)
    Q[j][i] = r2s(v)
    return c


def m_flip_offdiag_sign(c):
    e = relevant_entry(c)
    if e is None:
        return None
    k, i, j = e
    Q = c["dual"]["blocks"][k]
    v = -rat(Q[i][j])
    Q[i][j] = r2s(v)
    Q[j][i] = r2s(v)
    return c


def m_asymmetric(c):
    e = relevant_entry(c)
    if e is None:
        return None
    k, i, j = e
    Q = c["dual"]["blocks"][k]
    Q[i][j] = r2s(rat(Q[i][j]) + Fraction(1, 10 ** 30))
    return c


def m_negative_diag(c):
    k = largest_block(c)
    Q = c["dual"]["blocks"][k]
    Q[0][0] = r2s(-abs(rat(Q[0][0])) - 1)
    return c


def m_corrupt_psd(c):
    # make the largest block indefinite while keeping it symmetric
    k = largest_block(c)
    Q = c["dual"]["blocks"][k]
    L = len(Q)
    if L < 2:
        Q[0][0] = r2s(Fraction(-1, 10 ** 40))
        return c
    big = abs(rat(Q[0][0])) + abs(rat(Q[1][1])) + 1
    Q[0][1] = r2s(big * 10)
    Q[1][0] = r2s(big * 10)
    return c


def m_drop_block(c):
    k = largest_block(c)
    del c["dual"]["blocks"][k]
    return c


def m_zero_blocks(c):
    for k, Q in c["dual"]["blocks"].items():
        for i in range(len(Q)):
            for j in range(len(Q)):
                Q[i][j] = "0"
    return c


def m_scale_dual(c):
    for k, Q in c["dual"]["blocks"].items():
        for i in range(len(Q)):
            for j in range(len(Q)):
                Q[i][j] = r2s(rat(Q[i][j]) * 2)
    for k in c["dual"]["multipliers"]:
        c["dual"]["multipliers"][k] = r2s(rat(c["dual"]["multipliers"][k]) * 2)
    return c


def m_drop_mult(c):
    del c["dual"]["multipliers"][largest_mult(c)]
    return c


def m_neg_mult(c):
    k = largest_mult(c)
    c["dual"]["multipliers"][k] = r2s(-rat(c["dual"]["multipliers"][k]))
    return c


def m_unknown_mult(c):
    c["dual"]["multipliers"]["bogus:constraint"] = "1"
    return c


def m_halve_mult(c):
    k = largest_mult(c)
    c["dual"]["multipliers"][k] = r2s(rat(c["dual"]["multipliers"][k]) * Fraction(1, 2))
    return c


def m_param_n(c):
    c["params"]["n"] += 1
    return c


def m_param_d_down(c):
    c["params"]["d"] -= 2 if c["family"] == "cw" else 1
    return c


def m_param_d_up(c):
    c["params"]["d"] += 2 if c["family"] == "cw" else 1
    return c


def m_param_w_or_q(c):
    if c["family"] == "cw":
        c["params"]["w"] -= 1
    else:
        c["params"]["q"] += 1
    return c


def m_family(c):
    c["family"] = "qary" if c["family"] == "cw" else "cw"
    return c


def m_tag_n1(c):
    c["tag"] = "N1-strict-improvement"
    return c


def m_prior_equal(c):
    # declaring the prior record equal to our bound must break fractional/negative tags,
    # and declaring it one lower must break tight/reproduction tags
    if c["tag"].startswith("N0-fractional") or c["tag"].startswith("N0-negative"):
        c["prior_upper_bound_int"] = c["claim"]["integer_bound"]
    else:
        c["prior_upper_bound_int"] = c["claim"]["integer_bound"] - 1
    return c


def m_drop_explicit(c):
    if "explicit_code" not in c:
        return None
    del c["explicit_code"]
    return c


def m_wrong_explicit(c):
    if "explicit_code" not in c:
        return None
    c["explicit_code"]["construction"] = "golay23_weight7" if c["explicit_code"]["construction"] != "golay23_weight7" else "paley12_weight6"
    return c


def m_type_int(c):
    k = largest_mult(c)
    c["dual"]["multipliers"][k] = 1
    return c


def m_bad_den(c):
    k = largest_block(c)
    c["dual"]["blocks"][k][0][0] = "1/0"
    return c


def m_decimal_string(c):
    k = largest_block(c)
    c["dual"]["blocks"][k][0][0] = "1.5"
    return c


def m_missing_claim(c):
    del c["claim"]
    return c


def m_row_short(c):
    k = largest_block(c)
    c["dual"]["blocks"][k][0] = c["dual"]["blocks"][k][0][:-1]
    return c


DICT_MUTATIONS = [
    ("tighten_1e-6", m_tighten(Fraction(1, 10 ** 6))),
    ("tighten_1e-12", m_tighten(Fraction(1, 10 ** 12))),
    ("loosen_1e-9", m_loosen),
    ("integer_bound_minus_1", m_int_minus),
    ("integer_bound_plus_1", m_int_plus),
    ("perturb_dual_offdiag_1e-9", m_perturb_offdiag),
    ("flip_sign_dual_offdiag", m_flip_offdiag_sign),
    ("asymmetric_dual_block", m_asymmetric),
    ("negative_dual_diagonal", m_negative_diag),
    ("indefinite_dual_block", m_corrupt_psd),
    ("drop_dual_block(orbit)", m_drop_block),
    ("zero_all_dual_blocks", m_zero_blocks),
    ("scale_dual_by_2", m_scale_dual),
    ("drop_largest_multiplier", m_drop_mult),
    ("negative_multiplier", m_neg_mult),
    ("unknown_multiplier_id", m_unknown_mult),
    ("halve_largest_multiplier", m_halve_mult),
    ("param_n_plus_1", m_param_n),
    ("param_d_weaker(distance violated)", m_param_d_down),
    ("param_d_stronger", m_param_d_up),
    ("param_w_or_q_changed", m_param_w_or_q),
    ("family_swapped", m_family),
    ("tag_inflated_to_N1", m_tag_n1),
    ("prior_record_inconsistent", m_prior_equal),
    ("drop_explicit_code", m_drop_explicit),
    ("wrong_explicit_code", m_wrong_explicit),
    ("rational_as_json_int", m_type_int),
    ("zero_denominator", m_bad_den),
    ("decimal_string", m_decimal_string),
    ("missing_claim", m_missing_claim),
    ("short_dual_row", m_row_short),
]


def run_one(tmpdir, name, text):
    path = os.path.join(tmpdir, "mutant.json")
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(text)
    try:
        V.verify_certificate(path)
    except V.VerificationError as e:
        return True, "VerificationError: " + str(e)[:70]
    except (ValueError, KeyError, TypeError, ZeroDivisionError, RecursionError, IndexError) as e:
        return True, type(e).__name__
    return False, "accepted"


def source_mutants(tmpdir):
    with open(os.path.join(HERE, "verify_coding_bounds.py"), encoding="utf-8") as fh:
        src = fh.read()
    anchor = "class VerificationError(Exception):"
    muts = {
        "src_float_literal": "_X = 0.5\n",
        "src_true_division": "_X = (3 / 2)\n",
        "src_assert": "assert True\n",
        "src_foreign_import": "import thirdpartymod\n",
        "src_float_call": "_X = float\n",
    }
    res = []
    for name, ins in muts.items():
        mutated = src.replace(anchor, ins + anchor, 1)
        p = os.path.join(tmpdir, "mut_src.py")
        with open(p, "w", encoding="utf-8") as fh:
            fh.write(mutated)
        probs = V.audit_source(p)
        res.append((name, bool(probs)))
    return res


def main():
    cdir = os.path.join(HERE, "certificates")
    files = sorted(f for f in os.listdir(cdir) if f.endswith(".json"))
    total = killed = 0
    lines = []
    survivors = []
    with tempfile.TemporaryDirectory() as tmpdir:
        for f in files:
            with open(os.path.join(cdir, f), encoding="utf-8") as fh:
                base = json.load(fh)
            text0 = json.dumps(base, indent=1, sort_keys=True)
            ok0, _ = run_one(tmpdir, "baseline", text0)
            if ok0:
                lines.append("BASELINE REJECTED for %s (suite invalid)" % f)
                survivors.append((f, "baseline"))
                continue
            nk = nt = 0
            for name, op in DICT_MUTATIONS:
                c = op(copy.deepcopy(base))
                if c is None:
                    continue
                k, why = run_one(tmpdir, name, json.dumps(c, indent=1, sort_keys=True))
                nt += 1
                nk += k
                if not k:
                    survivors.append((f, name))
            # JSON-level mutations
            c = copy.deepcopy(base)
            k1 = largest_mult(c)
            tf = json.dumps(c, indent=1, sort_keys=True).replace(
                '"%s": "%s"' % (k1, c["dual"]["multipliers"][k1]), '"%s": 0.25' % k1, 1)
            textmuts = [
                ("json_float_value", tf),
                ("json_nan", text0.replace('"integer_bound": ', '"integer_bound": NaN, "zz_extra": ', 1)),
                ("json_infinity", text0.replace('"integer_bound": ', '"integer_bound": Infinity, "zz_extra": ', 1)),
                ("json_truncated", text0[: len(text0) // 2]),
                ("json_not_object", "[" + text0 + "]"),
            ]
            for name, t in textmuts:
                k, why = run_one(tmpdir, name, t)
                nt += 1
                nk += k
                if not k:
                    survivors.append((f, name))
            total += nt
            killed += nk
            lines.append("%-24s mutants=%3d killed=%3d survivors=%d" % (f, nt, nk, nt - nk))
        sm = source_mutants(tmpdir)
        for name, k in sm:
            total += 1
            killed += int(k)
            if not k:
                survivors.append(("verify_coding_bounds.py", name))
        lines.append("%-24s mutants=%3d killed=%3d survivors=%d" % ("verifier-source-audit", len(sm), sum(int(k) for _, k in sm), sum(1 for _, k in sm if not k)))
    lines.append("MUTATION TOTAL: %d mutants, %d killed, %d survivors" % (total, killed, total - killed))
    for s in survivors:
        lines.append("SURVIVOR: %s %s" % s)
    print("\n".join(lines))
    return 0 if killed == total and not survivors else 1


if __name__ == "__main__":
    sys.exit(main())
