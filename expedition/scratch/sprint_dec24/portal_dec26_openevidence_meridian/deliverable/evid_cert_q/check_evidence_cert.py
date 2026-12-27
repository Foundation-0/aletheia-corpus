#!/usr/bin/env python3
"""Independent fail-closed checker for EvidCert-Q certificates.

Shares no code with the binder. The numerical route differs on purpose:
log(1/p) is found by Newton steps certified with exponential series, and E(p) is
the all-positive series sum_k u^k/(k+2)!, not the quotient the binder uses.

Trust root: the registered bundle, pinned by --bundle-sha256.
ACCEPT means: the certificate is the correct derivation from that bundle.
It does not mean that the source is true, relevant, or honestly registered.

Exit codes: ACCEPT 0, MATH_REJECT 10, SCHEMA_REJECT 11,
SCOPE_OMISSION_REJECT 12, EXEC_ERROR 20.
"""
import argparse
import hashlib
import html
import json
import re
import sys
from fractions import Fraction as Q

EXIT = {"ACCEPT": 0, "MATH_REJECT": 10, "SCHEMA_REJECT": 11, "SCOPE_OMISSION_REJECT": 12, "EXEC_ERROR": 20}
MAX_BYTES = 8_000_000
RATIONAL = re.compile(r"(?:0|[1-9][0-9]{0,3999})(?:/[1-9][0-9]{0,3999})?")
HEX64 = re.compile(r"[0-9a-f]{64}")
WIDTH = Q(1, 2 ** 40)       # widest relative enclosure that is still informative


class Verdict(Exception):
    def __init__(self, status, code, where=""):
        super().__init__(status, code, where)
        self.status, self.code, self.where = status, code, where


def schema(ok, code, where=""):
    if not ok:
        raise Verdict("SCHEMA_REJECT", code, where)


def scope(ok, code, where=""):
    if not ok:
        raise Verdict("SCOPE_OMISSION_REJECT", code, where)


def maths(ok, code, where=""):
    if not ok:
        raise Verdict("MATH_REJECT", code, where)


# ---------- strict JSON ----------

def _pairs(items):
    out = dict(items)
    if len(out) != len(items):
        raise Verdict("SCHEMA_REJECT", "DUPLICATE_KEY")
    return out


def _no_float(token):
    raise Verdict("SCHEMA_REJECT", "FLOAT_TOKEN", token[:40])


def json_integer(token):
    schema(len(token) <= 20, "INTEGER_LIMIT")
    return int(token)


def strict_load(raw):
    if len(raw) > MAX_BYTES:
        raise Verdict("SCHEMA_REJECT", "TOO_LARGE")
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=_pairs,
                          parse_int=json_integer, parse_float=_no_float, parse_constant=_no_float)
    except (ValueError, RecursionError):
        raise Verdict("SCHEMA_REJECT", "NOT_JSON") from None


def record(x, fields, where):
    schema(isinstance(x, dict), "NOT_AN_OBJECT", where)
    schema(set(x) == set(fields), "FIELD_SET", where)
    for name, test in fields.items():
        schema(test(x[name]), "FIELD_TYPE", f"{where}.{name}")


def is_str(x):
    return isinstance(x, str)


def is_int(x):
    return type(x) is int and x >= 0


def is_hash(x):
    return isinstance(x, str) and HEX64.fullmatch(x) is not None


def is_rat(x):
    if not isinstance(x, str) or RATIONAL.fullmatch(x) is None:
        return False
    v = Q(x)
    return x == (str(v.numerator) if v.denominator == 1 else f"{v.numerator}/{v.denominator}")


def is_rat_or_null(x):
    return x is None or is_rat(x)


def is_list(x):
    return isinstance(x, list)


def is_strs(x):
    return isinstance(x, list) and all(isinstance(s, str) for s in x)


def is_span(x):
    return isinstance(x, list) and len(x) == 2 and all(is_int(v) for v in x)


def check_registration(bundle):
    """Authenticate bytes separately. A matching digest alone cannot make malformed counts valid."""
    def label(x):
        return is_str(x) and re.fullmatch(r"[A-Za-z0-9_.-]{1,128}", x) is not None

    def rows(x):
        return is_list(x) and 1 <= len(x) <= 1024

    def pair(x):
        return is_span(x) and x[0] <= x[1]

    def index(items, fields, path):
        by_id = {}
        for item in items:
            record(item, {"id": label, **fields}, path)
            schema(item["id"] not in by_id, "DUPLICATE_ID", path)
            by_id[item["id"]] = item
        return by_id

    record(bundle, {"schema": is_str, "alpha": is_rat, "min_support": is_int,
                    "documents": rows, "studies": rows, "hypotheses": rows}, "bundle")
    schema(bundle["schema"] == "evidcertq.bundle/1", "UNKNOWN_SCHEMA")
    schema(0 < Q(bundle["alpha"]) < 1 and bundle["min_support"] > 0, "PARAMETERS")
    docs = index(bundle["documents"], {"text": is_str}, "document")
    for doc in docs.values():
        schema(not re.search(r"[\ud800-\udfff]", doc["text"]), "INVALID_UNICODE")
    studies = index(bundle["studies"], {"universe": is_int, "subgroups": rows}, "study")
    groups = {}
    for key, study in studies.items():
        g = index(study["subgroups"], {"treated": pair, "control": pair}, "subgroup")
        schema("ALL" not in g, "RESERVED_ID")
        schema(study["universe"] == sum(r["treated"][1] + r["control"][1] for r in g.values()), "TOTAL")
        groups[key] = g
    claims = index(bundle["hypotheses"], {"study": label, "document": label,
                                          "span": is_span, "looks": rows}, "hypothesis")
    for h in claims.values():
        schema(h["study"] in studies and h["document"] in docs, "UNKNOWN_REFERENCE")
        start, end = h["span"]
        schema(start < end <= len(docs[h["document"]]["text"]), "SPAN_RANGE")
        seen = set()
        for look in h["looks"]:
            schema(isinstance(look, dict) and look.get("kind") in ("fisher_greater", "permutation_rank"), "LOOK_KIND")
            fields = {"id": label, "kind": is_str, "weight": is_rat, "subgroup": label}
            if look["kind"] == "permutation_rank":
                fields.update(draws=is_int, exceed=is_int)
            record(look, fields, "look")
            schema(look["id"] not in seen, "DUPLICATE_ID", "look")
            seen.add(look["id"])
            group = look["subgroup"]
            schema(group == "ALL" or group in groups[h["study"]], "UNKNOWN_GROUP")
            if "draws" in look:
                schema(look["draws"] > 0 and look["exceed"] <= look["draws"], "RANK_RANGE")
            else:
                g = groups[h["study"]].get(group)
                n = g["control"][1] + g["treated"][1] if g else studies[h["study"]]["universe"]
                schema(n <= 12000, "FISHER_LIMIT")
        schema(sum(Q(row["weight"]) for row in h["looks"]) == 1, "REGISTERED_WEIGHTS")


def check_shape(c):
    record(c, {"schema": is_str, "bundle_sha256": is_hash, "alpha": is_rat, "rule": is_str,
               "universes": is_list, "assertions": is_list, "e_bh": lambda x: isinstance(x, dict),
               "body_sha256": is_hash}, "certificate")
    schema(c["schema"] == "evidcertq.certificate/1", "UNKNOWN_SCHEMA")
    schema(c["rule"] == "weighted-mean-e/markov/e-BH", "UNKNOWN_RULE")
    for i, u in enumerate(c["universes"]):
        record(u, {"study": is_str, "universe": is_int, "subgroups": is_list}, f"universes[{i}]")
        for g in u["subgroups"]:
            record(g, {"id": is_str, "n": is_int, "estimable": lambda x: type(x) is bool}, f"universes[{i}].subgroup")
    for i, a in enumerate(c["assertions"]):
        record(a, {"hypothesis": is_str, "study": is_str, "document": is_str, "document_sha256": is_hash,
                   "span": is_span, "span_sha256": is_hash, "display_text": is_str, "looks": is_list,
                   "e_lower": is_rat, "e_upper": is_rat, "p_any_dependence": is_rat, "abstain": is_strs,
                   "status": is_str, "markup": is_str}, f"assertions[{i}]")
        for l in a["looks"]:
            record(l, {"id": is_str, "subgroup": is_str, "weight": is_rat, "p": is_rat_or_null,
                       "e_lower": is_rat_or_null, "e_upper": is_rat_or_null}, f"assertions[{i}].look")
    record(c["e_bh"], {"family_size": is_int, "rejections": is_int, "rejected": is_strs, "abstained": is_strs}, "e_bh")


# ---------- independent numerics ----------

GRID = 1 << 240


def _down(x):
    return Q(x.numerator * GRID // x.denominator, GRID)


def _up(x):
    return -_down(-x)


def exp_range(u):
    """Bounds on exp(u), u >= 0: halve until u <= 1/2, Taylor with remainder, square back."""
    halvings = 0
    while u > Q(1, 2):
        u /= 2
        halvings += 1
    term, total, k = Q(1), Q(0), 0
    while term * GRID > 1:
        total += term
        k += 1
        term = _up(term * u / k)
    # terms were rounded up, by at most k grid units accumulated per term
    hi = _up(total + 2 * term)
    lo = _down(total - Q(k * k + k, GRID))
    for _ in range(halvings):
        lo, hi = _down(lo * lo), _up(hi * hi)
    return lo, hi


def log_range(x):
    """Bounds on log(x), x >= 1. Newton proposes, exp_range certifies."""
    if x == 1:
        return Q(0), Q(0)
    left, right = 0, x.numerator.bit_length() - x.denominator.bit_length() + 2
    while right - left > 1:
        mid = (left + right) // 2
        if exp_range(Q(mid))[1] <= x:
            left = mid
        else:
            right = mid
    u = Q(left)
    for _ in range(9):
        u = max(Q(0), _down(u + x / exp_range(u)[1] - 1))
    slack = Q(1, 2 ** 150)
    lo, hi = max(Q(0), u - slack), u + slack
    if exp_range(lo)[1] > x or exp_range(hi)[0] < x:
        raise ArithmeticError("logarithm could not be certified")
    return lo, hi


def e_series(u, upward):
    """sum_{k>=0} u^k/(k+2)! rounded in one direction."""
    rnd = _up if upward else _down
    term, total, k = Q(1, 2), Q(0), 0
    while k < 2 * u + 4 or term * GRID > 4:
        total += term
        k += 1
        term = rnd(term * u / (k + 2))
    return total + 2 * term if upward else total


def e_range(p):
    lo, hi = log_range(1 / p)
    return e_series(lo, False), e_series(hi, True)


def hypergeometric_tail(a, n_t, c, n_c):
    """P(X >= a) by the ratio recurrence over the full support."""
    drawn = a + c
    first, last = max(0, drawn - n_c), min(drawn, n_t)
    weight, total, tail = Q(1), Q(0), Q(0)
    for x in range(first, last + 1):
        total += weight
        if x >= a:
            tail += weight
        weight *= Q((n_t - x) * (drawn - x), (x + 1) * (n_c - drawn + x + 1))
    return tail / total


# ---------- replay from the pinned bundle ----------

def replay_look(look, study, floor):
    members = study["subgroups"] if look["subgroup"] == "ALL" else \
        [g for g in study["subgroups"] if g["id"] == look["subgroup"]]
    if not members:
        raise KeyError("bundle look without subgroup")
    t = [sum(col) for col in zip(*(g["treated"] for g in members))]
    c = [sum(col) for col in zip(*(g["control"] for g in members))]
    if t[1] + c[1] < floor:
        return "SUPPORT_BELOW_MINIMUM"
    if look["kind"] == "permutation_rank":
        return Q(1 + look["exceed"], 1 + look["draws"])
    if look["kind"] != "fisher_greater":
        raise KeyError("bundle look kind")
    if 0 in (t[1], c[1]):
        return "EMPTY_ARM"
    if t[0] + c[0] in (0, t[1] + c[1]):
        return "DEGENERATE_MARGIN"
    return hypergeometric_tail(t[0], t[1], c[0], c[1])


def ceiling_decimal(x):
    n = x * 1_000_000
    n = n.numerator // n.denominator + (n.denominator != 1)
    s = str(n).rjust(7, "0")
    return s[:-6] + "." + s[-6:]


def verify(cert, bundle, bundle_sha):
    check_registration(bundle)
    check_shape(cert)
    scope(cert["bundle_sha256"] == bundle_sha, "BUNDLE_HASH")
    alpha = Q(bundle["alpha"])
    scope(Q(cert["alpha"]) == alpha, "ALPHA_NOT_REGISTERED")

    # Scope: universes, denominators, family, spans and looks must equal the registration.
    scope([u["study"] for u in cert["universes"]] == [s["id"] for s in bundle["studies"]], "STUDY_SET")
    for u, s in zip(cert["universes"], bundle["studies"]):
        want = [(g["id"], g["treated"][1] + g["control"][1]) for g in s["subgroups"]]
        have = [(g["id"], g["n"]) for g in u["subgroups"]]
        scope({g for g, _ in want} == {g for g, _ in have} and len(want) == len(have), "SUBGROUP_OMITTED", s["id"])
        scope(have == want, "SUBGROUP_DENOMINATOR", s["id"])
        scope(u["universe"] == s["universe"] == sum(n for _, n in want), "UNIVERSE_TOTAL", s["id"])
        scope([g["estimable"] for g in u["subgroups"]] == [n >= bundle["min_support"] for _, n in want],
              "ESTIMABILITY_FLAG", s["id"])
    scope([a["hypothesis"] for a in cert["assertions"]] == [h["id"] for h in bundle["hypotheses"]], "HYPOTHESIS_FAMILY")
    texts = {d["id"]: d["text"] for d in bundle["documents"]}
    studies = {s["id"]: s for s in bundle["studies"]}
    for a, h in zip(cert["assertions"], bundle["hypotheses"]):
        name = h["id"]
        scope((a["study"], a["document"], a["span"]) == (h["study"], h["document"], h["span"]), "SPAN_LOCATION", name)
        text = texts[h["document"]]
        words = text[h["span"][0]:h["span"][1]]
        if not words:
            raise KeyError("bundle span is empty")
        scope(a["document_sha256"] == hashlib.sha256(text.encode()).hexdigest(), "DOCUMENT_HASH", name)
        scope(a["span_sha256"] == hashlib.sha256(words.encode()).hexdigest(), "SPAN_HASH", name)
        scope(a["display_text"] == words, "DISPLAY_TEXT", name)
        scope([(l["id"], l["subgroup"]) for l in a["looks"]] == [(l["id"], l["subgroup"]) for l in h["looks"]],
              "LOOK_NOT_PRESPECIFIED", name)

    # Mathematics.
    evidence = {}
    abstained = []
    for a, h in zip(cert["assertions"], bundle["hypotheses"]):
        name = h["id"]
        maths(sum(Q(l["weight"]) for l in a["looks"]) == 1, "WEIGHT_SUM", name)
        maths([Q(l["weight"]) for l in a["looks"]] == [Q(l["weight"]) for l in h["looks"]], "WEIGHT_CHANGED", name)
        reasons, lower, upper = [], Q(0), Q(0)
        for l, reg in zip(a["looks"], h["looks"]):
            at = f"{name}.{l['id']}"
            p = replay_look(reg, studies[h["study"]], bundle["min_support"])
            if isinstance(p, str):
                reasons.append(f"{l['id']}:{p}")
                maths(l["p"] is None and l["e_lower"] is None and l["e_upper"] is None, "UNSUPPORTED_LOOK_FILLED", at)
                continue
            maths(None not in (l["p"], l["e_lower"], l["e_upper"]), "SUPPORTED_LOOK_BLANKED", at)
            maths(Q(l["p"]) == p, "P_VALUE", at)
            lo, hi = Q(l["e_lower"]), Q(l["e_upper"])
            true_lo, true_hi = e_range(p)
            maths(lo <= true_lo and true_hi <= hi, "E_NOT_ENCLOSED", at)
            maths(hi - lo <= WIDTH * hi, "E_ENCLOSURE_VACUOUS", at)
            lower += Q(l["weight"]) * lo
            upper += Q(l["weight"]) * hi
        if reasons:
            lower = upper = Q(0)
            abstained.append(name)
        maths(a["abstain"] == reasons, "ABSTENTION", name)
        maths((Q(a["e_lower"]), Q(a["e_upper"])) == (lower, upper), "COMBINED_E", name)
        maths(Q(a["p_any_dependence"]) == (1 if lower <= 1 else 1 / lower), "P_IS_NOT_MARKOV_BOUND", name)
        evidence[name] = lower

    size = len(evidence)
    maths(cert["e_bh"]["family_size"] == size, "FAMILY_SIZE")
    # k hypotheses are rejected iff at least k of them reach size/(k alpha).
    k = max([0] + [j for j in range(1, size + 1) if sum(v >= size / (j * alpha) for v in evidence.values()) >= j])
    chosen = sorted(n for n, v in evidence.items() if k and v >= size / (k * alpha))
    maths(cert["e_bh"]["rejections"] == k == len(chosen), "E_BH_COUNT")
    maths(cert["e_bh"]["rejected"] == chosen, "E_BH_SET")
    maths(cert["e_bh"]["abstained"] == sorted(abstained), "E_BH_ABSTAINED")

    # Presentation must be the deterministic image of the certified state.
    for a, u in ((a, next(u for u in cert["universes"] if u["study"] == a["study"])) for a in cert["assertions"]):
        name = a["hypothesis"]
        state = "ABSTAIN" if name in abstained else "CERTIFIED" if name in chosen else "NOT_CERTIFIED"
        maths(a["status"] == state, "STATUS", name)
        shown = html.escape(a["display_text"], quote=True).replace("&#x27;", "'")
        if state == "CERTIFIED":
            thin = [f"{g['id']} n={g['n']}" for g in u["subgroups"] if not g["estimable"]]
            looked = [l["subgroup"] for l in a["looks"] if Q(l["weight"]) > 0]
            inside = {g["id"]: g["n"] for g in u["subgroups"] if g["id"] in looked or "ALL" in looked}
            label = "e-BH at {}, any-dependence p <= {}, analysed n={} of {} ({}), too small alone: {}".format(
                cert["alpha"], ceiling_decimal(Q(a["p_any_dependence"])), sum(inside.values()), u["universe"],
                "all subgroups" if len(inside) == len(u["subgroups"]) else ", ".join(inside), ", ".join(thin) or "none")
            shown = '<verified-text id="{}" label="{}">{}</verified-text>'.format(
                *(html.escape(s, quote=True).replace("&#x27;", "'") for s in (name, label)), shown)
        maths(a["markup"] == shown, "MARKUP", name)

    body = {key: v for key, v in cert.items() if key != "body_sha256"}
    packed = json.dumps(body, sort_keys=True, separators=(",", ":")).encode()
    maths(cert["body_sha256"] == hashlib.sha256(packed).hexdigest(), "BODY_HASH")
    return {"family": size, "certified": chosen, "abstained": sorted(abstained)}


def run(cert_path, bundle_path, pin):
    try:
        with open(bundle_path, "rb") as f:
            raw_bundle = f.read(MAX_BYTES + 1)
        with open(cert_path, "rb") as f:
            raw_cert = f.read(MAX_BYTES + 1)
    except OSError as err:
        return {"status": "EXEC_ERROR", "code": "UNREADABLE", "where": type(err).__name__}
    if len(raw_bundle) > MAX_BYTES:
        return {"status": "SCHEMA_REJECT", "code": "TOO_LARGE", "where": "bundle"}
    digest = hashlib.sha256(raw_bundle).hexdigest()
    if digest != pin:
        return {"status": "SCOPE_OMISSION_REJECT", "code": "BUNDLE_PIN", "where": ""}
    try:
        bundle = strict_load(raw_bundle)
        return {"status": "ACCEPT", "code": "OK", "where": "", "summary": verify(strict_load(raw_cert), bundle, digest)}
    except Verdict as v:
        return {"status": v.status, "code": v.code, "where": v.where}
    except Exception as err:                       # never convert a crash into a verdict
        return {"status": "EXEC_ERROR", "code": type(err).__name__, "where": str(err)[:120]}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--cert", required=True)
    ap.add_argument("--bundle", required=True)
    ap.add_argument("--bundle-sha256", required=True)
    args = ap.parse_args(argv)
    out = run(args.cert, args.bundle, args.bundle_sha256)
    print(json.dumps(out, sort_keys=True))
    return EXIT[out["status"]]


if __name__ == "__main__":
    sys.exit(main())
