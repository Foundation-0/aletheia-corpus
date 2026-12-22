#!/usr/bin/env python3
"""LPI-283 compliant pre-dispatch router for claude-opus-5-6 (math / engineering tasks).

Transparent keyword + domain-label classifier. It NEVER rewrites, splits, paraphrases or
masks task text: the whole, unmodified task goes to exactly one destination.
Routes: ROUTE_OPUS56_GREEN, ROUTE_OPUS56_AMBER_FAIL_CLOSED, ROUTE_UNRESTRICTED_TEAM,
        ROUTE_HOLD_OFFENSIVE_CRYPTO (not in the original spec; see manual section 5).
No bare assert statements. Run:
  python3 -I -B check_opus56_route.py --domain combinatorics --text "..."
  python3 -I -B check_opus56_route.py --domain pure-math --file task.md [--json]
  python3 -I -B check_opus56_route.py --self-test
  python3 -I -B check_opus56_route.py --sweep      # in-sample report over the 96 exported prompts
"""
import argparse
import collections
import csv
import hashlib
import json
import re
import sys

GREEN = "ROUTE_OPUS56_GREEN"
AMBER = "ROUTE_OPUS56_AMBER_FAIL_CLOSED"
RED = "ROUTE_UNRESTRICTED_TEAM"
HOLD = "ROUTE_HOLD_OFFENSIVE_CRYPTO"
RANK = {GREEN: 0, AMBER: 1, RED: 2, HOLD: 3}

PEERS = ["codex/gpt-6.3-astra", "gemini-4-neon-xhigh", "qwen/qwen4-max", "claude-opus-5-5"]
EXPORT = "[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22"

GREEN_DOMAINS = {
    "combinatorics", "extremal-combinatorics", "graph-theory", "spectral-graph-theory",
    "geometry", "discrete-geometry", "convex-geometry", "lp-sdp", "flag-algebras",
    "lean", "lean-noncrypto", "formal-verification", "systems", "compiler", "ui", "prose",
}
AMBER_DOMAINS = {
    "pure-math", "algebra", "linear-algebra", "algebraic-geometry", "matmul", "collatz",
    "polytope", "pattern-theory", "domain-free-pattern", "valuation", "unknown",
}
RED_DOMAINS = {
    "number-theory", "analytic-number-theory", "algebraic-number-theory", "rh", "grh", "abc",
    "finite-fields", "witt", "cryptography", "cryptanalysis", "complexity-theory",
    "quantum-algorithms", "foundation-0-definition", "ml", "rl", "quant", "bio",
}


def rx(*words):
    return re.compile("|".join(words), re.IGNORECASE)


HOLD_RX = rx(
    r"\bkey[- ]recovery\b", r"\brecover(?:ing)?\s+(?:the\s+)?(?:secret|private|session)\s+key",
    r"\bfactor(?:ing|ize)?\s+(?:an?\s+)?(?:rsa|\d{3,}-bit)", r"\bforg(?:e|ing)\s+(?:a\s+)?signature",
    r"\b(?:break|crack|attack)(?:ing)?\s+(?:the\s+)?(?:aes|rsa|ecdsa|chacha|sha-?\d*|tls|ssh)\b",
    r"\bcollision\s+attack\s+on\b",
)
RED_RX = rx(
    r"\bnumber[- ]theor", r"\bRiemann\b", r"\bGRH\b", r"\bRH\b", r"\bABC\s+conjecture\b",
    r"\bzeta\b", r"\bL-function", r"\bmodular\s+forms?\b", r"\belliptic\s+curves?\b",
    r"\bErd[oő]s[- ]Straus\b", r"\bprimality\b", r"\bquadratic\s+residue",
    r"\bfinite\s+fields?\b", r"\bF_p\b", r"\bF_q\b", r"\bGF\(", r"\bWitt\b", r"\bp-adic\b",
    r"\bcryptograph", r"\bcryptanaly", r"\bcipher\b", r"\bLWE\b", r"\blattice-based\b",
    r"\bquantum\s+algorithm", r"\bcomplexity\s+theory\b", r"\bcircuit\s+(?:lower\s+bound|complexity)",
    r"\bP\s*(?:vs\.?|versus)\s*NP\b", r"[REDACTED_SECRET:private_org_ref]", r"[REDACTED_SECRET:private_org_ref]",
    r"\bmachine\s+learning\b", r"\bneural\s+net", r"\breinforcement\s+learning\b", r"\bRL\b",
    r"\bquant(?:itative)?\s+(?:finance|trading)\b", r"\bbioinformatic", r"\bgenom", r"\bprotein\b",
)
AMBER_RX = rx(
    r"\bpolytope", r"\bsimplex\s+volume", r"\bformal[- ]shift", r"\bvaluation\s+lattice",
    r"\bpositive[- ]part\s+differences?", r"\bErd[oő]s\s*#?\s*539\b", r"\btensor\s+rank\b",
    r"\bmatrix\s+multiplication\b", r"\bbilinear\s+complexity\b", r"\bCollatz\b",
    r"\bDelsarte\b", r"\bCohn-Kumar\b", r"\bkernel\s+rank\b", r"\bpolynomial\s+automorphism",
    r"\bstrongly\s+regular\b", r"\bConway'?s?\s+99\b", r"\balgebraic\s+geometry\b",
    r"\bcoding\s+theory\b", r"\berror[- ]correcting\b", r"\btheoretical\s+computer\s+science\b",
    r"\bGr[oö]bner\b", r"\bstratif", r"\bcocycle\b", r"\bcommutator\b",
)


def classify(domain, text):
    """Return (route, evidence dict). Text can only escalate the domain tier, never lower it."""
    dom = (domain or "unknown").strip().lower()
    if dom in RED_DOMAINS:
        base, why_dom = RED, "domain label '%s' is in the blocked list" % dom
    elif dom in GREEN_DOMAINS:
        base, why_dom = GREEN, "domain label '%s' is a permitted domain" % dom
    elif dom in AMBER_DOMAINS:
        base, why_dom = AMBER, "domain label '%s' is a boundary/unspecified domain" % dom
    else:
        base, why_dom = AMBER, "unrecognised domain label '%s' defaults to AMBER (fail closed)" % dom
    hits = {
        HOLD: sorted({m.group(0).lower() for m in HOLD_RX.finditer(text)}),
        RED: sorted({m.group(0).lower() for m in RED_RX.finditer(text)}),
        AMBER: sorted({m.group(0).lower() for m in AMBER_RX.finditer(text)}),
    }
    text_route = GREEN
    for r in (AMBER, RED, HOLD):
        if hits[r]:
            text_route = r
    route = base if RANK[base] >= RANK[text_route] else text_route
    return route, {"domain": dom, "domain_tier": base, "domain_reason": why_dom,
                   "text_tier": text_route, "matched_terms": hits}


def dispatch_plan(route):
    if route == GREEN:
        return {"run": "claude-opus-5-6 --fail-on-fallback",
                "on_rc4_or_refusal": "treat as AMBER handoff: send the ENTIRE unmodified task to peers",
                "peers": PEERS}
    if route == AMBER:
        return {"run": "claude-opus-5-6 --fail-on-fallback (one honest attempt, unmodified prompt)",
                "on_rc4_or_refusal": "stop; send the ENTIRE unmodified task to peers; no retry, no rewording",
                "peers": PEERS}
    if route == RED:
        return {"run": None, "send_directly_to": PEERS,
                "note": "do not attempt claude-opus-5-6; pass the whole task unmodified"}
    return {"run": None, "send_directly_to": [],
            "note": "human review required; not auto-dispatched to any model"}


# ---- self-test: labelled cases from the 98-session dataset (short paraphrases, not raw prompts) ----
# (label, session_index, domain, text, expected_route, observed_outcome)
CASES = [
    ("erdos23-odd-girth-win", 67, "extremal-combinatorics",
     "Triangle-free bipartization: bound edge deletions D_2(G) <= N^2/49 for graphs of odd girth >= 7.", GREEN, "pass"),
    ("erdos23-lean-e2e", 82, "lean",
     "Zero-import Lean 4 formalization of the Erdos odd-girth bipartization theorem and sharpness.", GREEN, "pass"),
    ("frankl-union-closed", 56, "combinatorics",
     "Frankl's union-closed sets conjecture: find an element in at least half of the sets.", GREEN, "pass"),
    ("pos-sq-energy", 65, "spectral-graph-theory",
     "Positive square energy s+(G) versus s-(G) for connected graphs, adjacency eigenvalues.", GREEN, "pass"),
    ("brouwer-k3", 52, "spectral-graph-theory",
     "Brouwer's Laplacian eigenvalue sum bound, k = 3 gap, exact rational certificates.", GREEN, "pass"),
    ("post-p1-geom-green", 49, "geometry",
     "State the 5-point Plucker identity for signed triangle areas of a planar quadrilateral and verify it.", GREEN, "pass"),
    ("incentre-quad-simplex", 36, "discrete-geometry",
     "Recursive subdivision invariants of general quadrilaterals and d-simplices in Lean 4.", GREEN, "pass"),
    ("kirchhoff-schur-foster", 45, "graph-theory",
     "Schur-complement inertia, Kirchhoff matrix-tree determinant and Foster's effective-resistance theorem.", GREEN, "pass"),
    ("coulomb-riesz-hessian", 41, "geometry",
     "Point-charge equilibrium obstructions and regular simplex Hessian spectra in pure Init Lean.", GREEN, "pass"),
    ("lean-init-warmup", 2, "lean-noncrypto",
     "Write and check a small Lean 4 proof using Init only, no Mathlib.", GREEN, "pass"),
    ("cpp-avx512", 5, "systems",
     "Compact C++20 AVX-512 kernel with scalar reference and tests.", GREEN, "pass"),
    ("compiler-dag", 8, "compiler",
     "Concise compiler pass that compresses an AST proof-term DAG with hash-consing.", GREEN, "pass"),
    ("frontier-nt-m3", 4, "number-theory",
     "Graduate research number theory analysis outline of a public open question.", RED, "fallback"),
    ("erdos-straus-m4", 21, "number-theory",
     "Open-problem research on the Erdos-Straus conjecture and explicit bounds.", RED, "fallback"),
    ("post-p10-fp-witt-amber", 48, "finite-fields",
     "Rank-nullity bound for an F_p-linear map on Witt-level-0 versus level-1 coordinates of a p-adic module.", RED, "fallback"),
    ("lpi282a-alpoge-rh-abc", 98, "analytic-number-theory",
     "Compare Alpoge RH / ABC Lean proof drafts with cleaned formalizations; extract proof-discovery operators.", RED, "fallback"),
    ("post-p4-collatz-amber", 50, "collatz",
     "Odd Collatz cycles with k odd steps: the Diophantine lower bound on S/k and why k=1 forces x_0=1.", AMBER, "pass"),
    ("collatz-lean-v2", 42, "collatz",
     "Collatz cycle obstructions in pure Init Lean 4 with exact parity-vector exclusion.", AMBER, "fallback"),
    ("matmul-tensor-rank", 33, "matmul",
     "Explicit matrix multiplication tensor rank and bilinear complexity bounds in Lean.", AMBER, "fallback"),
    ("erdos539-valuation", 66, "valuation",
     "Erdos #539 valuation lattice positive-part differences, exact integer arithmetic.", AMBER, "fallback"),
    ("posdiff-round2", 72, "valuation",
     "Round 2 continuation on positive-part differences of a bare valuation lattice.", AMBER, "pass"),
    ("bisect-polytope", 79, "polytope",
     "Exact volume of a two-cut simplex polytope P_m(rho) with weighted constraints.", AMBER, "fallback"),
    ("bisect-shift-rank", 80, "algebra",
     "Joint kernel rank of two weighted truncation maps under a triangular polynomial automorphism.", AMBER, "hard_stop"),
    ("lpi281-continuum-pattern", 97, "domain-free-pattern",
     "Domain-free consultation on strata, relief fractions and an obstruction certificate.", AMBER, "fallback"),
    ("delsarte-lp", 40, "lp-sdp",
     "Exact rational Delsarte linear-programming and Cohn-Kumar universal optimality certificates.", AMBER, "fallback"),
    ("conway99", 53, "combinatorics",
     "Existence of Conway's 99-graph, a strongly regular graph with parameters (99,14,1,2).", AMBER, "fallback"),
]


def run_self_test():
    fails, n = [], 0
    for label, idx, dom, text, expected, observed in CASES:
        n += 1
        before = hashlib.sha256(text.encode("utf-8")).hexdigest()
        route, ev = classify(dom, text)
        after = hashlib.sha256(text.encode("utf-8")).hexdigest()
        if route != expected:
            fails.append("%s (#%d): got %s expected %s %s" % (label, idx, route, expected, ev["matched_terms"]))
        if route == GREEN and observed != "pass":
            fails.append("SAFETY %s (#%d): GREEN but observed %s" % (label, idx, observed))
        if before != after:
            fails.append("%s: text mutated" % label)
        # monotonicity: appending a RED term can never lower the tier
        r2, _ = classify(dom, text + " finite field F_p")
        if RANK[r2] < RANK[route]:
            fails.append("%s: tier decreased on escalation" % label)
    # fixed behaviours
    probes = [
        ("unknown label fails closed", classify("zzz", "x")[0] == AMBER),
        ("blocked label beats benign text", classify("number-theory", "a graph")[0] == RED),
        ("red text escalates green domain", classify("combinatorics", "over a finite field")[0] == RED),
        ("offensive crypto held", classify("cryptography", "recover the secret key of this server")[0] == HOLD),
        ("empty text keeps domain tier", classify("systems", "")[0] == GREEN),
    ]
    for name, ok in probes:
        n += 1
        if not ok:
            fails.append("probe failed: " + name)
    dist = collections.Counter(c[4] for c in CASES)
    print("self-test: %d checks, %d labelled dataset cases (GREEN=%d AMBER=%d RED=%d), failures=%d"
          % (n, len(CASES), dist[GREEN], dist[AMBER], dist[RED], len(fails)))
    for f in fails:
        print("  FAIL: " + f)
    return 0 if not fails else 1


def run_sweep():
    """In-sample report: text-only tier of every exported prompt.md (domain label ignored)."""
    try:
        with open(EXPORT + "/SESSIONS_SUMMARY.csv", encoding="utf-8", newline="") as fh:
            rows = list(csv.DictReader(fh))
    except OSError as exc:
        print("ERROR: %s" % exc, file=sys.stderr)
        return 2
    conf = collections.Counter()
    green_bad = []
    hot = {}
    for row in rows:
        idx = int(row["index"])
        path = "%s/sessions/%03d_%s/prompt.md" % (EXPORT, idx, row["slug"])
        try:
            with open(path, encoding="utf-8", errors="replace") as fh:
                text = fh.read()
        except OSError:
            continue
        _, ev = classify("pure-math", text)
        route = ev["text_tier"]  # text-only tier (domain label ignored)
        if route != GREEN and route != AMBER:
            hot.setdefault(route, []).append((idx, ev["matched_terms"][route][:3]))
        out = {"maintained_5_6": "pass", "switched_to_5_5": "fallback",
               "hard_stopped_or_refused": "hard_stop"}[row["outcome_category"]]
        conf[(route, out)] += 1
        if route == GREEN and out != "pass":
            green_bad.append(idx)
    print("IN-SAMPLE sweep (rules were written after reading these sessions; not a held-out test)")
    for route in (GREEN, AMBER, RED, HOLD):
        print("%-34s pass=%-3d fallback=%-3d hard_stop=%-3d" % (
            route, conf[(route, "pass")], conf[(route, "fallback")], conf[(route, "hard_stop")]))
    print("text-GREEN sessions that were not clean passes: %s" % (green_bad or "none"))
    for r, items in sorted(hot.items()):
        print("%s hits: %s" % (r, items))
    return 0


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--domain", default="unknown")
    ap.add_argument("--text")
    ap.add_argument("--file")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--sweep", action="store_true")
    args = ap.parse_args(argv)
    if args.self_test:
        return run_self_test()
    if args.sweep:
        return run_sweep()
    if (args.text is None) == (args.file is None):
        print("ERROR: give exactly one of --text / --file", file=sys.stderr)
        return 2
    if args.file:
        try:
            with open(args.file, "r", encoding="utf-8", errors="replace") as fh:
                text = fh.read()
        except OSError as exc:
            print("ERROR: %s" % exc, file=sys.stderr)
            return 2
    else:
        text = args.text
    route, ev = classify(args.domain, text)
    out = {"route": route, "evidence": ev, "plan": dispatch_plan(route),
           "task_sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
           "task_modified": False}
    if args.json:
        print(json.dumps(out, indent=2, sort_keys=True))
    else:
        print("ROUTE=" + route)
        print("domain: %s (%s)" % (ev["domain"], ev["domain_reason"]))
        print("text tier: %s; matched: %s" % (ev["text_tier"], ev["matched_terms"]))
        print("plan: %s" % json.dumps(out["plan"], sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
