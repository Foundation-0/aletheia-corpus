"""API Instrument #1 -- Open-Math Conjecture Discovery & Proof-Search Cascade (Pilot 1).

Strictly non-chat, strictly H4 pure mathematics.  Stdlib only (urllib), runs
under `python3 -I -B`.  The API key is read in-memory from the chabi file and
is NEVER printed, logged, hashed or written anywhere; every artifact write is
passed through `guard()` which aborts if any key fragment would be persisted.

Subcommands (state in STATE.json, all artifacts in this directory):
  discover        GET /v1/models ($0) -> MODELS.json (Haiku/Sonnet/Opus tiers)
  smoke           one tiny synchronous Haiku call validating the Stage-1 schema
  stage1-submit   ONE Message Batch of 48 hypothesis prompts (Haiku tier)
  stage1-collect  poll + fetch -> STAGE1_BATCH_RESULTS.jsonl, ledger actuals
  stage2          $0 exact oracle -> STAGE2_ORACLE_VERDICTS.json
  stage3-submit   ONE frontier batch (<=8 requests: Opus + Sonnet)
  stage3-collect  poll + fetch + oracle re-verification -> STAGE3_OPUS_SYNTHESIS.json
  report          OPEN_MATH_PILOT1_REPORT.md + compact receipt
Spend circuit breaker: before ANY request/batch, actual spend + outstanding
reservations + worst-case cost of the new request must be <= --max-usd.
"""
import argparse
import hashlib
import json
import sys
import time
import urllib.error
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import oracle_filter as OF  # noqa: E402

API = "https://api.anthropic.com"
VERSION = "2023-06-01"
LEDGER = HERE / "SPEND_LEDGER.jsonl"
STATE = HERE / "STATE.json"
MODELS = HERE / "MODELS.json"
S1 = HERE / "STAGE1_BATCH_RESULTS.jsonl"
S2 = HERE / "STAGE2_ORACLE_VERDICTS.json"
S3RAW = HERE / "STAGE3_RAW_RESULTS.jsonl"
S3 = HERE / "STAGE3_OPUS_SYNTHESIS.json"
REPORT = HERE / "OPEN_MATH_PILOT1_REPORT.md"
RECEIPT = HERE.parent / "api_open_math_pilot1_receipt.txt"

# USD per million tokens (first-party list prices, skill cache 2026-11-03).
# cache_write = 1.25 x input (5-min TTL); batch discount 0.5 applies to all.
PRICE = {
    "claude-opus-5-5": {"in": 4.00, "out": 20.00, "cr": 0.20},
    "claude-opus-5": {"in": 5.00, "out": 25.00, "cr": 0.50},
    "claude-opus-4-8": {"in": 5.00, "out": 25.00, "cr": 0.50},
    "claude-sonnet-5-5": {"in": 2.00, "out": 10.00, "cr": 0.10},
    "claude-sonnet-5": {"in": 2.00, "out": 10.00, "cr": 0.20},
    "claude-haiku-5-5": {"in": 0.10, "out": 0.50, "cr": 0.01},
    "claude-haiku-4-5": {"in": 1.00, "out": 5.00, "cr": 0.10},
}
BATCH_DISCOUNT = 0.5
CW_MULT = 1.25

_KEY = None


# ============================ secrets & IO ===================================
def key():
    global _KEY
    if _KEY is None:
        raw = (Path.home() / "Documents/aletheia/setup/chabi/claude.txt").read_text(
            encoding="utf-8-sig").strip()
        val = raw
        for line in raw.splitlines():
            line = line.strip()
            if "=" in line and not line.startswith("#"):
                k_, v_ = line.split("=", 1)
                if "KEY" in k_.upper() or "ANTHROPIC" in k_.upper():
                    val = v_.strip().strip('"').strip("'")
                    break
        _KEY = val
    return _KEY


def guard(text):
    """Abort if any fragment of the key would be persisted or printed."""
    k_ = key()
    frags = {k_, k_[:12], k_[-12:], k_[7:19]}
    for f in frags:
        if f and f in text:
            raise SystemExit("SECRET GUARD TRIPPED: refusing to persist output")
    return text


def write_text(path, text):
    Path(path).write_text(guard(text), encoding="utf-8")


def write_json(path, obj):
    write_text(path, json.dumps(obj, indent=1, sort_keys=True, ensure_ascii=False) + "\n")


def append_jsonl(path, obj):
    line = guard(json.dumps(obj, sort_keys=True, ensure_ascii=False))
    with open(path, "a", encoding="utf-8") as fh:
        fh.write(line + "\n")


def read_jsonl(path):
    p = Path(path)
    if not p.exists():
        return []
    return [json.loads(l) for l in p.read_text(encoding="utf-8").splitlines() if l.strip()]


def load_state():
    return json.loads(STATE.read_text()) if STATE.exists() else {}


def save_state(st):
    write_json(STATE, st)


def now():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def say(msg):
    print(guard("[%s] %s" % (now(), msg)), flush=True)


def http(method, path_or_url, body=None, timeout=120, raw=False):
    url = path_or_url if path_or_url.startswith("http") else API + path_or_url
    data = json.dumps(body).encode("utf-8") if body is not None else None
    req = urllib.request.Request(url, data=data, method=method)
    req.add_header("x-api-key", key())
    req.add_header("anthropic-version", VERSION)
    if data is not None:
        req.add_header("content-type", "application/json")
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            payload = resp.read()
            return resp.status, (payload.decode("utf-8") if raw else json.loads(payload or b"{}"))
    except urllib.error.HTTPError as ex:
        try:
            err = json.loads(ex.read().decode("utf-8", "replace"))
            msg = err.get("error", {}).get("message", "")[:400]
            etype = err.get("error", {}).get("type", "")
        except Exception:  # noqa: BLE001
            msg, etype = "", ""
        raise SystemExit(guard("HTTP %d on %s %s: %s %s" % (
            ex.code, method, url.split("?")[0].replace(API, ""), etype, msg)))
    except urllib.error.URLError as ex:
        raise SystemExit("network error: %s" % type(ex.reason).__name__)


# ============================ spend ledger ===================================
def usd(model, usage, batch=True):
    pr = PRICE[model]
    mult = BATCH_DISCOUNT if batch else 1.0
    tot = (usage.get("input_tokens", 0) * pr["in"]
           + usage.get("cache_creation_input_tokens", 0) * pr["in"] * CW_MULT
           + usage.get("cache_read_input_tokens", 0) * pr["cr"]
           + usage.get("output_tokens", 0) * pr["out"]) / 1e6
    return round(tot * mult, 8)


def ledger_totals():
    rows = read_jsonl(LEDGER)
    actual = sum(r["usd"] for r in rows if r["event"] == "actual")
    reserved = {r["reservation_id"]: r["usd"] for r in rows if r["event"] == "reserve"}
    for r in rows:
        if r["event"] in ("settle", "release"):
            reserved.pop(r["reservation_id"], None)
    return round(actual, 8), round(sum(reserved.values()), 8)


def circuit_breaker(new_worst, cap, label):
    actual, outstanding = ledger_totals()
    total = actual + outstanding + new_worst
    say("BREAKER %s: actual=$%.4f outstanding=$%.4f new_worst=$%.4f -> $%.4f / cap $%.2f"
        % (label, actual, outstanding, new_worst, total, cap))
    if total > cap + 1e-12:
        raise SystemExit("CIRCUIT BREAKER OPEN: %s would exceed $%.2f cap (fail-closed)" % (label, cap))


def worst_case(model, params_list, batch=True):
    """Upper bound: every input token billed as a 1.25x cache write, every request
    hits max_tokens.  Input tokens over-estimated as ceil(bytes/2)."""
    pr = PRICE[model]
    mult = BATCH_DISCOUNT if batch else 1.0
    tot = 0.0
    for p in params_list:
        in_tok = (len(json.dumps(p["system"]) + json.dumps(p["messages"])) + 1) // 2 + 2000
        tot += (in_tok * pr["in"] * CW_MULT + p["max_tokens"] * pr["out"]) / 1e6
    return round(tot * mult, 6)


def reserve(stage, model_costs, cap):
    worst = round(sum(model_costs.values()), 6)
    circuit_breaker(worst, cap, stage)
    rid = "%s-%s" % (stage, hashlib.sha256((stage + now()).encode()).hexdigest()[:10])
    append_jsonl(LEDGER, {"ts": now(), "event": "reserve", "reservation_id": rid, "stage": stage,
                          "usd": worst, "by_model_worst_usd": model_costs, "cap_usd": cap})
    return rid


# ============================ models =========================================
def cmd_discover(args):
    st, data = http("GET", "/v1/models?limit=1000")
    models = data.get("data", [])
    pick = {}
    for tier in ("haiku", "sonnet", "opus"):
        cands = sorted([m for m in models if m.get("id", "").startswith("claude-%s" % tier)],
                       key=lambda m: m.get("created_at", ""), reverse=True)
        priced = [m for m in cands if m["id"] in PRICE]
        if not priced:
            raise SystemExit("no priced live model for tier %s (fail-closed)" % tier)
        pick[tier] = {"id": priced[0]["id"], "display_name": priced[0].get("display_name"),
                      "created_at": priced[0].get("created_at"),
                      "newest_live_in_tier": cands[0]["id"],
                      "max_tokens": priced[0].get("max_tokens"),
                      "max_input_tokens": priced[0].get("max_input_tokens")}
    out = {"discovered_at": now(), "n_live_models": len(models),
           "live_ids": sorted(m.get("id") for m in models), "tiers": pick, "cost_usd": 0.0}
    write_json(MODELS, out)
    say("models: " + ", ".join("%s=%s" % (t, v["id"]) for t, v in pick.items()))


def tiers():
    if not MODELS.exists():
        raise SystemExit("run discover first")
    return {t: v["id"] for t, v in json.loads(MODELS.read_text())["tiers"].items()}


# ============================ prompts ========================================
SYSTEM_CORE = r"""You are a research mathematician running a non-chat, machine-checked conjecture-discovery
pipeline in PURE MATHEMATICS (combinatorics / p-adic number theory).  Every output you give is
fed to an exact integer/Fraction oracle that will try to falsify it.  You never chat; you emit
exactly one JSON object matching the required schema.

MANDATE: do NOT restate already-known or already-verified facts.  Target GENUINELY OPEN
statements: new closed forms, sharper inequalities, structural lemmas, exact thresholds, or
inductive invariants that would (if proved) close the open problem or explain the verified data.
A falsifiable, sharp, surprising statement is worth more than a safe vacuous one.  A statement
that the oracle kills with an exact minimal counterexample is still useful (Law 2); a statement
that is a trivial restatement of the facts below is worthless.

=== TARGET A: [ERZ26] Open Conjecture 4.6 (log-concavity of B_n(t) for ALL n) ===
B_n(t) = sum over pi in Av_n(123,132) of t^{bdes(pi)}, bdes = #{k : pi_k > pi_{k+1}+1}.
Exact closed form (certified): b_{n,k} = [t^k]B_n(t) = sum_j C(k+2-j, j) * C(n-k-2+j, k).
Column GF: sum_n b_{n,k} x^n = x^k Phi_{k+2}(x)/(1-x)^{k+1}, Phi_m(x) = sum_j C(m-j,j) x^{m-j}.
Row support: b_{n,k} > 0 iff 0 <= k <= floor(2(n-1)/3)  (i.e. n >= ceil(3k/2)+1).  sum_k b_{n,k} = 2^{n-1}.
KNOWN / VERIFIED (do not restate):
 * b_{n,k} = P_k(n), an exact degree-k polynomial in n, for all n >= k+2.
 * Delta_k(n) := b_{n,k}^2 - b_{n,k-1} b_{n,k+1} is a degree-2k polynomial for n >= k+3, and
   Delta_k(n) = sum_{m=0}^{2k} c_{k,m} C(n-(k+3), m) with c_{k,m} INTEGERS >= 0 verified for all k <= 60
   (shift k+3 is the minimal valid shift).  Head n <= k+2 and strip checked exactly for k <= 60.
   Hence the conjecture reduces to: c_{k,m} >= 0 for ALL k (uniform-in-k proof is the OPEN bottleneck).
 * Newton coefficients A_{r,m}^{(s)} = m-th forward difference of b(., r) at s.  At common offset s=k+3,
   (A_{k,m})^2 >= A_{k-1,m} A_{k+1,m} pointwise for all m, k <= 30 (first_fail=None).  Chu-Vandermonde:
   C(x,a)C(x,b) = sum_m C(m,a) C(a, a+b-m) C(x,m) reproduces c_{k,m} exactly from the A's.
 * Leading coefficient: b_{n,k} = F_{k+3} n^k / k! + O(n^{k-1});  [n^{2k}] Delta_k = (F_{k+3}^2 + (-1)^k k)/(k!(k+1)!) > 0
   by Cassini F_{k+3}^2 - F_{k+2}F_{k+4} = (-1)^k.  ULC fails at (n,k)=(11,1) (deficit -12); limit ratio 9/5 < 2,
   so B_n(t) is NOT real-rooted: Sturm / interlacing / real-rootedness routes are dead.
 * Columns (fixed k) are PF_infinity sequences (Phi_m real-rooted) -- proved all n,k.
 * 2D array (b_{n,k}) is TP2..TP5 on finite windows.  B_n LC verified for n <= 250.
 * E/D split: B_n = E_n + D_n, E_{n+1}=E_n+tD_n, D_{n+1}=D_n+tB_{n-1}; no finite nonnegative cone of
   bilinear J-rays closes inductively (cone-closure search failed).  q-LC and ULC both fail.
 Open goals: (1) a uniform-in-k proof (closed form / positive formula / induction) of c_{k,m} >= 0;
 (2) explain the strip ceil(3k/2)+1 <= n < 2k+2 structurally (exact dominance lemma).

=== TARGET B: higher carry-harmonic / Morita Gamma_p wall (extend s=3 track1a_p3109 to s=4,5, mod p^3) ===
V(N,m,s) := sum_{k=0}^N C(N,k) (-4)^{N-k} C(2k,k) binom(mN+sk, sk)  (generalized binomial for mN<0).
Delta_1(s,p,m) := V(p,m,s) - V(1,m,s).  w_k := C(2k,k)/(k 4^{k-1}),  a_k(s,p) := floor(sk/p),
B_v(s,p) := sum_{1<=k<=(p-1)/2, a_k=v} w_k.
KNOWN / VERIFIED (do not restate):
 * Carry-Binomial law: Delta_1/p == P_{s,p}(m) := sum_{v>=1} B_v(s,p)(binom(m+v,v)-1)  (mod p),
   deg P <= floor((s-1)/2), P(0)=0.  Reflection a_k(p-s,p) = k-1-a_k(s,p).
 * Uniform-lift primes (all B_v == 0 mod p): (s,p)=(3,3109) and (4,7) unique for p <= 40000.
 * Theorem A (mod p^3, three sources): Delta_1 == p*sum W_k(binom(m+a_k,a_k)-1) + p^2*sum w_k H_{sk mod p} m binom(m+a_k,a_k)
   + p^2*sum_{k>(p-1)/2} wt_k (binom(m+a_k,a_k)-1), wt_{p-j} == 8/(j^3 w_j) (mod p); deg Q_{s,p} <= s-1.
   Q_{3,3109} = 2256m^2+2131m, Q_{4,7} = 3m^3+3m^2 (mod p).
 * sum_{k<=(p-1)/2} w_k == 8 q_p(2) (Tauraso-type); sum_upper wt == 8 (-1/p) E_{p-3} (mod p).
 * Genus-0: Q_{1,p} == Q_{2,p} == 0, sum w_k H_k == 0, sum w_k H_{2k} == -8(-1/p)E_{p-3} (mod p).
 * Divisor refinement B_v(s,p) = sum_{j<d} B_{dv+j}(ds,p); odd doubling B_{2m}(2s,p) = B_m(s,p) for s=2m+1.
 * Delta_1(s,p,-1) == p(2-4Q_4) + 2p^2(Q_4-H_s) (mod p^3) for p/2<s<p, Q_4=(4^{p-1}-1)/p.
 * No classical (Fermat-quotient/Bernoulli/Euler) reduction of B_1(3,p) found among 12 invariants.
 * Faulhaber K=p-1 wall: Newton-polygon slope (p-2)/(p-1), delta_p(K) = floor((K+1)/p),
   H_2-type: sum 1/k^2 (k<p) == (2/3) p B_{p-3} (mod p^2).
 Open goals: exact p-adic valuation laws / slope breaks / Bernoulli-harmonic congruences for s=4,5 and
 mod p^3 (e.g. closed forms for B_v(4,p), B_v(5,p), [m^j] coefficients of P_{s,p} and Q_{s,p}).

=== TARGET C: Cassini-vs-Pascal log-concavity family (brand-new conjecture family) ===
P_n^{(a,b,c)}(t) = sum_k t^k pc(n,k,a,b,c),  pc(n,k,a,b,c) = sum_j C(k+c-j,j) a^{k+c-2j} b^j C(n-k-c+j, k).
(a,b,c)=(1,1,2) is [ERZ26].  sum_j C(m-j,j) a^{m-2j} b^j = u_{m+1}(a,b) (generalized Fibonacci, u0=0,u1=1),
Cassini: u_m^2 - u_{m-1}u_{m+1} = -(-b)^{m-1}.  Leading coeff of pc in n is u_{k+c+1} / k!.
Heuristic phase diagram (UNPROVED): ULC fails when the unimodular defect is negative at small k, while
LC holds globally when (k+1) u^2 - k u_- u_+ > 0.  Open goals: exact sharp thresholds
(ULC-failure index, LC-victory condition, Newton-basis shift n_0(k), TP_r preservation) for Fibonacci /
Pell / Jacobsthal / general (a,b) / shift c, and Lucas-type variants lpc.

=== ORACLE LANGUAGE (your python_oracle_expr MUST use ONLY this) ===
""" + OF.PRIM_DOC + r"""
python_oracle_expr = {"variables":[{"name":..,"lo":"<expr>","hi":"<expr>"},...], "assume":"<bool expr>", "claim":"<bool expr>"}
 * Variables are nested loops in the listed order (inclusive bounds; later bounds may use earlier vars).
 * A variable named p ranges over primes {5,7,11,13,17,19,23} within [lo,hi].  Caps enforced: k<=30, every
   variable within [-80,80] (n<=80).  Keep total instances <= 40000 and each instance cheap.
 * Use "assume" for side conditions (e.g. "n >= k+3"); "True" if none.  Claim must use the variables.
 * Equalities of rationals must be exact (use Fraction / modp).  No floats.  No strings.  No lambdas.
 * Example: {"variables":[{"name":"k","lo":"1","hi":"30"},{"name":"m","lo":"0","hi":"2*k"}],
            "assume":"True","claim":"c(k,m) >= A(k,m,k+3)**2 - A(k-1,m,k+3)*A(k+1,m,k+3)"}
"""

STAGE1_SCHEMA = {
    "type": "object", "additionalProperties": False,
    "required": ["hypothesis_id", "target", "title", "exact_statement", "novelty_rationale",
                 "python_oracle_expr", "proof_sketch"],
    "properties": {
        "hypothesis_id": {"type": "string"},
        "target": {"type": "string", "enum": ["A", "B", "C"]},
        "title": {"type": "string"},
        "exact_statement": {"type": "string"},
        "novelty_rationale": {"type": "string"},
        "python_oracle_expr": {
            "type": "object", "additionalProperties": False,
            "required": ["variables", "assume", "claim"],
            "properties": {
                "variables": {"type": "array", "items": {
                    "type": "object", "additionalProperties": False,
                    "required": ["name", "lo", "hi"],
                    "properties": {"name": {"type": "string"}, "lo": {"type": "string"},
                                   "hi": {"type": "string"}}}},
                "assume": {"type": "string"},
                "claim": {"type": "string"}}},
        "proof_sketch": {"type": "string"},
    },
}

ANGLES_A = [
    "Vandermonde-Chu pairing: write c_{k,m} via the Chu-Vandermonde linearization of A_{k,a}A_{k,b} - A_{k-1,a}A_{k+1,b} and conjecture a pairing (a,b)<->(b,a) or (a,b)<->(a+1,b-1) under which every grouped term is >= 0.",
    "Exact closed form for the Newton coefficients A(r,m,s) of P_r at offset s=r+3 or s=k+3 (as a short sum of products of binomials and Fibonacci-type coefficients C(r+2-j,j)).",
    "Exact closed forms for the TOP coefficients c_{k,2k} and c_{k,2k-1} (leading Cassini term and its first correction).",
    "Exact closed forms for the BOTTOM coefficients c_{k,0} = Delta_k(k+3) and c_{k,1}, and their growth in k.",
    "Total positivity of the Newton-coefficient array: is (A(r,m,s))_{r,m} at fixed offset TP2 (all 2x2 minors with consecutive rows/columns >= 0)? Find the sharp statement.",
    "A uniform-in-k structural reason for pointwise LC A(k,m,k+3)^2 >= A(k-1,m,k+3)A(k+1,m,k+3): propose an explicit ratio monotonicity A(k+1,m,s)/A(k,m,s) decreasing in k or m.",
    "Riordan-array / production-matrix view: find an exact linear recurrence in (n,k) satisfied by b_{n,k} (e.g. b_{n,k} = b_{n-1,k} + b_{n-2,k-1} + ...) that could drive an inductive LC proof.",
    "LGV lattice paths: find a planar network whose path counts are b_{n,k} so that Delta_k(n) becomes a 2x2 path-pair determinant; state the exact determinantal identity Delta_k(n) = det[[..],[..]] with nonnegative path-count entries.",
    "Signed involution / positive formula: conjecture an explicit manifestly nonnegative double-sum formula for c_{k,m} (sum over i,j of products of binomials) and test it exactly.",
    "h*-vector view: the generating function sum_{n>=k+3} Delta_k(n) x^{n-k-3} = N_k(x)/(1-x)^{2k+1}; conjecture N_k has nonnegative (even unimodal or log-concave) coefficients and identify them.",
    "Inductive ratio invariant: find the sharpest uniform bound of the form b_{n,k-1} b_{n,k+1} <= theta(k) b_{n,k}^2 (theta < 1 explicit, e.g. 1 - 1/(k+1)^2 or k/(k+1)-type) valid for all n in the support.",
    "Strip ceil(3k/2)+1 <= n < 2k+2: give exact closed forms of b_{n,k}, b_{n,k-1}, b_{n,k+1} near the support boundary n = ceil(3k/2)+1+r for small fixed r, and an exact dominance lemma b_{n,k}^2 >= C * b_{n,k-1}b_{n,k+1} with explicit C>1 on the strip.",
    "Strip monotonicity: conjecture that the ratio b_{n,k}/b_{n,k+1} is decreasing in n (or b_{n,k-1}/b_{n,k} vs b_{n,k}/b_{n,k+1} ordering) on the strip and beyond, which would give LC by induction on n.",
    "Recurrence in n with Pascal kernel: b_{n+1,k} - b_{n,k} equals a Fibonacci-weighted combination of b_{.,k-1}; derive the exact identity and an inductive inequality Delta_k(n+1) >= Delta_k(n) (or monotone in n) on n >= k+3.",
    "Hoggar-type decomposition: B_n(t) = sum_j (structured polynomial in t); conjecture that each summand is LC with no internal zeros and consecutive summands are 'synchronized' so the sum is LC; state an exact testable condition.",
    "Cassini-protected decomposition: conjecture c_{k,m} = (positive Pascal part) + (-1)^k (small Fibonacci defect) with an explicit bound |defect| <= Pascal part; give both parts in closed form.",
    "Second-order asymptotics: exact closed form of [n^{2k-1}] Delta_k(n) and a conjecture on the sign pattern of all coefficients of Delta_k(n+k+3) in the monomial basis.",
    "Cross-term positivity: with Q_m := A(k,m,k+3)^2 - A(k-1,m,k+3)A(k+1,m,k+3) >= 0 known, conjecture that the off-diagonal Chu-Vandermonde cross terms sum to a nonnegative quantity for each m (state precisely and test).",
    "Lower bounds: find a simple explicit lower bound c_{k,m} >= L(k,m) > 0 (e.g. a product of binomials) for 0<=m<=2k, valid for all k, that is tight at some m.",
    "Log-concavity of the Newton sequence itself: is m -> c_{k,m} log-concave (or unimodal with explicit mode) for each k? Is k -> c_{k,m} monotone? Give the sharpest true statement.",
]
ANGLES_B = [
    "Closed form of B_1(4,p) mod p: the k-range (p/4, (p-1)/2]; relate B_1(4,p) to B_1(3,p) and to the complete sum 8q_p(2) via reflection a_k(p-s)=k-1-a_k(s); conjecture an exact congruence.",
    "s=5: bucket sums B_1(5,p), B_2(5,p) mod p; find an exact linear relation among B_1(5,p), B_2(5,p), B_1(4,p), B_1(3,p), q_p(2) valid for all primes p >= 7.",
    "Degree-drop law: for s in {4,5}, characterize exactly when deg P_{s,p}(m) < floor((s-1)/2) via vanishing of the top bucket B_{floor((s-1)/2)}(s,p) mod p, and check the m-polynomial coefficients from Delta1 directly.",
    "Mod p^3 at m=-1 for s < p/2: extend the known law Delta_1(s,p,-1) == p(2-4Q_4)+2p^2(Q_4-H_s) (proved for p/2<s<p) to 1<=s<p/2; conjecture the exact correction term.",
    "Weighted carry sum: closed form for sum_{k<=(p-1)/2} floor(sk/p) * w_k mod p (= sum_v v B_v(s,p)) for s=3,4,5 in terms of Fermat quotients / harmonic sums.",
    "Top coefficient of the depth-2 shadow: [m^{s-1}] Delta_1(s,p,m)/p^2 comes only from the upper half; conjecture its exact value mod p in terms of wt_k = 8/(j^3 w_j) restricted to a_k = s-1, for s=3,4,5.",
    "p-adic valuation law: exact formula for v_p(Delta1(s,p,m)) as a function of (s,p,m) for s in {4,5}, including which m give valuation >= 2 (pointwise roots of P_{s,p} mod p).",
    "Second-order harmonic congruence: conjecture closed forms mod p for sum_{k<=(p-1)/2} w_k H_{3k} and sum w_k H_{4k} (extending the genus-0 identities sum w_k H_k == 0 and sum w_k H_{2k} == -8(-1/p)E_{p-3}).",
    "Weighted Euler identity: closed forms mod p for sum_{j=1}^{(p-1)/2} wt_{p-j} * j  or  sum (-1)^j/j^2-type sums restricted to j<=p/3, p/4 (upper-half double-carry weights).",
    "Faulhaber K=p-1 wall: exact p-adic valuation of S_K(N) = sum_{i=1}^{N} i^K for K = p-1, N in {p, 2p, p^2 small} and nearby K, as a closed law (Newton polygon slope breaks).",
    "Reflection symmetry of P: conjecture an exact identity between P_{p-s,p}(m) and P_{s,p}(-1-m) (or similar) mod p for all 1<=s<p, using a_k(p-s)=k-1-a_k(s).",
    "Shift in s by p: since floor((s+p)k/p) = floor(sk/p)+k, conjecture an exact relation between Delta_1(s+p,p,m) and Delta_1(s,p,m) mod p^2 (small p only).",
    "Lehmer-type cut sums: closed form mod p for sum_{1<=k<=floor(p/3)} w_k and sum_{k<=floor(p/4)} w_k in terms of Fermat quotients q_p(2), q_p(3) and Legendre symbols, split by p mod 12.",
    "Genus-0 depth-3: for s in {1,2}, Delta_1(s,p,m) == 0 mod p^3 uniformly; conjecture the exact mod-p polynomial Delta_1(s,p,m)/p^3 in m (degree and coefficients via Bernoulli/Euler numbers).",
]
ANGLES_C = [
    "Fibonacci weights, general shift c in {0,...,5}: for (a,b)=(1,1) find for which c the rows of P_n^{(1,1,c)} are LC for all n<=80, and the exact first ULC-failure index (n,k) for each c.",
    "Pell (a,b)=(2,1): exact LC / ULC behaviour of pc(n,k,2,1,c) for c in {1,2,3}; is the first ULC failure at k=1, and at which n?",
    "Jacobsthal (a,b)=(1,2): Cassini defect -(-2)^{m-1} grows; find whether LC of pc(n,k,1,2,c) survives for all n<=80, k, and the exact failure pattern if not.",
    "Generalized Cassini leading coefficient: conjecture the exact closed form of [n^{2k}] pcDelta(n,k,a,b,c) as ((k+1)u_{k+c+1}^2 - k u_{k+c} u_{k+c+2})/(k!(k+1)!) and the exact sign region in (a,b,k).",
    "ULC limit ratio: lim_{n->oo} pc_k^2/(pc_{k-1}pc_{k+1}) = ((k+1)/k) u_{k+c+1}^2/(u_{k+c}u_{k+c+2}); conjecture exactly which (a,b,c,k) make this < (k+1)/k * 1 (forcing ULC failure) and test the finite-n failure index.",
    "Newton-basis shift: for general (a,b,c) conjecture the minimal shift n0(k) (e.g. k+c+1) such that pcDelta(n,k) = sum_m pcc(k,m,a,b,c,n0) C(n-n0,m) has all coefficients >= 0.",
    "TP2 of the 2D array (pc(n,k,a,b,c))_{n,k} for positive a,b: conjecture all consecutive 2x2 minors pc(n,k)pc(n+1,k+1) - pc(n,k+1)pc(n+1,k) >= 0 and find where it fails.",
    "Negative b (Chebyshev-like, b=-1, a>=2): positivity and LC of pc(n,k,a,-1,c); find the sharp region of a where all coefficients are positive and rows are LC.",
    "Lucas-type variant lpc(n,k,a,b,c): exact LC/ULC thresholds and comparison with pc (is lpc LC for all n<=80 when pc is?).",
    "Real-rootedness obstruction at k=1: exact formula for the first n at which Newton's inequality pc_1^2 >= (1+1/1)(...)... i.e. ULC at k=1 fails, as a function of (a,b,c).",
    "Support and strip for general c: exact support of row n (max k with pc(n,k)>0) and LC on the boundary strip as a function of (a,b,c).",
    "Weighted (a,b) grid phase diagram: on the integer grid 1<=a,b<=6, c in {1,2,3}, conjecture the exact set of (a,b,c) for which every row of P_n^{(a,b,c)}, n<=80, is log-concave.",
    "Column PF property: for fixed k, conjecture that n -> pc(n,k,a,b,c) is log-concave (PF2) and even PF3 (3x3 Toeplitz minors >= 0) for all a,b>=1, c>=0.",
    "Cassini-vs-Pascal sharp inequality: conjecture (k+1) pc(n,k)^2 >= k pc(n,k-1) pc(n,k+1) + (explicit positive slack) for (a,b)=(1,1), and the general-(a,b) version with the sign of the Cassini defect.",
]


def build_stage1_requests(model):
    angles = [("A", a) for a in ANGLES_A] + [("B", a) for a in ANGLES_B] + [("C", a) for a in ANGLES_C]
    if len(angles) != 48:
        raise SystemExit("expected 48 angles, got %d" % len(angles))
    sys_blocks = [{"type": "text", "text": SYSTEM_CORE, "cache_control": {"type": "ephemeral"}}]
    reqs = []
    counters = {"A": 0, "B": 0, "C": 0}
    for tgt, angle in angles:
        counters[tgt] += 1
        cid = "S1-%s%02d" % (tgt, counters[tgt])
        user = ("TARGET %s, ANGLE %s:\n%s\n\nEmit exactly ONE hypothesis as JSON (hypothesis_id=\"%s\", "
                "target=\"%s\").  exact_statement must be precise and quantified; python_oracle_expr must "
                "test it exactly inside the caps; proof_sketch should give the key idea of a proof (or why it "
                "would close the open problem).  Prefer the sharpest statement you believe is TRUE."
                % (tgt, cid, angle, cid, tgt))
        params = {"model": model, "max_tokens": 16000, "system": sys_blocks,
                  "messages": [{"role": "user", "content": user}],
                  "thinking": {"type": "adaptive"},
                  "output_config": {"effort": "high",
                                    "format": {"type": "json_schema", "schema": STAGE1_SCHEMA}}}
        reqs.append({"custom_id": cid, "params": params})
    return reqs


# ============================ batch plumbing =================================
def submit_batch(stage, reqs, cap):
    by_model = {}
    for r in reqs:
        by_model.setdefault(r["params"]["model"], []).append(r["params"])
    costs = {m: worst_case(m, ps) for m, ps in by_model.items()}
    for m in by_model:
        if m not in PRICE:
            raise SystemExit("unpriced model %s (fail-closed)" % m)
    rid = reserve(stage, costs, cap)
    st, data = http("POST", "/v1/messages/batches", {"requests": reqs}, timeout=300)
    bid = data["id"]
    state = load_state()
    state[stage] = {"batch_id": bid, "reservation_id": rid, "submitted_at": now(),
                    "n_requests": len(reqs), "models": sorted(by_model)}
    save_state(state)
    say("%s submitted batch %s (%d requests), worst-case reserved $%.4f" %
        (stage, bid, len(reqs), sum(costs.values())))
    return bid


def poll_and_fetch(stage, max_minutes):
    state = load_state()
    info = state.get(stage)
    if not info:
        raise SystemExit("no submitted batch for %s" % stage)
    bid = info["batch_id"]
    t0 = time.monotonic()
    while True:
        st, b = http("GET", "/v1/messages/batches/%s" % bid)
        rc = b.get("request_counts", {})
        say("%s %s status=%s counts=%s" % (stage, bid, b.get("processing_status"),
                                           json.dumps(rc, sort_keys=True)))
        if b.get("processing_status") == "ended":
            break
        if time.monotonic() - t0 > max_minutes * 60:
            raise SystemExit("poll timeout; re-run collect later")
        time.sleep(30)
    st, text = http("GET", b["results_url"], raw=True, timeout=300)
    rows = [json.loads(l) for l in text.splitlines() if l.strip()]
    info["ended_at"] = b.get("ended_at")
    info["request_counts"] = rc
    save_state(state)
    return bid, rows


def settle(stage, bid, rows):
    state = load_state()
    rid = state[stage]["reservation_id"]
    per_model = {}
    for r in rows:
        res = r.get("result", {})
        if res.get("type") != "succeeded":
            continue
        msg = res["message"]
        u = msg.get("usage", {})
        m = msg.get("model")
        pm = per_model.setdefault(m, {"input_tokens": 0, "cache_creation_input_tokens": 0,
                                      "cache_read_input_tokens": 0, "output_tokens": 0, "n": 0})
        for f in ("input_tokens", "cache_creation_input_tokens", "cache_read_input_tokens", "output_tokens"):
            pm[f] += int(u.get(f) or 0)
        pm["n"] += 1
    total = 0.0
    for m, u in sorted(per_model.items()):
        price_key = m if m in PRICE else next((k for k in PRICE if m.startswith(k)), None)
        if price_key is None:
            raise SystemExit("billed model %s not in price table" % m)
        cost = usd(price_key, u, batch=True)
        total += cost
        append_jsonl(LEDGER, {"ts": now(), "event": "actual", "stage": stage, "batch_id": bid,
                              "model": m, "requests": u["n"],
                              "input_tokens": u["input_tokens"],
                              "cache_creation_input_tokens": u["cache_creation_input_tokens"],
                              "cache_read_input_tokens": u["cache_read_input_tokens"],
                              "output_tokens": u["output_tokens"], "batch_discount": BATCH_DISCOUNT,
                              "usd": cost})
    append_jsonl(LEDGER, {"ts": now(), "event": "settle", "reservation_id": rid, "stage": stage,
                          "batch_id": bid, "usd": round(total, 8)})
    actual, outstanding = ledger_totals()
    say("%s settled: $%.6f this batch; cumulative actual $%.6f" % (stage, total, actual))
    return per_model


def parse_message_json(msg):
    texts = [blk.get("text", "") for blk in msg.get("content", []) if blk.get("type") == "text"]
    raw = "".join(texts).strip()
    if raw.startswith("```"):
        raw = raw.strip("`")
        raw = raw[raw.find("{"):]
    try:
        return json.loads(raw), None
    except json.JSONDecodeError:
        i, j = raw.find("{"), raw.rfind("}")
        if i >= 0 and j > i:
            try:
                return json.loads(raw[i:j + 1]), None
            except json.JSONDecodeError:
                pass
        return None, raw[:2000]


# ============================ stage 1 ========================================
def cmd_smoke(args):
    model = tiers()["haiku"]
    params = build_stage1_requests(model)[0]["params"]
    params = dict(params, max_tokens=6000)
    params["messages"] = [{"role": "user", "content":
                           "SMOKE TEST: emit one minimal valid hypothesis JSON for target A "
                           "(hypothesis_id=\"SMOKE\"); keep every field under 40 words."}]
    cost = worst_case(model, [params], batch=False)
    rid = reserve("smoke", {model: cost}, args.max_usd)
    st, msg = http("POST", "/v1/messages", params, timeout=300)
    u = msg.get("usage", {})
    c_ = usd(model, u, batch=False)
    append_jsonl(LEDGER, {"ts": now(), "event": "actual", "stage": "smoke", "batch_id": None,
                          "model": msg.get("model"), "requests": 1,
                          "input_tokens": u.get("input_tokens", 0),
                          "cache_creation_input_tokens": u.get("cache_creation_input_tokens") or 0,
                          "cache_read_input_tokens": u.get("cache_read_input_tokens") or 0,
                          "output_tokens": u.get("output_tokens", 0), "batch_discount": 1.0, "usd": c_})
    append_jsonl(LEDGER, {"ts": now(), "event": "settle", "reservation_id": rid, "stage": "smoke",
                          "usd": c_})
    obj, err = parse_message_json(msg)
    verdict = OF.evaluate_oracle(obj["python_oracle_expr"]) if obj else None
    say("smoke stop=%s parsed=%s oracle=%s cost=$%.6f cache_w=%s" % (
        msg.get("stop_reason"), obj is not None, verdict and verdict["verdict"], c_,
        u.get("cache_creation_input_tokens")))


def cmd_stage1_submit(args):
    if load_state().get("stage1"):
        raise SystemExit("stage1 already submitted (idempotency guard)")
    reqs = build_stage1_requests(tiers()["haiku"])
    submit_batch("stage1", reqs, args.max_usd)


def cmd_stage1_collect(args):
    bid, rows = poll_and_fetch("stage1", args.max_minutes)
    settle("stage1", bid, rows)
    if S1.exists():
        S1.unlink()
    for r in sorted(rows, key=lambda r: r["custom_id"]):
        res = r.get("result", {})
        rec = {"custom_id": r["custom_id"], "batch_id": bid, "result_type": res.get("type")}
        if res.get("type") == "succeeded":
            msg = res["message"]
            obj, err = parse_message_json(msg)
            rec.update({"model": msg.get("model"), "stop_reason": msg.get("stop_reason"),
                        "usage": msg.get("usage"), "hypothesis": obj, "parse_error_raw": err})
            if obj is not None:
                obj["model_hypothesis_id"] = obj.get("hypothesis_id")
                obj["hypothesis_id"] = r["custom_id"]
        else:
            rec["error"] = res.get("error")
        append_jsonl(S1, rec)
    say("stage1 results -> %s (%d rows)" % (S1.name, len(rows)))


# ============================ stage 2 ========================================
KNOWN_CLAIMS = {"c(k,m)>=0", "Delta(n,k)>=0", "b(n,k)**2>=b(n,k-1)*b(n,k+1)",
                "A(k,m,k+3)**2>=A(k-1,m,k+3)*A(k+1,m,k+3)"}


def cmd_stage2(args):
    rows = read_jsonl(S1)
    if not rows:
        raise SystemExit("no stage1 results")
    verdicts = []
    for r in rows:
        h = r.get("hypothesis")
        ent = {"hypothesis_id": r["custom_id"], "target": r["custom_id"][3],
               "stop_reason": r.get("stop_reason")}
        if not h:
            ent.update({"verdict": "ERROR", "error": "no parseable hypothesis (%s)" %
                        (r.get("result_type") or "?")})
            verdicts.append(ent)
            continue
        spec = h.get("python_oracle_expr")
        v = OF.evaluate_oracle(spec)
        claim_norm = "".join(str((spec or {}).get("claim", "")).split())
        ent.update({"title": h.get("title"), "exact_statement": h.get("exact_statement"),
                    "python_oracle_expr": spec, "proof_sketch": h.get("proof_sketch"),
                    "novelty_rationale": h.get("novelty_rationale"),
                    "known_restatement": claim_norm in KNOWN_CLAIMS})
        ent.update(v)
        verdicts.append(ent)
        say("%s %-12s inst=%-6d %s" % (ent["hypothesis_id"], v["verdict"], v["instances_checked"],
                                       (v.get("error") or "")[:60]))
    counts = {}
    for vv in verdicts:
        counts[vv["verdict"]] = counts.get(vv["verdict"], 0) + 1
    out = {"oracle": {"primes": list(OF.PRIMES), "var_cap": OF.VAR_CAP, "k_cap": OF.K_CAP,
                      "max_instances": OF.MAX_INST, "min_instances": OF.MIN_INST,
                      "step_budget": OF.STEP_BUDGET, "exact": "int/Fraction only, AST-whitelisted"},
           "counts": counts, "n_hypotheses": len(verdicts), "verdicts": verdicts,
           "api_cost_usd": 0.0}
    write_json(S2, out)
    say("stage2 counts %s" % json.dumps(counts, sort_keys=True))


# ============================ stage 3 ========================================
STAGE3_SCHEMA = {
    "type": "object", "additionalProperties": False,
    "required": ["request_role", "results", "new_identities", "lean_targets", "summary"],
    "properties": {
        "request_role": {"type": "string"},
        "results": {"type": "array", "items": {
            "type": "object", "additionalProperties": False,
            "required": ["hypothesis_ids", "theorem_statement", "status", "proof", "gaps"],
            "properties": {
                "hypothesis_ids": {"type": "array", "items": {"type": "string"}},
                "theorem_statement": {"type": "string"},
                "status": {"type": "string", "enum": ["PROVED_COMPLETE", "PROVED_CONDITIONAL",
                                                      "PARTIAL", "REFUTED", "KNOWN_OR_TRIVIAL",
                                                      "NOT_ATTEMPTED"]},
                "proof": {"type": "string"},
                "gaps": {"type": "string"}}}},
        "new_identities": {"type": "array", "items": {
            "type": "object", "additionalProperties": False,
            "required": ["id", "statement", "python_oracle_expr"],
            "properties": {
                "id": {"type": "string"}, "statement": {"type": "string"},
                "python_oracle_expr": STAGE1_SCHEMA["properties"]["python_oracle_expr"]}}},
        "lean_targets": {"type": "array", "items": {
            "type": "object", "additionalProperties": False,
            "required": ["rank", "hypothesis_id", "lean_statement", "difficulty", "rationale"],
            "properties": {
                "rank": {"type": "integer"}, "hypothesis_id": {"type": "string"},
                "lean_statement": {"type": "string"},
                "difficulty": {"type": "string", "enum": ["EASY", "MEDIUM", "HARD"]},
                "rationale": {"type": "string"}}}},
        "summary": {"type": "string"},
    },
}


def _digest(v, with_sketch=True, lim=1200):
    d_ = {"id": v["hypothesis_id"], "title": v.get("title"), "statement": v.get("exact_statement"),
          "oracle": v.get("python_oracle_expr"), "verdict": v["verdict"],
          "instances_checked": v.get("instances_checked"), "clamped": v.get("clamped")}
    if v.get("counterexample"):
        d_["minimal_counterexample"] = v["counterexample"]
    if with_sketch and v.get("proof_sketch"):
        d_["proof_sketch"] = v["proof_sketch"][:lim]
    if v.get("known_restatement"):
        d_["note"] = "restates a KNOWN verified fact"
    if v.get("error"):
        d_["error"] = v["error"]
    return d_


def build_stage3_requests(t):
    s2 = json.loads(S2.read_text())
    V_ = s2["verdicts"]
    surv = {g: [_digest(v) for v in V_ if v["verdict"] == "SURVIVOR" and v["target"] == g] for g in "ABC"}
    fals = {g: [_digest(v, lim=500) for v in V_ if v["verdict"] == "FALSIFIED" and v["target"] == g]
            for g in "ABC"}
    other = [_digest(v, with_sketch=False) for v in V_ if v["verdict"] not in ("SURVIVOR", "FALSIFIED")]
    dossier = {"oracle_caps": s2["oracle"], "survivors": surv, "falsified_with_minimal_counterexamples": fals,
               "errors_or_vacuous": other}
    sys_text = (SYSTEM_CORE + "\n\n=== STAGE-2 EXACT ORACLE DOSSIER (survivors pass 100% of exact finite "
                "checks; falsified carry exact minimal counterexamples) ===\n" +
                json.dumps(dossier, sort_keys=True, ensure_ascii=False) +
                "\n\nYou are now in STAGE 3 (frontier synthesis).  Output exactly one JSON object matching the "
                "schema.  Be rigorous: a proof is PROVED_COMPLETE only if every step is justified with no gaps; "
                "otherwise use PROVED_CONDITIONAL / PARTIAL and state the gap precisely.  Never claim a proof of "
                "something the oracle falsified.  Every new identity or lemma you rely on MUST be emitted in "
                "new_identities with an oracle expression so it can be re-verified exactly (caps: k<=30, n<=80, "
                "p in {5,...,23}).  lean_targets: rank Pure-Init Lean 4 (no Mathlib, axioms []) formalization "
                "targets by (value x feasibility); provide a Lean statement sketch.  Empty arrays are allowed.")
    sys_blocks = [{"type": "text", "text": sys_text, "cache_control": {"type": "ephemeral"}}]
    roles = [
        ("S3-O1", "opus", "PROOF SYNTHESIS, TARGET A (main): using the Target-A survivors, attempt a complete "
         "uniform-in-k proof that c_{k,m} >= 0 for ALL k>=1, 0<=m<=2k (hence [ERZ26] Conj 4.6 for all n, given "
         "the exact head/strip checks: note that for k>=4 the row support n>=ceil(3k/2)+1 already implies "
         "n>=k+3, so the Newton expansion covers the strip).  If a full proof does not close, prove the "
         "strongest surviving lemmas completely and isolate the exact remaining gap."),
        ("S3-O2", "opus", "PROOF SYNTHESIS, TARGET A (second route): attack via A-pointwise LC + Chu-Vandermonde "
         "cross-term positivity, or via any surviving recurrence / LGV / ratio-monotonicity lemma.  Give complete "
         "proofs of the surviving structural lemmas (closed forms, recurrences) and state precisely what remains."),
        ("S3-O3", "opus", "LAW-2 TIGHTENING, TARGET A: study the falsified Target-A hypotheses and their exact "
         "minimal counterexamples; for each, emit the corrected sharp statement (with oracle) that the data "
         "supports, and explain what the counterexample teaches about the proof route."),
        ("S3-O4", "opus", "PROOF SYNTHESIS, TARGET B: give complete proofs (mod p / mod p^2 / mod p^3 congruences, "
         "valuation laws) of the strongest Target-B survivors, using Kummer carries, Morita Gamma_p, Wolstenholme, "
         "Glaisher/Lehmer-type sums.  Emit every congruence you prove as a new identity with an oracle."),
        ("S3-O5", "opus", "PROOF SYNTHESIS, TARGET C: prove the strongest Target-C survivors (leading-coefficient "
         "Cassini sign law, ULC-failure thresholds, Newton shift n0, TP2) and assemble the exact Cassini-vs-Pascal "
         "phase-diagram theorem that is actually supported; mark what is only verified."),
        ("S3-O6", "opus", "LAW-2 TIGHTENING, TARGETS B and C: for each falsified B/C hypothesis, use its minimal "
         "counterexample to produce the corrected sharp statement (with oracle) and the exact threshold the data "
         "supports."),
        ("S3-S7", "sonnet", "LEAN 4 RANKING: rank the top Pure-Init Lean 4 (axioms []) formalization targets among "
         "ALL survivors (and any closed-form identities) for immediate PRs to a pure-Init math library: decidable "
         "finite instances (native_decide-free, `decide`/`rfl`-friendly), general theorems provable by induction on "
         "Nat with Nat.choose only.  Give lean_statement sketches; results may be empty."),
        ("S3-S8", "sonnet", "ADVERSARIAL AUDIT: for every survivor decide whether it is (i) a trivial restatement "
         "or immediate consequence of the KNOWN facts, (ii) a known literature result, (iii) implied by another "
         "survivor, or (iv) genuinely new and nontrivial.  Use results[] with status KNOWN_OR_TRIVIAL or PARTIAL "
         "(=plausibly new) and explain; flag any survivor whose oracle test is weaker than its stated claim."),
    ]
    reqs = []
    for cid, tier, task in roles:
        model = t[tier]
        is_opus = tier == "opus"
        params = {"model": model, "max_tokens": 48000 if is_opus else 24000, "system": sys_blocks,
                  "messages": [{"role": "user", "content": "STAGE-3 TASK %s:\n%s\nSet request_role=\"%s\"."
                                % (cid, task, cid)}],
                  "thinking": {"type": "adaptive"},
                  "output_config": {"effort": "xhigh" if is_opus else "high",
                                    "format": {"type": "json_schema", "schema": STAGE3_SCHEMA}}}
        reqs.append({"custom_id": cid, "params": params})
    return reqs


def cmd_stage3_submit(args):
    if load_state().get("stage3"):
        raise SystemExit("stage3 already submitted (idempotency guard)")
    reqs = build_stage3_requests(tiers())
    if len(reqs) > 8:
        raise SystemExit(">8 stage-3 requests")
    submit_batch("stage3", reqs, args.max_usd)


def cmd_stage3_collect(args):
    bid, rows = poll_and_fetch("stage3", args.max_minutes)
    settle("stage3", bid, rows)
    if S3RAW.exists():
        S3RAW.unlink()
    syn = {"batch_id": bid, "requests": [], "reverified_identities": []}
    for r in sorted(rows, key=lambda r: r["custom_id"]):
        res = r.get("result", {})
        rec = {"custom_id": r["custom_id"], "result_type": res.get("type")}
        if res.get("type") == "succeeded":
            msg = res["message"]
            obj, err = parse_message_json(msg)
            rec.update({"model": msg.get("model"), "stop_reason": msg.get("stop_reason"),
                        "usage": msg.get("usage"), "output": obj, "parse_error_raw": err})
        else:
            rec["error"] = res.get("error")
        append_jsonl(S3RAW, rec)
        syn["requests"].append(rec)
        for ident in ((rec.get("output") or {}).get("new_identities") or []):
            v = OF.evaluate_oracle(ident.get("python_oracle_expr"))
            syn["reverified_identities"].append({
                "source": r["custom_id"], "id": ident.get("id"), "statement": ident.get("statement"),
                "python_oracle_expr": ident.get("python_oracle_expr"), **v})
    cnt = {}
    for x in syn["reverified_identities"]:
        cnt[x["verdict"]] = cnt.get(x["verdict"], 0) + 1
    syn["reverified_counts"] = cnt
    write_json(S3, syn)
    say("stage3 synthesis -> %s; identity re-verification %s" % (S3.name, json.dumps(cnt, sort_keys=True)))


# ============================ report =========================================
def _md(s, lim=220):
    s = " ".join(str(s or "").split())
    s = s.replace("|", "\\|")
    return s if len(s) <= lim else s[:lim - 3] + "..."


def cmd_report(args):
    models = json.loads(MODELS.read_text())
    s2 = json.loads(S2.read_text())
    s3 = json.loads(S3.read_text()) if S3.exists() else {"requests": [], "reverified_identities": []}
    cert_p = HERE / "SURVIVOR_VERIFY_CERT.json"
    cert = json.loads(cert_p.read_text()) if cert_p.exists() else {}
    cert_sha = hashlib.sha256(cert_p.read_bytes()).hexdigest() if cert_p.exists() else "MISSING"
    status = json.loads((HERE / "RECEIPT_STATUS.json").read_text())
    notes_p = HERE / "ANALYSIS_NOTES.md"
    notes = notes_p.read_text(encoding="utf-8") if notes_p.exists() else ""
    rows = read_jsonl(LEDGER)
    actual, outstanding = ledger_totals()
    state = load_state()
    L = []
    L.append("# Open-Math Pilot 1 Report -- API Instrument #1 (Conjecture Discovery & Proof-Search Cascade)\n")
    L.append("Strictly non-chat, strictly H4 pure mathematics. Hard spend cap `$%.2f` (fail-closed breaker "
             "before every request/batch). All verdicts come from the `$0` exact int/Fraction oracle "
             "(`oracle_filter.py`, AST-whitelisted, no exec, deterministic step budget).\n" % args.max_usd)
    L.append("## 1. Models (live `GET /v1/models`, $0)\n")
    for t_, v in models["tiers"].items():
        L.append("- %s tier: `%s` (%s)" % (t_, v["id"], v.get("display_name")))
    L.append("\n## 2. Spend ledger (exact usage x list price, batch 50%% off)\n")
    L.append("| stage | model | requests | input | cache_write | cache_read | output | USD |")
    L.append("|---|---|---:|---:|---:|---:|---:|---:|")
    for r in rows:
        if r["event"] == "actual":
            L.append("| %s | `%s` | %d | %d | %d | %d | %d | %.6f |" % (
                r["stage"], r["model"], r["requests"], r["input_tokens"], r["cache_creation_input_tokens"],
                r["cache_read_input_tokens"], r["output_tokens"], r["usd"]))
    L.append("\n**TOTAL_USD_SPENT = %.6f** (outstanding reservations %.6f; cap %.2f). Batch IDs: %s\n" % (
        actual, outstanding, args.max_usd, ", ".join("`%s`" % v["batch_id"] for v in state.values())))
    L.append("## 3. Stage 2 -- exact oracle verdicts on all %d Stage-1 hypotheses\n" % s2["n_hypotheses"])
    L.append("Counts: `%s`. Caps: n<=80, k<=30, p in %s.\n" % (
        json.dumps(s2["counts"], sort_keys=True), s2["oracle"]["primes"]))
    L.append("| id | title | verdict | instances | minimal counterexample / note |")
    L.append("|---|---|---|---:|---|")
    for v in s2["verdicts"]:
        note = ""
        if v.get("counterexample"):
            cx = v["counterexample"]
            note = "%s lhs=%s rhs=%s" % (json.dumps(cx.get("assignment"), sort_keys=True),
                                         cx.get("lhs", "?"), cx.get("rhs", "?"))
        elif v.get("error"):
            note = "err: " + v["error"]
        if v.get("known_restatement"):
            note = "KNOWN restatement " + note
        L.append("| %s | %s | **%s** | %d | %s |" % (v["hypothesis_id"], _md(v.get("title"), 90),
                                                    v["verdict"], v.get("instances_checked", 0),
                                                    _md(note, 160)))
    L.append("\n### Survivor statements (exact)\n")
    for v in s2["verdicts"]:
        if v["verdict"] == "SURVIVOR":
            L.append("- **%s** %s  \n  `claim: %s` | `assume: %s` | vars `%s`" % (
                v["hypothesis_id"], _md(v.get("exact_statement"), 600),
                _md(v["python_oracle_expr"].get("claim"), 300), _md(v["python_oracle_expr"].get("assume"), 120),
                _md(json.dumps(v["python_oracle_expr"].get("variables")), 200)))
    L.append("\n## 4. Stage 3 -- frontier synthesis (batch `%s`)\n" % s3.get("batch_id"))
    for rq in s3["requests"]:
        out = rq.get("output") or {}
        L.append("### %s (`%s`, stop=%s)\n" % (rq["custom_id"], rq.get("model"), rq.get("stop_reason")))
        L.append(_md(out.get("summary"), 1500) + "\n")
        for res in out.get("results", []):
            L.append("- [%s] %s: %s  \n  gaps: %s" % (res["status"], ",".join(res["hypothesis_ids"]),
                                                     _md(res["theorem_statement"], 400), _md(res["gaps"], 300)))
        for lt in out.get("lean_targets", []):
            L.append("- Lean #%s (%s) %s: `%s`" % (lt["rank"], lt["difficulty"], lt["hypothesis_id"],
                                                  _md(lt["lean_statement"], 300)))
        L.append("")
    L.append("### Stage-3 identities re-verified by the $0 oracle\n")
    L.append("Counts: `%s`\n" % json.dumps(s3.get("reverified_counts", {}), sort_keys=True))
    L.append("| source/id | statement | verdict | instances | counterexample |")
    L.append("|---|---|---|---:|---|")
    for x in s3.get("reverified_identities", []):
        L.append("| %s/%s | %s | **%s** | %d | %s |" % (
            x["source"], x.get("id"), _md(x.get("statement"), 160), x["verdict"], x.get("instances_checked", 0),
            _md(json.dumps(x.get("counterexample")) if x.get("counterexample") else (x.get("error") or ""), 140)))
    L.append("\n## 5. 3x -I parity re-verification\n")
    L.append("`verify_pilot1_survivors.py` cert sha256 `%s`, status `%s`, survivors %s, stage-3 identities %s.\n" % (
        cert_sha, cert.get("status"), cert.get("n_stage2_survivors"), cert.get("n_stage3_identities")))
    L.append("## 6. Analysis & honest status (Law 4)\n")
    L.append(notes)
    text = "\n".join(L) + "\n"
    write_text(REPORT, text)
    rsha = hashlib.sha256(REPORT.read_bytes()).hexdigest()
    rec = [
        "STATUS=%s" % status["STATUS"],
        "MODELS_USED=%s" % ",".join(sorted({r["model"] for r in rows if r["event"] == "actual"})),
        "HYPOTHESES_GENERATED=%d" % s2["n_hypotheses"],
        "ORACLE_SURVIVORS=%d" % s2["counts"].get("SURVIVOR", 0),
        "ORACLE_FALSIFIED=%d" % s2["counts"].get("FALSIFIED", 0),
        "TOP_DISCOVERIES=%s" % status["TOP_DISCOVERIES"],
        "ERZ26_STATUS=%s" % status["ERZ26_STATUS"],
        "PADIC_WALL_STATUS=%s" % status["PADIC_WALL_STATUS"],
        "CASSINI_PASCAL_STATUS=%s" % status["CASSINI_PASCAL_STATUS"],
        "SURVIVOR_3X_PARITY=%s" % status["SURVIVOR_3X_PARITY"],
        "TOTAL_USD_SPENT=%.4f" % actual,
        "BUDGET_CAP_USD=%.2f" % args.max_usd,
        "BATCH_IDS=%s" % ",".join(v["batch_id"] for v in state.values()),
        "REPORT_SHA256=%s" % rsha,
        "VERDICT=%s" % status["VERDICT"],
    ]
    rtext = "\n".join(rec) + "\n"
    if "/home/" in rtext or len(rec) > 18:
        raise SystemExit("receipt hygiene violation")
    write_text(RECEIPT, rtext)
    say("report sha256 %s; receipt written (%d lines)" % (rsha, len(rec)))


def cmd_status(args):
    a, o = ledger_totals()
    say("ledger actual=$%.6f outstanding=$%.6f state=%s" % (a, o, json.dumps(
        {k: {kk: v.get(kk) for kk in ("batch_id", "request_counts")} for k, v in load_state().items()},
        sort_keys=True)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["discover", "smoke", "stage1-submit", "stage1-collect", "stage2",
                                    "stage3-submit", "stage3-collect", "status", "report"])
    ap.add_argument("--max-usd", type=float, default=15.00)
    ap.add_argument("--max-minutes", type=float, default=180)
    args = ap.parse_args()
    if args.max_usd > 15.00:
        raise SystemExit("--max-usd may not exceed the 15.00 pilot cap")
    {"discover": cmd_discover, "smoke": cmd_smoke, "stage1-submit": cmd_stage1_submit,
     "stage1-collect": cmd_stage1_collect, "stage2": cmd_stage2, "stage3-submit": cmd_stage3_submit,
     "stage3-collect": cmd_stage3_collect, "status": cmd_status, "report": cmd_report}[args.cmd](args)


if __name__ == "__main__":
    main()
