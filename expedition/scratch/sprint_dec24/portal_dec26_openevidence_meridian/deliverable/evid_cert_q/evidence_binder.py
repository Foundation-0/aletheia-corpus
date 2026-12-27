#!/usr/bin/env python3
"""Bind displayed evidence spans to exact, replayable certificates (EvidCert-Q).

Input  : a registered bundle (documents, study universes with every subgroup
         denominator, the full hypothesis family, prespecified looks, weights).
Output : a certificate holding, per displayed span, the document and span
         SHA-256, exact p-values recomputed from counts, outward-rounded rational
         bounds on E(p), the combined e-value, min(1, 1/e), and the e-BH set.

E(p) = integral_0^1 a p^(a-1) da = (1 - p + p log p) / (p log(p)^2), E(1) = 1/2.

The binder is an untrusted proposer. Only check_evidence_cert.py decides.
Standard library only. No floating point enters any certified quantity.
"""
import argparse
import hashlib
import json
import math
import re
import sys
from fractions import Fraction

CERT_SCHEMA = "evidcertq.certificate/1"
BUNDLE_SCHEMA = "evidcertq.bundle/1"
RULE = "weighted-mean-e/markov/e-BH"
LOG_BITS = 256      # working precision of the logarithm
OUT_BITS = 64       # dyadic grid on which E(p) bounds are published


# ---------- outward-rounded real arithmetic ----------

def floor_to(x, bits):
    return Fraction((x.numerator << bits) // x.denominator, 1 << bits)


def ceil_to(x, bits):
    return Fraction(-((-x.numerator << bits) // x.denominator), 1 << bits)


def _two_atanh(z, bits):
    """Enclose 2*atanh(z) for 0 <= z <= 1/3 by its series and a geometric tail."""
    scale = bits + 24
    lo = hi = 0
    power_lo = (z.numerator << scale) // z.denominator
    power_hi = -((-z.numerator << scale) // z.denominator)
    sq_lo = (z.numerator ** 2 << scale) // z.denominator ** 2
    sq_hi = -((-(z.numerator ** 2) << scale) // z.denominator ** 2)
    k = 1
    while power_hi // k > 1:
        lo += power_lo // k
        hi += -(-power_hi // k)
        power_lo = (power_lo * sq_lo) >> scale
        power_hi = -((-power_hi * sq_hi) >> scale)
        k += 2
    # Remaining terms: sum_{j>=0} z^(k+2j)/(k+2j) <= z^k / (k (1 - z^2)) <= (9/8) z^k / k.
    hi += -(-power_hi * 9 // (8 * k)) + 1
    return Fraction(2 * lo, 1 << scale), Fraction(2 * hi, 1 << scale)


_LOG2 = _two_atanh(Fraction(1, 3), LOG_BITS + 16)


def neg_log_bounds(p):
    """Rational lo <= -log(p) <= hi for rational 0 < p <= 1."""
    if not isinstance(p, Fraction) or not 0 < p <= 1:
        raise ValueError("p must be a rational in (0, 1]")
    x = 1 / p
    k = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / (1 << k)
    if y < 1:
        k -= 1
        y *= 2
    lo, hi = _two_atanh((y - 1) / (y + 1), LOG_BITS)
    return lo + k * _LOG2[0], hi + k * _LOG2[1]


def e_bounds(p, bits=OUT_BITS):
    """Dyadic rational bounds on E(p). With u = -log p the map u -> (1/p - 1 - u)/u^2 decreases."""
    if p == 1:
        return Fraction(1, 2), Fraction(1, 2)
    lo_u, hi_u = neg_log_bounds(p)
    if hi_u < Fraction(1, 1 << bits):
        # E = 1/2 + u/6 + ... . Keep one grid unit even if log rounds down to zero.
        return Fraction(1, 2), Fraction(1, 2) + Fraction(1, 1 << bits)
    top = 1 / p - 1
    lo = (top - hi_u) / (hi_u * hi_u)
    hi = (top - lo_u) / (lo_u * lo_u)
    # Leave relative room for replay when large E makes an absolute dyadic ulp negligible.
    pad = hi / (1 << 128)
    return floor_to(max(lo - pad, Fraction(1, 2)), bits), ceil_to(hi + pad, bits)


# ---------- exact p-values from registered counts ----------

def fisher_greater(events_t, n_t, events_c, n_c):
    """One-sided Fisher exact p-value: P(treated events >= observed | margins)."""
    total = events_t + events_c
    top = min(total, n_t)
    tail = sum(math.comb(n_t, i) * math.comb(n_c, total - i)
               for i in range(events_t, top + 1) if total - i <= n_c)
    return Fraction(tail, math.comb(n_t + n_c, total))


def look_p_value(look, study, min_support):
    """(p, None) or (None, reason) when the look is not estimable."""
    groups = [g for g in study["subgroups"] if look["subgroup"] in ("ALL", g["id"])]
    if not groups:
        raise ValueError("look refers to an unregistered subgroup")
    size = sum(g["treated"][1] + g["control"][1] for g in groups)
    if size < min_support:
        return None, "SUPPORT_BELOW_MINIMUM"
    if look["kind"] == "permutation_rank":
        if not 0 <= look["exceed"] <= look["draws"] or look["draws"] < 1:
            raise ValueError("invalid rank")
        return Fraction(look["exceed"] + 1, look["draws"] + 1), None
    if look["kind"] != "fisher_greater":
        raise ValueError("unknown look kind")
    a, n_t = (sum(g["treated"][i] for g in groups) for i in (0, 1))
    c, n_c = (sum(g["control"][i] for g in groups) for i in (0, 1))
    if n_t == 0 or n_c == 0:
        return None, "EMPTY_ARM"
    if a + c == 0 or a + c == n_t + n_c:
        return None, "DEGENERATE_MARGIN"
    if n_t + n_c > 12000:
        raise ValueError("Fisher table too large")
    return fisher_greater(a, n_t, c, n_c), None


# ---------- e-BH ----------

def e_bh(evalues, alpha):
    """Largest k with k * alpha * e_(k) >= M. Every registered hypothesis stays in M."""
    family = len(evalues)
    order = sorted(evalues, key=lambda h: (-evalues[h], h))
    best = 0
    for k, h in enumerate(order, 1):
        if k * alpha * evalues[h] >= family:
            best = k
    return best, sorted(order[:best])


# ---------- certificate ----------

def text_of(x):
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def decimal_up(x, digits=6):
    scaled = -(-x.numerator * 10 ** digits // x.denominator)
    whole, part = divmod(scaled, 10 ** digits)
    return f"{whole}.{part:0{digits}d}"


def escape(s):
    for raw, safe in (("&", "&amp;"), ("<", "&lt;"), (">", "&gt;"), ('"', "&quot;")):
        s = s.replace(raw, safe)
    return s


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def ratio(raw):
    if type(raw) is not str or not re.fullmatch(r"(?:0|[1-9][0-9]{0,3999})(?:/[1-9][0-9]{0,3999})?", raw):
        raise ValueError("expected a nonnegative rational string")
    x = Fraction(raw)
    if text_of(x) != raw:
        raise ValueError("unreduced rational")
    return x


def load_registration(data):
    def invalid(x):
        raise ValueError("invalid JSON number")

    def fields(pairs):
        obj = {}
        for name, value in pairs:
            if name in obj:
                raise ValueError("repeated field")
            obj[name] = value
        return obj

    def no_booleans(obj):
        if type(obj) is bool:
            raise ValueError("unexpected boolean")
        if isinstance(obj, (dict, list)):
            for child in obj.values() if isinstance(obj, dict) else obj:
                no_booleans(child)

    if len(data) > 8_000_000:
        raise ValueError("registration too large")
    bundle = json.loads(data.decode(), parse_float=invalid, parse_constant=invalid,
                        parse_int=lambda x: int(x) if len(x) <= 20 else invalid(x), object_pairs_hook=fields)
    no_booleans(bundle)
    return bundle


def bind(bundle, bundle_sha):
    if bundle.get("schema") != BUNDLE_SCHEMA:
        raise ValueError("unknown bundle schema")
    alpha = ratio(bundle["alpha"])
    if not 0 < alpha < 1 or bundle["min_support"] < 1:
        raise ValueError("invalid level or support")
    collections = [bundle[key] for key in ("documents", "studies", "hypotheses")]
    collections.extend(s["subgroups"] for s in bundle["studies"])
    collections.extend(h["looks"] for h in bundle["hypotheses"])
    for rows in collections:
        if not 1 <= len(rows) <= 1024 or len(set(row["id"] for row in rows)) != len(rows):
            raise ValueError("empty, oversized or duplicate registration")
    for s in bundle["studies"]:
        for g in s["subgroups"]:
            if g["id"] == "ALL" or any(not 0 <= g[arm][0] <= g[arm][1] for arm in ("treated", "control")):
                raise ValueError("invalid subgroup")
    docs = {d["id"]: d["text"] for d in bundle["documents"]}
    studies = {s["id"]: s for s in bundle["studies"]}

    universes = []
    for s in bundle["studies"]:
        groups = [{"id": g["id"], "n": g["treated"][1] + g["control"][1]} for g in s["subgroups"]]
        for g in groups:
            g["estimable"] = g["n"] >= bundle["min_support"]
        if sum(g["n"] for g in groups) != s["universe"]:
            raise ValueError("subgroups do not partition the registered universe")
        universes.append({"study": s["id"], "universe": s["universe"], "subgroups": groups})

    evalues, assertions = {}, []
    for h in bundle["hypotheses"]:
        text = docs[h["document"]]
        start, end = h["span"]
        if not 0 <= start < end <= len(text):
            raise ValueError("span outside its document")
        weights = [ratio(l["weight"]) for l in h["looks"]]
        if any(w < 0 for w in weights) or sum(weights) != 1:
            raise ValueError("look weights must be nonnegative and sum to 1")
        looks, reasons, low, high = [], [], Fraction(0), Fraction(0)
        for l, w in zip(h["looks"], weights):
            p, why = look_p_value(l, studies[h["study"]], bundle["min_support"])
            row = {"id": l["id"], "subgroup": l["subgroup"], "weight": text_of(w)}
            if p is None:
                reasons.append(f"{l['id']}:{why}")
                row.update(p=None, e_lower=None, e_upper=None)
            else:
                lo, hi = e_bounds(p)
                low += w * lo
                high += w * hi
                row.update(p=text_of(p), e_lower=text_of(lo), e_upper=text_of(hi))
            looks.append(row)
        if reasons:                      # an unsupported look is never replaced by a neutral value
            low = high = Fraction(0)
        evalues[h["id"]] = low
        assertions.append({
            "hypothesis": h["id"], "study": h["study"], "document": h["document"],
            "document_sha256": sha(text.encode("utf-8")), "span": [start, end],
            "span_sha256": sha(text[start:end].encode("utf-8")), "display_text": text[start:end],
            "looks": looks, "e_lower": text_of(low), "e_upper": text_of(high),
            "p_any_dependence": text_of(min(Fraction(1), 1 / low) if low > 0 else Fraction(1)),
            "abstain": reasons,
        })

    count, rejected = e_bh(evalues, alpha)
    for a in assertions:
        u = next(x for x in universes if x["study"] == a["study"])
        missing = [f"{g['id']} n={g['n']}" for g in u["subgroups"] if not g["estimable"]]
        words = escape(a["display_text"])
        if a["abstain"]:
            a["status"] = "ABSTAIN"
        else:
            a["status"] = "CERTIFIED" if a["hypothesis"] in rejected else "NOT_CERTIFIED"
        if a["status"] == "CERTIFIED":
            used = {l["subgroup"] for l in a["looks"] if l["weight"] != "0"}
            analysed = [g for g in u["subgroups"] if "ALL" in used or g["id"] in used]
            scope = "all subgroups" if len(analysed) == len(u["subgroups"]) else ", ".join(g["id"] for g in analysed)
            label = (f"e-BH at {text_of(alpha)}, any-dependence p <= {decimal_up(Fraction(a['p_any_dependence']))}, "
                     f"analysed n={sum(g['n'] for g in analysed)} of {u['universe']} ({scope}), "
                     f"too small alone: {', '.join(missing) or 'none'}")
            a["markup"] = f'<verified-text id="{escape(a["hypothesis"])}" label="{escape(label)}">{words}</verified-text>'
        else:
            a["markup"] = words          # no check mark without a certificate

    body = {
        "schema": CERT_SCHEMA, "bundle_sha256": bundle_sha, "alpha": text_of(alpha), "rule": RULE,
        "universes": universes, "assertions": assertions,
        "e_bh": {"family_size": len(assertions), "rejections": count, "rejected": rejected,
                 "abstained": sorted(a["hypothesis"] for a in assertions if a["abstain"])},
    }
    return {**body, "body_sha256": sha(canonical(body))}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--bundle", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args(argv)
    with open(args.bundle, "rb") as f:
        raw = f.read(8_000_001)
    try:
        cert = bind(load_registration(raw), sha(raw))
    except (ValueError, TypeError, KeyError, IndexError, AttributeError, RecursionError) as err:
        print("invalid registration:", err, file=sys.stderr)
        return 11
    with open(args.out, "wb") as f:
        f.write(json.dumps(cert, sort_keys=True, indent=1, ensure_ascii=True).encode("ascii") + b"\n")
    print(cert["body_sha256"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
