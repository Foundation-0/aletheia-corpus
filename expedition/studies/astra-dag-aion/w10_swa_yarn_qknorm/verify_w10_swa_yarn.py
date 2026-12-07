"""Offline W10 certificate replay and paired, last-query attention probes."""

import argparse
from collections import defaultdict
from fractions import Fraction as F
import hashlib
import json
import math
from pathlib import Path
import random
import re
import sys


ROOT = Path(__file__).resolve().parent
YARN = (2, 3, 4, 9, 13, 15, 16)
SEEDS = (103, 211, 307, 419, 523, 631, 739, 839)
CONTEXTS = (8, 16, 32, 48, 64, 128)
D, WINDOW = 16, 16
POLICIES = {
    "FP64": ((0, 0), (0, 0)),
    "uniform33": ((3, 3), (3, 3)),
    "uniform32": ((3, 2), (3, 2)),
    "mixed44_22": ((4, 4), (2, 2)),
    "mixed42_22": ((4, 2), (2, 2)),
    "mixed32_22": ((3, 2), (2, 2)),
    "inverted22_44": ((2, 2), (4, 4)),
}


class Rejected(ValueError):
    """An input or claim fails a named certificate check."""


def require(ok, label):
    if not ok:
        raise Rejected(label)


def inner(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True)), F(0))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def norm1(x):
    return sum(map(abs, x), F(0))


def norm_inf(x):
    return max(map(abs, x), default=F(0))


def cs(s, q, k):
    require(s * s <= inner(q, q) * inner(k, k), "cauchy_schwarz")


def ceiling(s, bq, bk):
    require(s * s <= bq * bk, "normalized_ceiling")


def simplex_output(p, ph, v, vh, mass):
    error = abs(inner(ph, vh) - inner(p, v))
    bound = norm1(sub(ph, p)) * norm_inf(v) + mass * norm_inf(sub(vh, v))
    require(error <= bound, "output_bound")
    require(sum(p) == sum(ph) == mass > 0 and min(*p, *ph) >= 0, "simplex_mass")


def vector_checks():
    trials = 0
    for seed in SEEDS:
        r = random.Random(seed)
        for n in range(9):
            q, k, dq, dk = (tuple(F(r.randrange(-12, 13), r.randrange(1, 6))
                                  for _ in range(n)) for _ in range(4))
            s, qq, kk = inner(q, k), inner(q, q), inner(k, k)
            cross = sum((q[i]*k[j] - q[j]*k[i])**2
                        for i in range(n) for j in range(i + 1, n))
            require(cross >= 0 and s*s + cross == qq*kk, "lagrange")
            cs(s, q, k)
            require(abs(s) <= norm1(q)*norm_inf(k), "holder")
            require(norm1(q)**2 <= n*qq, "l1_l2")
            bq, bk, eq, ek = qq+1, kk+2, inner(dq, dq), inner(dk, dk)
            ceiling(s, bq, bk)
            for m in (1, 10, 1000, 10**6):
                qm = tuple(m*x for x in q)
                sm = inner(qm, k)
                require(sm == m*s and inner(qm, qm) == m*m*qq, "raw_scale")
                require(sm**2 * (qq*kk) == s**2 * (inner(qm, qm)*kk), "cancel")
            a, b, c = inner(q, dk), inner(dq, k), inner(dq, dk)
            change = inner(add(q, dq), add(k, dk))-s
            require(change == a+b+c, "bilinear")
            require(change**2 <= 3*(a*a+b*b+c*c), "three_squares")
            require(change**2 <= 3*(bq*ek+eq*bk+eq*ek), "qk_error")
            ke = inner(q, add(k, dk))-s
            require(ke == a and a*a <= bq*ek, "key_only")
            require(ek <= n*norm_inf(dk)**2 and a*a <= bq*n*norm_inf(dk)**2,
                    "coordinate_error")
            if n:
                p, ph = (tuple(F(r.randrange(1, 8)) for _ in q) for _ in range(2))
                mass = 13
                simplex_output(tuple(mass*x/sum(p) for x in p),
                               tuple(mass*x/sum(ph) for x in ph), k, add(k, dk), mass)
            trials += 1
    for bits in (1, 2, 3, 4, 8):
        for cap in (0, 7, 10**6):
            h = cap + 2
            m = (2**bits - 1)*h
            grid = range(-m, m+1, 2*h)
            require(len(grid) == 2**bits and m > cap and min(map(abs, grid)) == h > cap,
                    "midrise_zero_error")
            require(min(abs(1-c) for c in grid) == h-1 > cap, "midrise_unit_error")
    return trials


def layers_ok(indices):
    require(len(indices) == 7 and list(indices) == sorted(set(indices))
            and all(0 <= i < 28 for i in indices) and tuple(indices) == YARN, "layers")


def visible(glob, w, tq, tk):
    return tk <= tq and (glob or tq-tk < w)


def slots(length, w):
    return sum(length if i in YARN else min(length, w) for i in range(28))


def bits_used(policy, length, w):
    g, s = POLICIES[policy]
    return sum(sum(g)*length if i in YARN else sum(s)*min(length, w) for i in range(28))


def check_saving(claim, length, w):
    require(claim == 1 - F(slots(length, w), 28*length), "memory_saving")


def check_cheaper(claim, length, w):
    require(claim == (bits_used("mixed44_22", length, w) < bits_used("uniform33", length, w)),
            "sym_crossover")


def check_visibility(claim, glob, w, tq, tk):
    require(claim == visible(glob, w, tq, tk), "visibility")


def architecture():
    layers_ok(YARN)
    emb = 200029*2048
    projections = 2*2048*(24+8)*128
    ffn = 3*2048*8192
    norms = 2*2048 + 2*128
    block = projections+ffn+norms
    subtotal = emb + 28*block
    require((emb, block, subtotal, subtotal+2048) ==
            (409659392, 67113216, 2288829440, 2288831488), "parameters")
    for w in (0, 1, 2, 16, 2048):
        for l in sorted({0, 1, w//2, w, w+1, max(0, 3*w-1), 3*w, 3*w+1, 16*w}):
            h, f, z = slots(l, w), 28*l, min(l, w)
            require(h == 7*l + 21*z, "hybrid")
            require((h == f) == (l <= w), "short_context")
            require(l <= w or h < f, "strict_savings")
            require(not (l and w) or f < 4*h, "quarter_strict")
            require(l < w or 4*h-f == 84*w, "excess")
            u, sym, asym, low, base = (bits_used(p, l, w) for p in
                                       ("uniform33", "mixed44_22", "mixed42_22",
                                        "mixed32_22", "uniform32"))
            require((u, sym, asym, low, base) ==
                    (42*l+126*z, 56*l+84*z, 42*l+84*z, 35*l+84*z, 35*l+105*z), "bits")
            require(not l or (sym < u) == (l < 3*w), "below")
            require(l != 3*w or sym == u, "tie")
            require((u < sym) == (3*w < l), "above")
            require(not (l and w) or (asym < u and low < min(u, base)), "asymmetric")
        for den in (1, 3, 101):
            for l in (3*w*den, 3*w*den+1):
                require(4*den*(4*slots(l, w)-28*l) <= 4*28*l, "convergence")
        for tq, tk in ((w, 0), (w+9, 9), (2, 3), (w, w)):
            for glob in (True, False):
                check_visibility(tk in range(0 if glob else max(0, tq+1-w), tq+1),
                                 glob, w, tq, tk)
    lengths = (1024, 2048, 4096, 6144, 16384, 32768, 262144)
    rows = {}
    for l, ref in zip(lengths, ("1", "1", "5/8", "1/2", "11/32", "19/64", "131/512"),
                      strict=True):
        ratio = F(slots(l, 2048), 28*l)
        require(ratio == F(ref), "checkpoint")
        payload = {p: bits_used(p, l, 2048) for p in POLICIES if p != "FP64"}
        rows[str(l)] = {"slot_ratio": str(ratio), "saving": str(1-ratio),
                        "kv_bits_per_kv_channel": payload,
                        "payload_bytes_excluding_metadata": {p: v*128 for p, v in payload.items()}}
    return {"embedding": emb, "per_layer": block, "embedding_plus_blocks": subtotal,
            "final_norm": 2048, "parameters": subtotal+2048, "yarn": YARN, "swa": 21,
            "hidden": 2048, "intermediate": 8192, "query_heads": 24, "kv_heads": 8,
            "head_dim": 128, "vocab": 200029, "tied_embeddings": True,
            "original_context": 2048, "max_position_embeddings": 32768, "yarn_factor": 16,
            "checkpoints_W2048": rows}


def controls():
    probes = (
        ("cauchy_schwarz", cs, (2, (1,), (1,))),
        ("normalized_ceiling", ceiling, (inner((10000,), (1,)), 1, 1)),
        ("layers", layers_ok, ((*YARN[:-1], 28),)),
        ("memory_saving", check_saving, (F(1, 2), 1024, 2048)),
        ("sym_crossover", check_cheaper, (True, 32768, 2048)),
        ("visibility", check_visibility, (True, False, 16, 17, 1)),
        ("output_bound", simplex_output, ((1,), (2,), (0,), (1,), 1)),
    )
    caught = []
    for label, fn, args in probes:
        try:
            fn(*args)
        except Rejected as e:
            require(e.args == (label,), "wrong rejection: " + label)
            caught.append(label)
        else:
            raise Rejected("control survived: " + label)
    return caught


def sha(data):
    return hashlib.sha256(data).hexdigest()


def uncomment(s):
    """Erase nested Lean comments, preserving line and token boundaries."""
    chunks, depth = [], 0
    for line in s.splitlines():
        out, i = [], 0
        while i < len(line):
            if line.startswith("/-", i):
                depth += 1
                out.append(" ")
                i += 2
            elif depth and line.startswith("-/", i):
                depth -= 1
                i += 2
            elif depth:
                i += 1
            elif line.startswith("--", i):
                break
            else:
                out.append(line[i])
                i += 1
        chunks.append("".join(out))
    require(depth == 0, "unterminated comment")
    return "\n".join(chunks)


def audit(source, driver, log):
    banned = (r"\b(?:sorry|admit|axiom|native_decide|partial|unsafe|implemented_by|extern|"
              r"Classical\.choice|Lean\.ofReduceBool|Lean\.trustCompiler|sorryAx)\b")
    require(not re.search(banned, source + "\n" + driver), "banned Lean token")
    cert = uncomment(source)
    require(not re.search(r"\b(?:private|import|opaque|example|axioms|constant|elab|macro|"
                          r"syntax|declare_syntax_cat|mutual|include_str|include_bin)\b|"
                          r"^\s*(?:#|@\[)", cert, re.M), "unexpected Lean command")
    names = []
    for line in cert.splitlines():
        if re.search(r"\b(?:lemma|theorem)\b", line):
            decl = re.match(r"^(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)\b", line)
            require(decl is not None, "unsupported theorem syntax")
            names.append("W10." + decl[1])
    require(re.findall(r"^\s*namespace\s+(\S+)", cert, re.M) == ["W10"], "namespace")
    require(names and len(set(names)) == len(names), "empty or duplicate declarations")
    lines = [l.strip() for l in uncomment(driver).splitlines() if l.strip()]
    require(lines[:1] == ["import SWAYaRNQKNormCert"] and
            sorted(lines[1:]) == sorted("#print axioms " + n for n in names), "driver coverage")
    found = {}
    for line in log.splitlines():
        entry = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|"
                             r"depends on axioms: \[([^\]]*)\])", line)
        require(entry is not None and entry[1] not in found, "malformed axiom log")
        deps = entry[2].split(", ") if entry[2] else []
        require(set(deps) <= {"propext", "Quot.sound"}, "disallowed axiom")
        found[entry[1]] = deps
    require(found.keys() == set(names), "log coverage")
    return {"public_theorems": len(names), "axiom_free": sum(not v for v in found.values()),
            "dependent": {k: v for k, v in found.items() if v},
            "sha256": {n: sha(text.encode()) for n, text in
                       (("certificate", source), ("driver", driver), ("log", log))}}


def coverage():
    return audit(*((ROOT / name).read_bytes().decode("utf-8") for name in
                   ("SWAYaRNQKNormCert.lean", "VerifyAxioms.lean", "axioms.log")))


def rms(x):
    factor = math.sqrt(len(x) / math.sumprod(x, x))
    return tuple(t*factor for t in x)


def quant(rows, bits, group=8):
    """Endpoint grid per contiguous group of rows; zero blocks remain zero."""
    out = []
    levels = (1 << bits)-1
    for i in range(0, len(rows), group):
        block = rows[i:i+group]
        peak = max(max(map(abs, row)) for row in block)
        if not peak:
            out.extend(block)
            continue
        scale = levels/(2*peak)
        grid = tuple((2*j-levels)*(peak/levels) for j in range(levels+1))
        out.extend(tuple(grid[round(x*scale+levels/2)] for x in row) for row in block)
    return out


def scores(q, keys, gain):
    scale = gain/math.sqrt(len(q))
    return [math.sumprod(q, k)*scale for k in keys]


def attention(logits, value_columns):
    peak = max(logits)
    centered = [x-peak for x in logits]
    exps = list(map(math.exp, centered))
    total = sum(exps)
    p = [x/total for x in exps]
    return (p, centered, math.log(total), [math.sumprod(p, col) for col in value_columns])


def energy(x):
    return math.sumprod(x, x)


class Moments:
    def __init__(self):
        self.queries = self.logits = 0
        self.mae = self.worst = self.tv = self.kl = 0.0
        self.signal = self.noise = self.hits = 0.0

    def ingest(self, observation):
        count, absolute, worst, tv, kl, signal, noise, hit = observation
        self.queries += 1
        self.logits += count
        self.mae += absolute
        self.worst = max(worst, self.worst)
        self.tv += tv
        self.kl += kl
        self.signal += signal
        self.noise += noise
        self.hits += hit

    def result(self, retrieval=False):
        out = {"queries": self.queries, "logits": self.logits,
               "logit_mae": round(self.mae/self.logits, 8),
               "max_logit_error": round(self.worst, 8),
               "tv": round(self.tv/self.queries, 8), "kl_nats": round(self.kl/self.queries, 8),
               "output_sqnr_db": (round(10*math.log10(self.signal/self.noise), 8)
                                  if self.noise else None)}
        if retrieval:
            out["top1"] = round(self.hits/self.queries, 8)
        return out


def observation(raw, ref, approx, trial, target=None):
    p, c, z, v = ref
    ph, ch, zh, vh = trial
    errs = [abs(a-b) for a, b in zip(raw, approx, strict=True)]
    tv = .5*sum(abs(a-b) for a, b in zip(p, ph, strict=True))
    kl = math.sumprod(p, [a-b for a, b in zip(c, ch, strict=True)]) + (zh-z)
    require(kl >= -1e-10 and 0 <= tv <= 1+1e-12, "probability divergence")
    top = max(approx)
    hit = (1/approx.count(top) if target is not None and
           target >= 0 and approx[target] == top else 0.)
    return (len(p), sum(errs), max(errs), tv, max(kl, 0.), energy(v),
            energy([a-b for a, b in zip(v, vh, strict=True)]), hit)


def keyed(rows, retrieval=False):
    tree = {}
    for key, stats in sorted(rows.items()):
        node = tree
        for field in key[:-1]:
            node = node.setdefault(str(field), {})
        node[str(key[-1])] = stats.result(retrieval)
    return tree


def gaussian(r):
    return tuple(r.gauss(0., 1.) for _ in range(D))


def exp_a():
    rows = defaultdict(Moments)
    for seed in SEEDS:
        for layer in range(28):
            r = random.Random(100000*seed+layer)
            global_layer = layer in YARN
            n = max(CONTEXTS) if global_layer else WINDOW
            x, wq = gaussian(r), [gaussian(r) for _ in range(D)]
            keys, vals = ([gaussian(r) for _ in range(n)] for _ in range(2))
            # One radial outlier per eight cache entries. All runs share directions.
            strength = [0.]*n
            for i in range(0, n, 8):
                strength[i+r.randrange(8)] = min(1., r.paretovariate(1.5)/3)
            strength[strength.index(max(strength))] = 1.
            by_span = defaultdict(list)
            for l in CONTEXTS:
                by_span[min(l, n)].append(l)
            vbank = {b: quant(vals, b) if b else vals for b in (0, 2, 3, 4)}
            columns = {(b, span): list(zip(*v[-span:], strict=True))
                       for b, v in vbank.items() for span in by_span}
            qbank = {b: tuple(math.sumprod(x, col)/math.sqrt(D) for col in
                              (quant(wq, b, D) if b else wq)) for b in (0, 2, 3, 4)}
            for m in (1, 10, 50, 200):
                scaled = [tuple((1+(m-1)*s)*t for t in k)
                          for k, s in zip(keys, strength, strict=True)]
                for normed in (False, True):
                    kb = list(map(rms, scaled)) if normed else scaled
                    qb = {b: rms(q) if normed else q for b, q in qbank.items()}
                    ref_scores = scores(qb[0], kb, 1)
                    refs = {span: attention(ref_scores[-span:], columns[0, span])
                            for span in by_span}
                    for b in (2, 3, 4):
                        kquant = quant(kb, b)
                        for mode, k, qbits, vbits in (("kv", kquant, 0, b),
                                                      ("weight", kb, b, 0),
                                                      ("joint", kquant, b, b)):
                            approx = scores(qb[qbits], k, 1)
                            for span, lengths in by_span.items():
                                a, ref = approx[-span:], ref_scores[-span:]
                                obs = observation(ref, refs[span], a,
                                                  attention(a, columns[vbits, span]))
                                for l in lengths:
                                    rows[l, m, "rms" if normed else "raw", mode, b].ingest(obs)
    return keyed(rows)


def exp_b():
    rows = defaultdict(Moments)
    paired = defaultdict(Moments)
    for seed in SEEDS:
        for layer in range(28):
            r = random.Random(100000*seed+1000+layer)
            glob = layer in YARN
            bank = [rms(gaussian(r)) for _ in range(max(CONTEXTS))]
            # The early pair and each suffix pair are different unit-RMS keys
            # with a close competitor. Queries do not depend on the bit policy.
            for target, competitor in [(0, 1)] + [(l-1, l-2) for l in CONTEXTS]:
                bank[competitor] = rms(tuple(a+.35*b for a, b in
                                             zip(bank[target], gaussian(r), strict=True)))
            values = [tuple(r.choice((-1, 1))*r.uniform(.8, 1.) for _ in range(D))
                      for _ in bank]
            keys = {b: quant(bank, b) if b else bank for b in (0, 2, 3, 4)}
            vs = {b: quant(values, b) if b else values for b in (0, 2, 3, 4)}
            for l in CONTEXTS:
                start = 0 if glob else max(0, l-WINDOW)
                columns = {b: list(zip(*v[start:l], strict=True)) for b, v in vs.items()}
                for task, t in (("prefix", 0), ("local", l-1)):
                    logits = {b: scores(bank[t], k[start:l], 4) for b, k in keys.items()}
                    ref = attention(logits[0], columns[0])
                    cache = {}
                    for policy, alloc in POLICIES.items():
                        k, v = alloc[0 if glob else 1]
                        if (k, v) not in cache:
                            cache[k, v] = observation(logits[0], ref, logits[k],
                                                      attention(logits[k], columns[v]), t-start)
                        obs = cache[k, v]
                        group = "global" if glob else "swa"
                        rows[l, task, group, policy].ingest(obs)
                        rows[l, task, "all", policy].ingest(obs)
                        if l == 128 and ((glob and task == "prefix") or
                                         (not glob and task == "local")):
                            paired[seed, task, policy].ingest(obs)
    return keyed(rows, True), keyed(paired, True)


def report(inventory, back, exact, r5, a, b, paired):
    return {"format": "w10.v1", "audit": inventory, "architecture": back,
            "exact_vector_trials": exact, "r5_rejected": r5,
            "design": {"seeds": SEEDS, "contexts": CONTEXTS, "d_head": D, "window": WINDOW,
                       "model": "Independent last-query probes for each layer mask; no stack, rotary phases or trained weights.",
                       "a": "Gaussian K,V and dense Gaussian Q projection. Fixed query; vary suffix length. Group-of-8 endpoint KV grids; per-matrix weight grid. RMS unit gain, zero epsilon. M scales sparse key radii, not directions.",
                       "b": "Target-key query; near-direction competitor; near-binary signed values; unit RMS and gain 4 on scaled dot. Prefix target 0; local target L-1. Quantization groups align to context boundaries.",
                       "metrics": "MAE per visible logit; TV and forward KL per query against mask-matched FP64. SQNR = 10 log10(sum signal energy / sum squared output error), null = exact. Top1 uses equal shares for ties; masked needle gets zero."},
            "exp_a": a, "exp_b": b, "exp_b_seed_L128": paired,
            "exp_c": {"short_saving": str(1-F(slots(16, 16), 28*16)),
                      "cost_per_W_at_16W": {p: bits_used(p, 16, 1) for p in POLICIES
                                            if p != "FP64"},
                      "symmetric_16W_relative_premium": str(
                          F(bits_used("mixed44_22", 256, 16), bits_used("uniform33", 256, 16))-1),
                      "local_L128": {p: b["128"]["local"]["swa"][p]
                                     for p in ("uniform33", "mixed42_22")}}}


def study():
    return report(coverage(), architecture(), vector_checks(), controls(), exp_a(), *exp_b())


def serialize(data):
    return (json.dumps(data, sort_keys=True, indent=2, allow_nan=False)+"\n").encode()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true", help="recompute and compare every byte")
    group.add_argument("--write", action="store_true", help="write the canonical JSON")
    args = cli.parse_args()
    payload = serialize(study())
    path = ROOT / "w10_results.json"
    if args.check:
        require(path.read_bytes() == payload, "results differ")
    elif args.write:
        path.write_bytes(payload)
    else:
        sys.stdout.buffer.write(payload)
        return
    print(f"W10 {sha(payload)} {len(payload)} bytes")


if __name__ == "__main__":
    main()
