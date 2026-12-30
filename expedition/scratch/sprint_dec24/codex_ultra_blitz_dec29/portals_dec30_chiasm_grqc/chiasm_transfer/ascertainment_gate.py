"""EXP-LPI432B. Stdlib-only replay. Run with python -I -B ascertainment_gate.py."""
import csv
import gzip
import hashlib
import io
import json
import math
import re
import struct
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
ASTRA = HERE.parents[1] / "astra58_gpu_prompt_cascade_512k"
MANIFEST = '6d3726ede9504da02989a52fe8ed779b274be0540a5673daf14c2dbc663f483b'
BANKS = {"OOD-37": "ood", "OOD-55": "fresh", "OOD-58": "new"}
SEEDS = (24017, 24043, 24089)
ARM = "PROMPT-VERIFIED-CASCADE"
Y = "ARN"
CELLS = ("write", "past", "strong", "weak")
RISK, GAIN = Q(1, 100), Q(1, 5)
MODES = ("primary", "map", "unselected", "pooled_errors")


def check(ok, why):
    if not ok:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def normalize(d):
    z = sum(d.values())
    check(z > 0 and min(d.values()) >= 0, "invalid probability masses")
    return {k: Q(v, z) for k, v in d.items()}


class Score(NamedTuple):
    f: float
    t: float
    u: float

    @property
    def passes(self):
        return self.f >= -1.5

    @property
    def locked(self):
        return "N" if not self.passes else ("A" if self.t >= 5.75 else "R")


@dataclass(frozen=True)
class Row:
    y: str
    score: Score | None
    seed: int
    index: int
    logs: tuple | None = None

    @property
    def selected(self):
        return self.score is not None and self.score.passes

    @property
    def base(self):
        return self.score.locked if self.score is not None else "N"


def unpack(text, ptr, tape):
    # Text is used solely for the original tape lookup. Never returned to fit().
    x, _, y, _, bits = ptr
    if not y or struct.unpack("<f", struct.pack("<I", bits))[0] < 0:
        return None, None
    names = {i.to_bytes(8, "little").rstrip(b"\0").decode("ascii"): alias
             for i, alias in ((x, "Alice"), (y, "Bob"))}
    key = re.sub("[A-Za-z]+", lambda m: names.get(m[0], m[0]), text)
    a, n, r = tape[key]
    check(all(math.isfinite(z) and z <= 0 for z in (a, n, r))
          and abs(sum(map(math.exp, (a, n, r))) - 1) < 1e-9, "raw probability")
    f = max(a, r) + math.log1p(math.exp(-abs(a-r))) - n
    return Score(f, a-r, a-n), (a, n, r)


def main_row(d):
    return d["model"] == "instruct" and d["arm"] == ARM and d["split"] == "main"


def load_tapes(root=ASTRA):
    manifest = (root / "SHA256SUMS").read_bytes()
    check(digest(manifest) == MANIFEST, "release manifest")
    hashes = dict(reversed(line.split("  ", 1)) for line in manifest.decode().splitlines())
    used = {}

    def read(name):
        b = (root / name).read_bytes()
        check(digest(b) == hashes[name], "input digest " + name)
        used[name] = hashes[name]
        return gzip.decompress(b) if name.endswith(".gz") else b

    lock = json.loads(read("LOCK.json"))
    check(lock["arm"] == ARM and lock["fits"][ARM]["thresholds"] == [-1.5, 5.75], "lock")
    groups = defaultdict(list)
    for d in csv.DictReader(io.StringIO(read("PREDICTIONS.csv.gz").decode())):
        if main_row(d):
            groups[d["bank"], int(d["seed"])].append(d)
    check(set(groups) == {(b, s) for b in BANKS for s in SEEDS}, "bank/seed coverage")
    out = {b: [] for b in BANKS}
    for bank, part in BANKS.items():
        for seed in SEEDS:
            data = json.loads(read(f"raw/{part}{seed}.data.gz"))
            rows = groups[bank, seed]
            check(len(rows) == (912 if part == "ood" else 576), "main coverage")
            for i, d in enumerate(rows):
                score, logs = unpack(d["text"], data["ptr"][i], data["prompts"][ARM])
                row = Row(d["gold"], score, seed, i, logs)
                check(row.y in tuple(Y) and row.base == d["prediction"], "prediction")
                check(int(d["proposed"]) == int(score is not None), "pointer replay")
                check((float(d["F"]) if d["F"] else None) == (score.f if score else None), "F")
                check((float(d["T"]) if d["T"] else None) == (score.t if row.selected else None), "T")
                out[bank].append(row)
    pooled = {d["bank"]: d for d in csv.DictReader(io.StringIO(read("POOLED.csv").decode()))
              if main_row(d)}
    for b, rows in out.items():
        counts = Counter(r.y + r.base for r in rows)
        check(all(counts[y+z] == int(pooled[b][y+z]) for y in Y for z in Y), "confusion")
        check(proposed_n(rows) == int(pooled[b]["proposed_N"]), "risk denominator")
    return out, used


def proposed_n(rows):
    return sum(r.y == "N" and r.score is not None for r in rows)


def cutoff(rows):
    # Strict comparison to the first excluded order statistic keeps ties intact.
    room = int(RISK * proposed_n(rows)) - sum(r.y == "N" and r.base == "A" for r in rows)
    scores = sorted((r.score.u for r in rows if r.y == "N" and r.base == "R"
                     and r.score.t >= 0), reverse=True)
    if room < 0:
        return False, None
    return True, scores[room] if room < len(scores) else None


def cell(s, cut):
    check(s.passes, "not selected")
    if s.locked == "A":
        return "write"
    if s.t < 0:
        return "past"
    return "strong" if cut is None or s.u > cut else "weak"


@dataclass
class Gate:
    sources: dict
    cut: float | None
    enabled: bool
    prior: dict
    survival: dict
    conditional: dict
    counts: dict
    likelihood: dict

    def posterior(self, k, mode="primary"):
        check(mode in MODES, "unknown gate")
        prior = self.prior if mode == "unselected" else self.conditional
        weights = {}
        if mode == "pooled_errors":
            # Equal A/R mistake rate, fair coin for N. Keep refinement given R.
            mistakes = sum(self.counts["A"][z] for z in CELLS[1:]) + self.counts["R"]["write"]
            total = sum(sum(self.counts[y].values()) for y in "AR")
            err = Q(2*mistakes+1, 2*total+2)
        for y in Y:
            p = self.likelihood[y]
            p_r = sum(p[z] for z in CELLS[1:])
            vote = p_r if k != "write" else 1-p_r
            within = p[k]/vote
            if mode == "pooled_errors":
                vote = Q(1, 2) if y == "N" else (1-err if (y == "A") == (k == "write") else err)
            weights[y] = prior[y] * vote * within
        return normalize(weights)

    def table(self, mode="primary"):
        out = {}
        for k in CELLS:
            p = self.posterior(k, mode)
            allow = mode == "map" or (self.enabled and k in ("write", "strong"))
            out[k] = max("NRA" if allow else "NR", key=p.get)
        return out


def decide(s, cut, table):
    if s is None or not s.passes:
        return "N"
    return table[cell(s, cut)]


def fit(train):
    cuts = {b: cutoff(rows) for b, rows in train.items()}
    cut = max((v for _, v in cuts.values() if v is not None), default=None)
    rows = [r for bank in train.values() for r in bank]
    n = Counter(r.y for r in rows)
    m = Counter(r.y for r in rows if r.selected)
    check(all(n[y] > 0 for y in Y), "class missing")
    pi = normalize({y: n[y] for y in Y})
    survival = {y: Q(m[y], n[y]) for y in Y}
    prior_s = normalize({y: pi[y] * survival[y] for y in Y})
    check(all(prior_s[y] == Q(m[y], sum(m.values())) for y in Y), "selection identity")
    hist = Counter((r.y, cell(r.score, cut)) for r in rows if r.selected)
    counts = {y: {k: hist[y, k] for k in CELLS} for y in Y}
    likelihood = {y: {k: Q(2*hist[y, k]+1, 2*m[y]+len(CELLS)) for k in CELLS} for y in Y}
    check(all(sum(p.values()) == 1 and min(p.values()) > 0 for p in likelihood.values()), "channel normalization")
    gate = Gate(cuts, cut, all(ok for ok, _ in cuts.values()), pi, survival, prior_s, counts, likelihood)
    for k in CELLS:
        joint = normalize({y: pi[y] * survival[y] * likelihood[y][k] for y in Y})
        check(gate.posterior(k) == joint, "double counted selection")
    table = gate.table()
    for bank in train.values():
        fp = sum(r.y == "N" and decide(r.score, cut, table) == "A" for r in bank)
        check(fp <= RISK * proposed_n(bank), "source risk")
    return gate


def train_fold(banks, held):
    check(set(banks) == set(BANKS) and held in BANKS, "LOCO inventory")
    return fit({b: banks[b] for b in BANKS if b != held})


def passes(gain, risk):
    return gain >= GAIN and risk <= RISK


def measures(rows, predictions):
    c = Counter(r.y + p for r, p in zip(rows, predictions, strict=True))
    n = Counter(r.y for r in rows)
    m = Counter(r.y for r in rows if r.selected)
    base = sum(r.y == "A" and r.base == "A" for r in rows)
    gain, risk = Q(c["AA"]-base, n["A"]), Q(c["NA"], proposed_n(rows))
    return dict(cm={y+z: c[y+z] for y in Y for z in Y}, recall=Q(c["AA"], n["A"]),
                gain=gain, risk=risk, risk_all=Q(c["NA"], n["N"]),
                risk_selected=Q(c["NA"], m["N"]) if m["N"] else None,
                recall_selected=Q(c["AA"], m["A"]), passed=passes(gain, risk))


def populations(rows):
    return {y: dict(total=sum(r.y == y for r in rows),
                    proposed=sum(r.y == y and r.score is not None for r in rows),
                    selected=sum(r.y == y and r.selected for r in rows),
                    locked_R=sum(r.y == y and r.base == "R" for r in rows)) for y in Y}


def evaluate(rows, gate):
    result = {"population": populations(rows), "locked": measures(rows, [r.base for r in rows]),
              "fit": vars(gate), "posterior": {k: gate.posterior(k) for k in CELLS},
              "p_R_given_selected": {y: 1-gate.likelihood[y]["write"] for y in Y}}
    for mode in MODES:
        table = gate.table(mode)
        preds = [decide(r.score, gate.cut, table) for r in rows]
        result[mode] = dict(table=table, **measures(rows, preds))
    result["by_seed"] = {}
    table = gate.table()
    for seed in SEEDS:
        part = [r for r in rows if r.seed == seed]
        result["by_seed"][seed] = measures(part, [decide(r.score, gate.cut, table) for r in part])
    return result


def serialize(obj):
    return (json.dumps(obj, default=str, sort_keys=True, indent=2, allow_nan=False)+"\n").encode()


# The following functions use evaluation labels for bounds only. They never feed fit().
def atoms(rows, feature):
    hist = defaultdict(Counter)
    for r in rows:
        hist[feature(r)][r.y] += 1
    return hist


def lr_key(a, b):
    # Infinity in the first group. Ignore atoms with zero mass in both classes.
    return (b == 0, Q(a, b) if b else Q(0))


def curve(hist, neg, oracle, writer, key):
    groups = defaultdict(lambda: [0, 0])
    for value, counts in hist.items():
        a, b = counts["A"], sum(counts[y] for y in neg)
        if a + b:
            rank = lr_key(a, b) if oracle else value
            groups[rank][0] += a
            groups[rank][1] += b
    pos, other = map(sum, zip(*groups.values()))
    check(pos and other, "empty ROC class")
    tp = fp = twice = 0
    ap = Q(0)
    best_accuracy_errors = pos
    writer.writerow([*key, "origin", 0, 0, 0, 0, ""])
    for rank in sorted(groups, reverse=True):
        a, b = groups[rank]
        twice += a * (2*(other-fp)-b)
        tp += a
        fp += b
        precision = Q(tp, tp+fp)
        ap += Q(a, pos) * precision
        best_accuracy_errors = min(best_accuracy_errors, pos-tp+fp)
        label = ("inf" if rank[0] else str(rank[1])) if oracle else rank
        writer.writerow([*key, label, tp, fp, Q(tp, pos), Q(fp, other), precision])
    return dict(positive=pos, negative=other, auc=Q(twice, 2*pos*other),
                average_precision=ap, min_errors=best_accuracy_errors)


def budget_ceiling(hist, budget):
    # A vs N, with no charge for R. Deterministic 0/1 knapsack on tied atoms,
    # plus the fractional (randomized Neyman-Pearson) upper envelope.
    dp = [0]*(int(budget)+1)
    items = [(h["A"], h["N"]) for h in hist.values() if h["A"]]
    remaining, fractional = budget, Q(0)
    for a, n in sorted(items, key=lambda pair: lr_key(*pair), reverse=True):
        for i in range(int(budget), n-1, -1):
            dp[i] = max(dp[i], dp[i-n]+a)
        take = min(remaining, n)
        fractional += a*Q(take, n) if n else a
        remaining -= take
    check(dp[-1] <= fractional, "NP relaxation")
    return dict(deterministic_AA=dp[-1], randomized_AA=fractional)


def rectangle(rows, fixed_f):
    # Every upper-right rectangle on selected data has an equivalent endpoint
    # at observed margins, or selects nothing.
    budget = RISK * proposed_n(rows)
    candidates = Counter((r.score.f, r.score.t, r.y) for r in rows if r.selected)
    best = (0, 0, 0, -1.5, None)
    for f in [-1.5] if fixed_f else sorted({f for f, _, _ in candidates}):
        bins = defaultdict(Counter)
        for (u, t, y), n in candidates.items():
            if u >= f:
                bins[t][y] += n
        c = Counter()
        for t in sorted(bins, reverse=True):
            c.update(bins[t])
            if c["N"] > budget:
                break
            point = c["A"], -c["N"], -c["R"], f, t
            if point[:3] > best[:3]:
                best = point
    a, n, r, f, t = best
    return dict(AA=a, NA=-n, RA=-r, f=f, t=t)


def obstruction(name, rows, writer):
    selected = [r for r in rows if r.selected]
    proposed = [r for r in rows if r.score is not None]
    out = {}
    for label, data, feature in (
        ("selected_T", selected, lambda r: r.score.t),
        ("selected_U", selected, lambda r: r.score.u),
        ("selected_FT", selected, lambda r: r.score[:2]),
        ("proposed_T", proposed, lambda r: r.score.t),
        ("proposed_FT", proposed, lambda r: r.score[:2]),
        ("proposed_logs", proposed, lambda r: r.logs),
    ):
        hist = atoms(data, feature)
        err = sum(sum(h.values())-max(h.values()) for h in hist.values())
        d = dict(atoms=len(hist), mixed=sum(len(h)>1 for h in hist.values()),
                 three_way_errors=err, budget=budget_ceiling(hist, RISK * proposed_n(rows)))
        for neg in ("R", "N", "RN"):
            for mode in (("rank", "lr") if label.endswith(("_T", "_U")) else ("lr",)):
                key = [name, label, "A_vs_"+neg, mode]
                d[neg+"_"+mode] = curve(hist, neg, mode == "lr", writer, key)
        out[label] = d
    out["T_gap"] = [max(r.score.t for r in selected if r.y == "R"),
                    min(r.score.t for r in selected if r.y == "A")]
    out["T_only"] = rectangle(rows, True)
    out["FT_rectangle"] = rectangle(rows, False)
    out["forced_A_misses"] = sum(r.y == "A" and not r.selected for r in rows)
    out["forced_R_misses"] = sum(r.y == "R" and not r.selected for r in rows)
    # Two post-hoc witnesses, never used to claim transfer.
    for f, t in [(-1.5, 4.6), (2.5, 1.0)]:
        pred = ["N" if not r.selected else "A" if r.score.f >= f and r.score.t >= t
                else "R" if r.score.t < t else "N" for r in rows]
        out[f"witness_F{f}_T{t}"] = measures(rows, pred)
    return out


def csv_buffer(header):
    stream = io.StringIO()
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(header.split())
    return stream, writer


def common_oracle(banks, axis):
    """A single pair of thresholds, maximizing worst absolute gain with separate budgets."""
    base = [sum(r.y == "A" and r.base == "A" for r in rows) for rows in banks.values()]
    den = [sum(r.y == "A" for r in rows) for rows in banks.values()]
    caps = [int(RISK * proposed_n(rows)) for rows in banks.values()]
    data = Counter((i, r.y, getattr(r.score, axis), r.score.t)
                   for i, rows in enumerate(banks.values()) for r in rows if r.selected)
    best, result = None, None
    for x in sorted({x for _, _, x, _ in data}):
        bins = defaultdict(list)
        for (i, y, v, t), n in data.items():
            if v >= x:
                bins[t].append((i, y, n))
        counts = [Counter() for _ in banks]
        for t in sorted(bins, reverse=True):
            for i, y, n in bins[t]:
                counts[i][y] += n
            if any(c["N"] > lim for c, lim in zip(counts, caps, strict=True)):
                break
            gains = [Q(c["A"]-a, d) for c,a,d in zip(counts,base,den,strict=True)]
            key = (min(gains), sum(c["A"] for c in counts), -sum(c["N"]+c["R"] for c in counts))
            if best is None or key > best:
                best = key
                result = dict(axis=axis, threshold=x, T=t, worst_gain=key[0],
                              writes={b:{y:c[y] for y in Y} for b,c in zip(banks,counts,strict=True)})
    return result


def run():
    banks, used = load_tapes()
    results = {}
    tape, calls = csv_buffer("bank seed index y proposed selected F T U locked cell primary")
    for held, rows in banks.items():
        gate = train_fold(banks, held)
        results[held] = evaluate(rows, gate)
        table = gate.table()
        for r in rows:
            s = r.score
            calls.writerow([held, r.seed, r.index, r.y, int(s is not None), int(r.selected),
                            *(s or ("", "", "")), r.base, cell(s, gate.cut) if r.selected else "",
                            decide(s, gate.cut, table)])
    overall = all(result["primary"]["passed"] for result in results.values())
    curves, writer = csv_buffer("bank feature contrast ordering threshold TP FP TPR FPR precision")
    pooled = [r for data in banks.values() for r in data]
    bounds = {name: obstruction(name, rows, writer)
              for name, rows in (banks | {"pooled": pooled}).items()}
    for b, rows in banks.items():
        cut = results[b]["fit"]["cut"]
        h = atoms([r for r in rows if r.selected], lambda r: cell(r.score, cut))
        bounds[b]["coarsened"] = dict(counts={k: {y: h[k][y] for y in Y} for k in CELLS},
            budget=budget_ceiling(h, RISK * proposed_n(rows)),
            R_lr=curve(h, "R", True, writer, [b, "coarsened", "A_vs_R", "lr"]),
            N_lr=curve(h, "N", True, writer, [b, "coarsened", "A_vs_N", "lr"]))
    report = dict(inputs=used, folds=results, confirmed=overall, diagnostics=bounds,
                  common_oracles={k:common_oracle(banks,k) for k in ("f","u")})
    return {"REPLAY.json": serialize(report), "DECISIONS.csv": tape.getvalue().encode(),
            "ROC_PR.csv": curves.getvalue().encode()}


if __name__ == "__main__":
    for filename, payload in run().items():
        (HERE / filename).write_bytes(payload)
        print(digest(payload), filename)
