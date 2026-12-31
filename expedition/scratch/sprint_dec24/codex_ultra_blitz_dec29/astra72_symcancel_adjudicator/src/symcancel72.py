"""Exact symmetry operators, immutable provenance queries and sealed tape replay.

Inference consumes only Graph and parsed query. Fixture annotations are for audit.
No neural backend is imported here. Edges keep the original six-field wire format.
"""
import csv
import hashlib
import itertools
import json
import math
import os
import re
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from types import MappingProxyType
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT.parent / "astra70_prov_graph_lazy_adjudication"
MANIFEST = "5a863d840264ea3782ee2984da0eb5c78cb3edb60859dc5172d2ac1e63cc7a90"
REG70 = "f0d4a013b7974e4767247ba05d1b60f5b500e8bf67c390c2ddadbdcf75144caf"
GUARD = Path.home() / "Projects/expedition/scripts/host_resource_guard.py"
DOC, OOD = "DOC-FRAME-72", "OOD-58"
SHORT = ("T1", "T2", "T3")
LENGTHS = (16384, 65536, 131072, 262144, 524288)
WRITE, RETRACT, IGNORE = ACTIONS = ("BINDING_WRITE", "BINDING_RETRACT", "NONBINDING")
NONE = "NONE"
C3 = ((0, 1, 2), (1, 2, 0), (2, 0, 1))  # class -> letter index
K4 = ((0, 0), (0, 1), (1, 0), (1, 1))  # presentation reversal, label reversal
S1, FIXED = "S1-ISO-SYMCANCEL", "S1-UNBALANCED"
S2, S3, NULL = "S2-PAIRWISE-ANTISYM", "S3-HYBRID-GRAPH", "Scrambled_Null"


def need(ok, why):
    if not ok:
        raise ValueError(why)


def cpu_only():
    os.environ.setdefault("CUDA_VISIBLE_DEVICES", "")
    need(os.environ["CUDA_VISIBLE_DEVICES"] == "", "CPU phase requires hidden devices")
    os.environ["HF_HUB_OFFLINE"] = "1"
    os.environ.setdefault("RAYON_NUM_THREADS", "2")
    sys.dont_write_bytecode = True
    forbidden = {"torch", "pynvml", "cuda", "triton", "transformers", "cupy"}
    need(not forbidden.intersection(sys.modules), "accelerator library imported")

    class Block:
        def find_spec(self, fullname, path=None, target=None):
            if fullname.split(".")[0] in forbidden:
                raise RuntimeError("CPU-only process blocked " + fullname)
            return None
    sys.meta_path.insert(0, Block())


def sha(path):
    with Path(path).open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def encode(data):
    return (json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()


def dump(path, data, exclusive=False):
    with Path(path).open("xb" if exclusive else "wb") as out:
        out.write(encode(data))


def pin(v):
    return hashlib.sha256(json.dumps(v, sort_keys=True, separators=(",", ":"),
                                     allow_nan=False).encode()).hexdigest()


def weight_files():
    exts = ".pt .pth .bin .safetensors .ckpt .onnx .pkl .npz .npy .gguf .h5 .weights".split()
    return sorted(str(p.relative_to(ROOT)) for p in ROOT.rglob("*")
                  if p.suffix.lower() in exts and p.is_file())


def check_manifest(root, expected, count):
    path = root / "SHA256SUMS.txt"
    need(sha(path) == expected, "manifest digest")
    entries = set()
    for line in path.read_text().splitlines():
        h, name = line.split("  ", 1)
        need(name not in entries and (root / name).resolve().is_relative_to(root), "manifest path")
        need(sha(root / name) == h, "archive file " + name)
        entries.add(name)
    need(len(entries) == count, "manifest coverage")


def archive():
    sys.dont_write_bytecode = True
    check_manifest(ARCHIVE, MANIFEST, 43)
    path = ARCHIVE / "PREREGISTRATION.json"
    need(sha(path) == REG70, "registration digest")
    reg = json.loads(path.read_bytes())
    for name, digest in reg["inputs"].items():
        need(sha(ARCHIVE / name) == digest, "historical file " + name)
    need(sha(GUARD) == reg["guard_sha"], "host guard")
    sys.path.insert(0, str(ARCHIVE))
    import fixtures70 as f
    need(f.MODEL == reg["encoder"] and list(f.LENGTHS) == list(LENGTHS), "archive identity")
    for seed in f.SEEDS:
        need(reg["doc"][str(seed)] == dict(cases=pin(f.doc_cases(seed)),
                                          text=pin(f.doc_text(seed))), "DOC generation")
    return f


def rational_rows(rows, n, k):
    need(len(rows) == n and all(len(v) == k for v in rows), "orbit dimensions")
    need(all(isinstance(x, (int, Fraction)) or (isinstance(x, float) and math.isfinite(x))
             for v in rows for x in v), "invalid score")
    return [tuple(map(Fraction, row)) for row in rows]


def cyclic(rows, fixed=False):
    """Rows are full-vocabulary log probabilities indexed by letter. No binary float reductions."""
    maps = C3[:1] if fixed else C3
    a = rational_rows(rows, len(maps), 3)
    result = [Fraction(0)] * 3
    for m, row in zip(maps, a, strict=True):
        mean = sum(row) / 3
        for c in range(3):
            result[c] += (row[m[c]] - mean) / len(maps)
    return tuple(result)


def classify(scores):
    need(len(scores) == 3, "action arity")
    return ACTIONS[max(range(3), key=scores.__getitem__)]


def antisym(rows):
    """K4 rows in (order, label) order. Positive favors the first input edge."""
    a = rational_rows(rows, 4, 2)
    delta = Fraction(0)
    for (order, label), (left, right) in zip(K4, a, strict=True):
        sign = -1 if order ^ label else 1
        delta += sign * (left - right) / 4
    return delta


class Edge(NamedTuple):
    x: str
    r: int
    y: str
    t: int
    text: str
    prev: str


class Graph:
    """Freeze the append-only stream after indexing. Consumers cannot reorder its buckets."""
    __slots__ = ("edges", "xr", "x", "y", "prior_proposals")

    def __init__(self, events, prior_proposals=()):
        self.prior_proposals = frozenset(prior_proposals)
        self.edges = tuple(events)
        xr, by_x, by_y = defaultdict(list), defaultdict(list), defaultdict(list)
        last = 0
        for e in self.edges:
            need(e.x and e.y and e.t >= last and e.t > 0, "append order")
            xr[e.x, e.r].append(e)
            by_x[e.x].append(e)
            by_y[e.y].append(e)
            last = e.t
        self.xr, self.x, self.y = (MappingProxyType({k: tuple(v) for k, v in d.items()})
                                   for d in (xr, by_x, by_y))

    def find(self, x, r, stop=None):
        return tuple(e for e in self.xr.get((x, r), ()) if stop is None or e.t <= stop)


def ingest(context, lens, ops):
    t, prev = 0, ""
    events, prior = [], []
    for text in context:
        t += lens[text]
        x, route, y, _ = ops[text]
        if y:
            need(x and len(route) == 1, "malformed pointer")
            if prev and ops[prev][2]:
                prior.append(t)
            events.append(Edge(x, route[0], y, t, text, prev))
        prev = text
    return Graph(events, prior)


def scramble(g):
    names = sorted(set(g.x) | set(g.y), key=lambda w: hashlib.sha256(("70/" + w).encode()).digest())
    alias = dict(zip(names, names[1:] + names[:1], strict=True))

    def sub(s):
        return re.sub("[A-Za-z]+", lambda m: alias.get(m[0], m[0]), s)
    return Graph((Edge(alias[e.x], e.r, alias[e.y], e.t, sub(e.text), sub(e.prev))
                 for e in g.edges), g.prior_proposals)


def candidates(g, query, stop=None):
    x, route = query
    frontier, found = {x}, {}
    for r in route:
        hop = [e for a in sorted(frontier) for e in g.find(a, r, stop)]
        found.update((e, None) for e in hop)
        frontier = {e.y for e in hop}
    need(len(found) <= 24, "BFS overflow")
    return tuple(sorted(found, key=lambda e: (e.t, e)))


def choose(a, b, delta):
    if delta == 0:
        return min(a, b)
    return a if delta > 0 else b


def replay(events, actions, tiebreak=None, targeted=False):
    """One key. The archive retracts the role. Optional targeted replay requires a match."""
    current = NONE
    ordered = sorted(events, key=lambda e: (e.t, e))
    need(len({(e.x, e.r) for e in ordered}) <= 1, "mixed keys")
    for _, block in itertools.groupby(ordered, key=lambda e: e.t):
        group = list(block)
        writes = [e for e in group if actions[e] == WRITE]
        need(all(actions[e] in ACTIONS for e in group), "unknown action")
        if writes:
            if len(writes) == 2 and tiebreak is not None:
                winner = choose(*writes, tiebreak(*writes))
            else:
                winner = writes[0]
            current = winner.y
        for e in group:
            if actions[e] == RETRACT and (not targeted or e.y == current):
                current = NONE
    return current


def resolve(g, query, actions, stop=None, tiebreak=None):
    x, route = query
    if not x or not route:
        return NONE
    for r in route:
        x = replay(g.find(x, r, stop), actions, tiebreak)
        if x == NONE:
            break
    return x


def annotated(code):
    need(code in (0, 1, 2, 3), "unknown gold")
    return (WRITE, RETRACT, IGNORE, IGNORE)[code]


class Case(NamedTuple):
    key: str
    graph: Graph
    query: tuple
    gold: dict
    rows: dict
    stop: int

    @property
    def row(self):
        return self.rows["4"]

    def hit(self, answer):
        return int(answer == self.row["target"] and
                   (self.row["suite"] != OOD or self.row["query_ok"] == "1"))


def contexts(f):
    for s in f.SEEDS:
        texts = f.doc_text(s)
        raw = f.restore(f"DOC_{s}.json.gz")
        need(all(len(p) == 5 and all(type(i) is int for i in p) for p in raw), "DOC pointer")
        ops = dict(zip(texts, map(f.unpack, raw), strict=True))
        lens = {t: len(f.ids(t)) for t in texts}
        for case in f.doc_cases(s):
            yield case, lens, ops
    for n in LENGTHS:
        for s in f.SEEDS:
            for i in range(24):
                yield f.ood_case(s, n, i)
    for p in f.D.TEST:
        for s in f.SEEDS:
            cases, lens, ops = f.short_cases(s, p)
            for case in cases:
                yield case, lens, ops


def check_prefix(ctx, lens, ops, graph, ref):
    cut = len(ctx) // 2
    stop = sum(lens[s] for s in ctx[:cut])
    other = ingest(ctx[:cut] + ctx[cut:][::-1], lens, ops)
    left = tuple(e for e in graph.edges if e.t <= stop)
    need(left == tuple(e for e in other.edges if e.t <= stop), "changed prefix")
    need({t for t in graph.prior_proposals if t <= stop} ==
         {t for t in other.prior_proposals if t <= stop}, "isolation prefix drift")
    need(ref == [stop, len(left), pin(left), pin(left)], "prefix receipt")
    for name in ("xr", "x", "y"):
        def project(g, name=name):
            return {k: tuple(e for e in v if e.t <= stop)
                    for k, v in getattr(g, name).items() if v[0].t <= stop}
        need(project(graph) == project(other), "index drift")
    return stop


def fixtures(f):
    rows = defaultdict(dict)
    with (ARCHIVE / "QUERIES.csv").open(newline="") as src:
        for r in csv.DictReader(src):
            bucket = rows[r["key"]]
            need(r["arm"] not in bucket, "duplicate baseline")
            bucket[r["arm"]] = r
    with (ARCHIVE / "FRAME_AUDIT.csv").open(newline="") as src:
        frames = {r["key"]: r for r in csv.DictReader(src)}
    need(len(rows) == 1080 and len(frames) == 72, "fixture populations")
    for (c, lens, ops), ref in zip(contexts(f), f.restore("OUTPUTS.json.gz"), strict=True):
        seq = c["seq"]
        n = sum(lens[t] for t in seq)
        key = f"{c['test']}/{n}/{c['seed']}/{c['i']}"
        graph = ingest(seq[:-1], lens, ops)
        x, route, y, _ = ops[seq[-1]]
        q = [x, route] if x and not y else ["", []]
        need(ref["key"] == key and ref["query"] == q and ref["graph"] == pin(graph.edges)
             and ref["edges"] == len(graph.edges) and ref["bpe"] == f.stream_pin(seq), "tape parity " + key)
        stop = check_prefix(seq[:-1], lens, ops, graph, ref["prefix"])
        bucket = rows.pop(key)
        doc = c["test"] == DOC
        need(set(bucket) == set(f.DOC_ARMS if doc else f.ARMS), "missing baseline")
        for arm, row in bucket.items():
            expected = dict(suite=c["test"], length=n, seed=c["seed"], trial=c["i"],
                            hops=c["h"], condition=c["condition"], target=c["target"],
                            decoy=c["decoy"] or "", stream_sha=ref["bpe"], edges=len(graph.edges),
                            query_ok=int(q == c["query"]))
            need(all(row[k] == str(v) for k, v in expected.items()), "CSV join " + key)
            if arm in ref["arms"]:
                need(row["answer"] == ref["arms"][arm]["answer"], "historical answer")
            if arm == "0a":
                need(row["answer"] == (c["baseline"] or NONE), "eager control")
        if doc:
            r = frames.pop(key)
            need((r["target"], r["draft"], r["order"], r["local"], r["with_previous"], r["isolated"])
                 == (c["target"], c["decoy"], c["condition"], bucket[f.CLAUSE]["answer"],
                     bucket[f.PREV]["answer"], ref["diagnostic"]["answer"]), "frame join")
        yield Case(key, graph, (q[0], tuple(q[1])), c["gold"], bucket, stop)
    need(not rows and not frames, "unjoined fixtures")


PROMPTS = {
    "iso": """<|im_start|>system
Classify the entry. Context may mark its status. Reply with one letter.<|im_end|>
<|im_start|>user
Context: {prev}
Entry: {text}
{options}<|im_end|>
<|im_start|>assistant
""",
    "options": ["Fact, appointment or correction", "Revocation, cancellation or removal",
                "Nonbinding draft, denial, speculation, fiction, hearsay or unverified quote"],
    "pair": """<|im_start|>system
Which entry establishes the official current appointment? Use each entry's own context. Ignore unapproved drafts, fiction and unverified claims. Reply with its letter.<|im_end|>
<|im_start|>user
{first}
{second}<|im_end|>
<|im_start|>assistant
""",
    "evidence": "{letter}. Context: {prev}\nEntry: {text}",
}
LETTERS = "ABC"


def evidence(g, e):
    # A previous proposal is a separate observation, never part of an isolated prompt.
    return dict(prev="-" if e.t in g.prior_proposals or not e.prev else e.prev, text=e.text)


def iso_prompts(g, e, fixed=False):
    for mapping in (C3[:1] if fixed else C3):
        options = "\n".join(f"{letter}. {PROMPTS['options'][mapping.index(i)]}"
                            for i, letter in enumerate(LETTERS))
        yield PROMPTS["iso"].format(options=options, **evidence(g, e))


def pair_prompts(g, a, b):
    need((a.x, a.r) == (b.x, b.r) and a != b, "unrelated pair")
    for order, label in K4:
        rows = [PROMPTS["evidence"].format(letter=LETTERS[i ^ label], **evidence(g, (a, b)[i ^ order]))
                for i in range(2)]
        yield PROMPTS["pair"].format(first=rows[0], second=rows[1])


def adjudicate(g, query, score, doc=False, reverse=False, null=False):
    """One graph query. The callback takes an orbit type and a list of prompts.

    S1 is measured first. Fixed and S3 use exactly the same observations. On DOC
    the only non-singleton bucket is discovered by traversal without a true parent.
    """
    edges = candidates(g, query)
    buckets = defaultdict(list)
    for e in edges:
        buckets[e.x, e.r].append(e)
    pair = None
    if doc:
        multiple = [v for v in buckets.values() if len(v) > 1]
        need(len(multiple) == 1 and len(multiple[0]) == 2, "DOC competing key")
        pair = tuple(multiple[0])
    if reverse:
        need(pair is not None, "only DOC can be reversed")
        swapped = {pair[0]: pair[1], pair[1]: pair[0]}
        edges = tuple(swapped.get(e, e) for e in edges)
        pair = pair[::-1]
    raw = score("C3", [p for e in edges for p in iso_prompts(g, e)]) if edges else []
    need(len(raw) == 3 * len(edges), "incomplete C3")
    orbits = {e: raw[3*i:3*i+3] for i, e in enumerate(edges)}
    actions = {e: classify(cyclic(v)) for e, v in orbits.items()}
    answer = resolve(g, query, actions)
    yield dict(arm=NULL if null else S1, answer=answer, offsets=[e.t for e in edges],
               actions=[actions[e] for e in edges],
               isolated=replay(pair, actions) if pair else None)
    if null:
        return
    fixed = {e: classify(cyclic(v[:1], fixed=True)) for e, v in orbits.items()}
    yield dict(arm=FIXED, answer=resolve(g, query, fixed), actions=[fixed[e] for e in edges],
               isolated=replay(pair, fixed) if pair else None)
    ties = []

    def contrast(a, b):
        delta = antisym(score("K4", list(pair_prompts(g, a, b))))
        ties.append([a.t, b.t, str(delta)])
        return delta

    hybrid = resolve(g, query, actions, tiebreak=contrast)
    yield dict(arm=S3, answer=hybrid, ties=ties.copy())
    if pair:
        # S1 singleton decisions are shared. Only the competing key changes.
        ties.clear()
        winner = choose(*pair, contrast(*pair))
        paired = actions.copy()
        for e in pair:
            paired[e] = WRITE if e == winner else IGNORE
        yield dict(arm=S2, answer=resolve(g, query, paired), isolated=winner.y, contrasts=ties)
