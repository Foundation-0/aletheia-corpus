"""CPU reference. Deliberately does not import the measured graph, prompt builder,
worker, table producer, PyTorch or NVML. Only the frozen fixture interface is shared.
"""

from fixtures70 import *
import math, statistics, string, re, bisect
from collections import Counter
from itertools import accumulate, pairwise

DESIGN = "f0d4a013b7974e4767247ba05d1b60f5b500e8bf67c390c2ddadbdcf75144caf"


def same(x, y, tag):
    if x != y or type(x) != type(y):
        if type(x) is set and type(y) is set:
            x, y = sorted(x), sorted(y)
        raise ValueError(f"{tag} {str(x)[:100]} != {str(y)[:100]}")


def close(x, y, tag):
    need(
        type(x) in (int, float)
        and math.isfinite(x)
        and math.isclose(x, y, rel_tol=1e-12, abs_tol=1e-12),
        tag,
    )


def csvrows(file):
    with (ROOT / file).open() as f:
        return list(csv.DictReader(f))


def compare(row, expected, tag):
    same(set(row), set(expected), tag + " fields")
    for k, v in expected.items():
        if type(v) == float:
            close(float(row[k]), v, tag + " " + k)
        else:
            same(row[k], str(v), tag + " " + k)


@functools.lru_cache(None)
def registration():
    same(sha(ROOT / "PREREGISTRATION.json"), DESIGN, "registration hash")
    return load(ROOT / "PREREGISTRATION.json")


def audit_lock(tear):
    reg = registration()
    same(
        (ROOT / "PREREGISTRATION.sha256").read_text(),
        DESIGN + "  PREREGISTRATION.json\n",
        "sidecar",
    )
    for f, h in reg["inputs"].items():
        same(sha(ROOT / f), h, "source " + f)
    same(sha(GUARD), reg["guard_sha"], "guard sha")
    lock = load(ROOT / "LOCK.json")
    opening = load(ROOT / "TEST_OPEN.json")
    need(
        reg["sealed_ns"]
        < lock["locked_ns"]
        < tear["start_ns"]
        < opening["ns"]
        < tear["end_ns"]
        < tear["post_ns"],
        "chronology",
    )
    same(
        lock,
        dict(
            learned_parameters=0,
            calibration=False,
            locked_ns=lock["locked_ns"],
            preregistration=DESIGN,
        ),
        "zero-shot lock",
    )
    same(
        opening,
        dict(ns=opening["ns"], registered=DESIGN, lock=sha(ROOT / "LOCK.json")),
        "test receipt",
    )
    for s in SEEDS:
        same(
            dict(cases=pin(doc_cases(s)), text=pin(doc_text(s))),
            reg["doc"][str(s)],
            "frames",
        )
    same(no_weights(), 0, "local weights")
    same(MODEL, reg["encoder"], "encoder")
    same(
        load(ROOT / "WORKER.json"),
        {
            k: v
            for k, v in tear.items()
            if k not in {"exit_code", "post_mib", "post_ns"}
        },
        "worker copy",
    )
    check_teardown(tear)
    log = (ROOT / "WORKER.log").read_text()
    for s in SEEDS:
        need(f"pointer validation {s} 384 384" in log, "worker validation")
    for n in LENGTHS:
        need(f"uncached {n} " in log, "uncached log")


def check_teardown(tear):
    for k in [
        "WEIGHTS",
        "initial_bytes",
        "allocated_bytes",
        "reserved_bytes",
        "exit_code",
        "ooms",
    ]:
        same(tear[k], 0, "cleanup " + k)
    for k in ["success", "guard", "offline"]:
        same(tear[k], True, "worker " + k)
    for k in ["encoder_close", "encoder_open"]:
        same(tear[k], MODEL["fingerprint"], "frozen " + k)
    same(tear["device"], "NVIDIA GeForce RTX 3080 Laptop GPU", "GPU")
    same(tear["registered"], DESIGN, "seal")
    same(
        tear["pointers"],
        {str(s): D.read("LOCK.json")["parameters"][str(s)]["pointer"] for s in SEEDS},
        "pointer pins",
    )
    need(0 <= tear["post_mib"] < 50 and tear["setup_peak"] > 0, "post GPU")


def contexts():
    for seed in SEEDS:
        ss = doc_text(seed)
        tape = restore(f"DOC_{seed}.json.gz")
        need(
            all(len(p) == 5 and all(type(i) == int for i in p) for p in tape),
            "doc tape",
        )
        lookup = dict(zip(ss, map(unpack, tape), strict=True))
        lens = {s: len(ids(s)) for s in ss}
        for c in doc_cases(seed):
            yield c, lens, lookup
    for n in LENGTHS:
        for seed in SEEDS:
            for i in range(24):
                yield ood_case(seed, n, i)
    for p in D.TEST:
        for seed in SEEDS:
            cs, lens, ops = short_cases(seed, p)
            for c in cs:
                yield c, lens, ops


@functools.lru_cache(None)
def bag(s):
    return Counter(re.findall("[a-z0-9]+", s.lower()))


def rank(seq, x, rs):
    # Independent document scan, no posting lists.
    docs = list(map(bag, seq))
    n = len(docs)
    mean = sum(d.total() for d in docs) / n
    values = [0.0] * n
    for w in [x.lower(), *(REL[j] for j in rs)]:
        hit = [i for i, d in enumerate(docs) if w in d]
        df = len(hit)
        weight = math.log1p((n - df + 0.5) / (df + 0.5))
        for i in hit:
            d = docs[i]
            count = d[w]
            values[i] += (
                weight * 2.2 * count / (count + 1.2 * (0.25 + 0.75 * d.total() / mean))
            )
    return sorted(sorted(range(n), key=values.__getitem__, reverse=True)[:16])


def mem(edges):
    # Slotted 3-reference graph + three ordinary dicts with shared edge tuples.
    class Triple:
        __slots__ = "a", "b", "c"

    mappings = [{}, {}, {}]
    for e in edges:
        for m, k in zip(mappings, [(e[0], e[1]), e[0], e[2]]):
            m.setdefault(k, []).append(e)
    seen = {}
    pending = list(mappings)
    while pending:
        obj = pending.pop()
        if id(obj) in seen:
            continue
        seen[id(obj)] = sys.getsizeof(obj)
        if type(obj) == dict:
            pending.extend(obj.keys())
            pending.extend(obj.values())
        elif type(obj) in (list, tuple):
            pending.extend(obj)
    return sys.getsizeof(Triple()) + sum(seen.values())


def relabel(edges):
    names = {e[k] for e in edges for k in (0, 2)}
    order = sorted(names, key=lambda w: hashlib.sha256(b"70/" + w.encode()).hexdigest())
    change = {x: order[(i + 1) % len(order)] for i, x in enumerate(order)}

    def new(s):
        return "".join(change.get(a, a) for a in re.split("([A-Za-z]+)", s))

    return [(change[x], r, change[y], t, new(s), new(p)) for x, r, y, t, s, p in edges]


def ref_input(x, rs, evidence, objects, prior, raw):
    cfg = registration()["prompts"]
    letters = sorted(set(objects)) + ["NONE"]
    options = "\n".join(chr(65 + i) + ". " + w for i, w in enumerate(letters))
    end = cfg["QUESTION"].format(
        x=x, path=" -> ".join(map(REL.__getitem__, rs)), options=options
    )
    if raw is None:
        lines = []
        for j, (_, _, _, t, text, prev) in enumerate(evidence, 1):
            intro = cfg["PRECEDING"].format(prev=prev) if prior and prev else ""
            lines.append(cfg["STEP"].format(i=j, text=intro + text))
        raw = ids("\n".join(lines))
        offsets = [e[3] for e in evidence]
    else:
        offsets = [-4096]
    full = ids(cfg["HEADER"]) + tuple(raw) + ids(end)
    return dict(
        x=x,
        rs=rs,
        body=len(raw),
        tokens=len(full),
        options=letters,
        offsets=offsets,
        input_sha=pin(full),
    )


def check_step(z, expected):
    same(
        set(z),
        set(expected) | {"lookup_ns", "choice", "logits", "logZ", "logp"},
        "trace schema",
    )
    for k, v in expected.items():
        same(z[k], v, "prompt " + k)
    n = len(expected["options"])
    need(0 < n <= 26 and len(z["logits"]) == len(z["logp"]) == n, "option count")
    need(type(z["lookup_ns"]) is int and z["lookup_ns"] > 0, "lookup time")
    normal = z["logZ"]
    need(math.isfinite(normal) and normal >= max(z["logits"]), "normalizer")
    probs = []
    for a, b in zip(z["logits"], z["logp"], strict=True):
        need(
            math.isfinite(a) and struct.unpack("f", struct.pack("f", a))[0] == a,
            "FP32 head",
        )
        same(b, a - normal, "log likelihood")
        probs.append(math.exp(b))
    need(sum(probs) <= 1 + 1e-10, "probability mass")
    winner = expected["options"][z["logits"].index(max(z["logits"]))]
    same(z["choice"], winner, "highest score")
    return winner


class Reference:
    def __init__(self, c, lens, ops):
        self.c = c
        self.lens = lens
        self.ops = ops
        seq = c["seq"]
        self.docs = seq[:-1]
        ends = list(accumulate(map(lens.get, seq)))
        self.ends = ends
        self.n = ends[-1]
        self.key = f"{c['test']}/{self.n}/{c['seed']}/{c['i']}"
        self.edges = []
        self.oracle = {}
        for j, t in enumerate(self.docs):
            x, rs, y, _ = ops[t]
            if y:
                e = (x, rs[0], y, ends[j], t, seq[j - 1] if j else "")
                self.edges.append(e)
                act = c["gold"].get(t, 3)
                if act == 0:
                    self.oracle[x, rs[0]] = y
                if act == 1:
                    self.oracle.pop((x, rs[0]), None)
        x, r, y, _ = ops[seq[-1]]
        self.q = [x, r] if x and not y else ["", []]
        self.ok = int(self.q == c["query"])
        subject = self.q[0]
        for rel in self.q[1]:
            subject = self.oracle.get((subject, rel), "")
        self.annotated = subject or "NONE"
        self.doc = c["test"] == DOC
        self.bpe = stream_pin(seq)
        if self.doc:
            same(self.n, 16384, "DOC tokens")
            same(len(c["query"][1]), c["h"], "DOC length")
        elif c["test"] == OOD:
            old = old_trials()[c["seed"], self.n, c["i"]]
            same(self.ok, int(old["query_ok"]), "OOD parse")
        else:
            old = old_short()[c["test"], c["seed"], c["i"], "4"]
            same(self.annotated, old["answer"] or "NONE", "short oracle")
            same(self.ok, int(old["query_ok"]), "short query")

    def preflight(self, a):
        same(a["key"], self.key, "key")
        same(a["query"], self.q, "query")
        same(a["bpe"], self.bpe, "BPE")
        same(a["edges"], len(self.edges), "count")
        same(a["graph"], pin(self.edges), "graph edges")
        same(a["graph_bytes"], mem(self.edges), "inclusive bytes")
        plain = [e[:-1] + ("",) for e in self.edges] if self.doc else self.edges
        same(a["plain_bytes"], mem(plain), "plain bytes")
        stop = self.ends[len(self.docs) // 2 - 1]
        left = [e for e in self.edges if e[3] <= stop]
        same(a["prefix"], [stop, len(left), pin(left), pin(left)], "prefix comparison")
        need(type(a["bm25_index_ns"]) == int and a["bm25_index_ns"] > 0, "BM25 build")
        same(
            set(a["arms"]),
            set(DOC_ARMS if self.doc else ARMS) - {"0a", "4"},
            "arm completeness",
        )
        same("diagnostic" in a, self.doc, "framing diagnostic")

    def expectation(self, arm, x, route, edges):
        prev = arm in [PREV, "diagnostic"] or (arm == NULL and self.doc)
        if arm in (FLAT, SLIDE):
            if arm == FLAT:
                ix = rank(self.docs, x, route)
                raw = None
            else:
                budget = self.n - 4096
                begins = [0] + self.ends[:-1]
                ix = [i for i in range(len(self.docs)) if begins[i] >= budget]
                start = bisect.bisect_right(self.ends, budget)
                raw = [w for t in self.c["seq"][start:] for w in ids(t)][-4096:]
                same(len(raw), 4096, "sliding window")
            evidence = [(None, None, None, self.ends[i], self.docs[i], "") for i in ix]
            candidates = [self.ops[self.docs[i]] for i in ix]
            leaves = [y for _, rs, y, _ in candidates if y and rs == [route[-1]]]
        else:
            frontier = {x}
            seen = set()
            for r in route:
                matches = [e for e in edges if e[0] in frontier and e[1] == r]
                frontier = {e[2] for e in matches}
                seen.update(e[3] for e in matches)
            evidence = [e for e in edges if e[3] in seen]
            need(arm != "P2" or len(evidence) <= 24, "dossier cap")
            leaves = frontier
            raw = None
        return ref_input(x, route, evidence, leaves, prev, raw)

    def review(self, arm, result):
        same(set(result), {"answer", "ns", "trace"}, "query output")
        x, route = self.c["last"] if arm == "diagnostic" else self.q
        edges = relabel(self.edges) if arm == NULL else self.edges
        parts = [route] if arm in [FLAT, SLIDE, "P2"] else [[r] for r in route]
        steps = 0
        if x and route:
            for rs in parts:
                need(steps < len(result["trace"]), "early stop")
                z = result["trace"][steps]
                x = check_step(z, self.expectation(arm, x, rs, edges))
                steps += 1
                if x == "NONE":
                    break
        same(steps, len(result["trace"]), "excess steps")
        same(result["answer"], x or "NONE", "query answer")
        need(
            type(result["ns"]) == int
            and result["ns"] > sum(v["lookup_ns"] for v in result["trace"]),
            "query latency",
        )

    def check_csv(self, arm, a, row):
        c = self.c
        result = a["arms"].get(arm)
        if result:
            answer = result["answer"]
            steps = result["trace"]
        else:
            answer = self.annotated if arm == "4" else c["baseline"] or "NONE"
            steps = []
        hit = int(answer == c["target"] and (c["test"] != OOD or self.ok))
        if c["test"].startswith("T") and arm in ["4", "0a"]:
            same(
                hit,
                int(old_short()[c["test"], c["seed"], c["i"], arm]["hit"]),
                "inherited control",
            )
        if c["test"] == OOD and arm == "0a":
            same(
                hit,
                int(old_trials()[c["seed"], self.n, c["i"]]["correct"]),
                "inherited hybrid",
            )
        opts = steps[-1]["options"] if steps else ["NONE"]
        gsize = (
            a["plain_bytes"]
            if arm == CLAUSE
            else a["graph_bytes"]
            if arm in ["P1", "P2", PREV]
            else ""
        )
        compare(
            row,
            dict(
                key=self.key,
                suite=c["test"],
                length=self.n,
                seed=c["seed"],
                trial=c["i"],
                hops=c["h"],
                condition=c["condition"],
                arm=arm,
                query_ok=self.ok,
                target=c["target"],
                answer=answer,
                hit=hit,
                decoy=c["decoy"] or "",
                diagnostic=a["diagnostic"]["answer"] if arm == PREV else "",
                edges=len(self.edges),
                graph_bytes=gsize,
                calls=len(steps),
                stream_sha=self.bpe,
                tokens=sum(z["tokens"] for z in steps),
                body=sum(z["body"] for z in steps),
                latency_ns=result["ns"] if result else "",
                lookup_ns=sum(z["lookup_ns"] for z in steps) if result else "",
                candidates=len(opts) - 1,
                target_available=int(c["target"] in opts),
            ),
            "query row",
        )


def check_live(a, ref):
    same(a["n"], ref.n, "live length")
    same(a["graph"], pin(ref.edges), "live edge tape")
    same(a["graph_bytes"], mem(ref.edges), "uncached bytes")
    same(a["clauses"], len(ref.docs) + 1, "live clauses")
    same(a["query"], ref.q, "uncached read")
    same(a["bpe"], ref.bpe, "live BPE")
    for who in ["P1", "P2"]:
        ref.review(who, a[who])


def check_grid(outputs, rows, live):
    same(len(outputs), 1080, "stream count")
    same(len(rows), 7416, "arm row count")
    same([z["n"] for z in live], list(LENGTHS), "live grid")
    original = {
        int(r["tokens"]): r["token_sha"]
        for r in csvrows(SRC / "SERVING.csv")
        if r["bank"] == OOD
    }
    for z in live:
        check_live(z, Reference(*ood_case(SEEDS[0], z["n"], 3)))
        same(z["bpe"], original[z["n"]], "original serving stream")
    cut = load(ROOT / "PREFIX_GPU.json")
    same([p[:2] for p in cut], [[s, 512] for s in SEEDS], "GPU cuts")
    for _, _, l, r in cut:
        need(l == r and re.fullmatch("[a-f0-9]{64}", l), "GPU drift")
    same(
        load(ROOT / "CAUSALITY.json"),
        dict(grid=1080, gpu=1536, drift=0, digest=pin([v["prefix"] for v in outputs])),
        "prefix rollup",
    )
    seen = {}
    timings = {}
    cur = iter(rows)
    extras = iter(csvrows("FRAME_AUDIT.csv") + csvrows("CANDIDATE_AUDIT.csv"))
    for a, fixture in zip(outputs, contexts(), strict=True):
        ref = Reference(*fixture)
        ref.preflight(a)
        if not ref.doc:
            replay_control(ref)
        check_diagnostic(ref, a, next(extras))
        if ref.doc:
            ref.review("diagnostic", a["diagnostic"])
            timings[ref.key + "/diagnostic"] = a["diagnostic"]["ns"]
            c = ref.c
            versions = seen.setdefault((c["seed"], c["i"] // 2), [])
            versions.append((a["arms"][CLAUSE], c, ref.edges))
        for arm in DOC_ARMS if ref.doc else ARMS:
            if arm not in ("0a", "4"):
                ref.review(arm, a["arms"][arm])
                timings[ref.key + "/" + arm] = a["arms"][arm]["ns"]
            ref.check_csv(arm, a, next(cur))
    same(next(cur, None), None, "extra query")
    same(next(extras, None), None, "extra audit")
    same(len(seen), 36, "DOC pairs")
    for (left, c1, e1), (right, c2, e2) in seen.values():
        same((c1["target"], c1["decoy"]), (c2["decoy"], c2["target"]), "pair reversal")
        same(c1["query"], c2["query"], "paired query")
        same([e[4] for e in e1], [e[4] for e in e2], "paired statements")
        same(
            [z["input_sha"] for z in left["trace"]],
            [z["input_sha"] for z in right["trace"]],
            "paired local exposure",
        )
        same(left["answer"], right["answer"], "paired local output")
    for a in live:
        for arm in ["ingest", "P1", "P2"]:
            timings["live/" + str(a["n"]) + "/" + arm] = (
                0 if arm == "ingest" else a[arm]["ns"]
            )
    return timings


def check_metric(row, items):
    n = len(items)
    sums = lambda col: sum(int(r[col]) for r in items)
    k = sums("hit")
    same(row["n"], str(n), "denominator")
    same(row["correct"], str(k), "numerator")
    close(float(row["accuracy"]), k / n, "accuracy")
    same(row["none"], str(sum(r["answer"] == "NONE" for r in items)), "NONE count")
    same(row["calls"], str(sums("calls")), "calls")
    for col, sumcol, comp in [
        ("tokens", "prompt_tokens", "compression"),
        ("body", "record_tokens", "record_compression"),
    ]:
        t = sums(col)
        same(row[sumcol], str(t), "token count")
        if t:
            close(float(row[comp]), sums("length") / t, comp)
        else:
            same(row[comp], "", "undefined compression")
    for col, avg in [
        ("latency_ns", "mean_latency_ms"),
        ("lookup_ns", "mean_lookup_ms"),
    ]:
        if sums("calls"):
            close(float(row[avg]), sums(col) / (n * 1e6), avg)
        else:
            same(row[avg], "", "undefined timings")


def check_tables(rows):
    for filename, cols in [
        ("BY_SUITE.csv", ["suite", "length", "arm"]),
        ("BY_HOP.csv", ["suite", "length", "arm", "hops"]),
        ("BY_SEED.csv", ["suite", "length", "arm", "seed"]),
        ("BY_CONDITION.csv", ["suite", "length", "arm", "condition"]),
    ]:
        groups = defaultdict(list)
        for r in rows:
            fields = [r[k] for k in cols]
            if fields[0] != OOD and "seed" not in cols:
                fields[1] = "all"
            groups[tuple(fields)].append(r)
            if fields[0] in {"T1", "T2", "T3"}:
                groups[("T1-T3", *fields[1:])].append(r)
        for row in csvrows(filename):
            key = tuple(row[k] for k in cols)
            need(key in groups, filename + " keys")
            check_metric(row, groups.pop(key))
        need(not groups, filename + " missing groups")


def trace_check(meter):
    same(meter["units"], ["monotonic_ns", "mW", "bytes"], "NVML units")
    same(meter["poll_ms"], 5, "poll interval")
    same(meter["board_only"], True, "board scope")
    trace = meter["trace"]
    need(
        len(trace) > 1000
        and all(
            len(z) == 3 and all(type(i) == int and i > 0 for i in z) for z in trace
        ),
        "raw telemetry",
    )
    times = [z[0] for z in trace]
    gaps = [b - a for a, b in pairwise(times)]
    need(min(gaps) > 0 and 5e6 <= statistics.median(gaps) < 10e6, "poll cadence")
    return times, gaps


def energy(points):
    return (
        sum((b[0] - a[0]) * (a[1] + b[1]) for a, b in pairwise(points))
        / 2_000_000_000_000
    )


def check_meter(trace, times, m, n, duration):
    same(len(m["intervals"]), 1, "measurement intervals")
    a, b = m["intervals"][0]
    need(times[0] <= a[0] < b[0] <= times[-1] and min(*a, *b) > 0, "bracketing")
    need(0 <= duration <= b[0] - a[0], "latency bound")
    same(m["tokens"], n, "meter input tokens")
    select = trace[bisect.bisect(times, a[0]) : bisect.bisect_left(times, b[0])]
    pp = [a, *select, b]
    same(m["samples"], len(pp), "sample count")
    sec = (b[0] - a[0]) / 1e9
    j = energy(pp)
    for k, v in [
        ("joules", j),
        ("seconds", sec),
        ("nvml_avg_power_w", j / sec),
        ("energy_wh_run", j / 3600),
        ("energy_tok_per_j", n / j),
        ("energy_j_per_tok", j / n),
    ]:
        close(m[k], v, "integrated " + k)
    peak = max(p[2] for p in pp)
    need(
        2 * 1543714304 <= m["allocated"] <= m["reserved"] <= 8192 * 2**20
        and m["allocated"] % 512 == 0
        and m["reserved"] % 512 == 0
        and peak > 0,
        "CUDA stats",
    )
    return (m["allocated"], m["reserved"], peak, b[0] - a[0], j)


def check_hardware(meter, timings, hardware, total):
    times, gaps = trace_check(meter)
    trace = meter["trace"]
    same(set(meter["meters"]), set(timings), "measurement coverage")
    groups = defaultdict(list)
    clock = 0
    for key, m in meter["meters"].items():
        suite, n, *_, op = key.split("/")
        need(m["intervals"][0][0][0] > clock, "overlapping measurements")
        clock = m["intervals"][0][1][0]
        phase = (
            "live"
            if suite == "live"
            else "diagnostic"
            if op == "diagnostic"
            else "grid"
        )
        groups[phase, OOD if suite == "live" else suite, n, op].append(
            check_meter(trace, times, m, int(n), timings[key])
        )
    all_j = 0.0
    for row in hardware:
        stage, test, length, arm = key = tuple(
            row[k] for k in ["phase", "suite", "length", "operation"]
        )
        need(key in groups, "hardware key")
        data = groups.pop(key)
        count = len(data)
        alloc, resv, peak, dt, joules = zip(*data)
        j = sum(joules)
        all_j += j
        n = int(length) * count
        sec = sum(dt) / 1e9
        compare(
            row,
            dict(
                phase=stage,
                suite=test,
                length=length,
                operation=arm,
                intervals=count,
                seconds=sec,
                allocated_MiB=max(alloc) / 2**20,
                reserved_MiB=max(resv) / 2**20,
                nvml_peak_MiB=max(peak) / 2**20,
                board_only=True,
                mean_W=j / sec,
                Wh=j / 3600,
                joules=j,
                J_per_source_tok=j / n,
                source_tok_per_J=n / j,
                ingest_tok_s=n / sec if arm == "ingest" else "",
                wall_ms_per_interval=sec * 1000 / count,
            ),
            "hardware",
        )
    need(not groups, "missing hardware")
    j = energy(trace)
    sec = (times[-1] - times[0]) / 1e9
    for k, v in {
        "joules": j,
        "mean_W": j / sec,
        "Wh": j / 3600,
        "seconds": sec,
        "metered_interval_Wh": all_j / 3600,
        "median_gap_ms": statistics.median(gaps) / 1e6,
        "max_gap_ms": max(gaps) / 1e6,
    }.items():
        close(total[k], v, "total " + k)
    same(total["samples"], len(trace), "count")
    same(total["board_only"], True, "board disclaimer")
    same(total["poll_ms"], 5, "cadence")
    need(
        "Excludes host" in total["disclaimer"]
        and "reconstruction" in total["includes"],
        "scope note",
    )


def check_scaling(rows, scale, hw, live):
    same([int(r["length"]) for r in scale], list(LENGTHS), "scaling order")
    for r, z in zip(scale, live, strict=True):
        n = z["n"]
        test = [v for v in rows if v["suite"] == OOD and v["length"] == str(n)]
        relevant = [v for v in hw if v["suite"] == OOD and v["length"] == str(n)]
        measured = {v["operation"]: v for v in relevant if v["phase"] == "live"}
        ing = measured["ingest"]
        expected = dict(
            length=n,
            clauses=z["clauses"],
            graph_bytes=z["graph_bytes"],
            graph_KB=z["graph_bytes"] * 0.001,
            max_graph_bytes=max(
                int(v["graph_bytes"]) for v in test if v["arm"] == "P2"
            ),
            ingest_tok_s=n / float(ing["seconds"]),
            ingest_mean_W=float(ing["mean_W"]),
            ingest_Wh=float(ing["Wh"]),
            ingest_J_per_tok=float(ing["joules"]) / n,
            ingest_tok_per_J=n / float(ing["joules"]),
        )
        for k in ["allocated_MiB", "reserved_MiB", "nvml_peak_MiB"]:
            expected[k] = max(
                float(v[k])
                for v in relevant
                if v["operation"] in {"P1", "P2", "ingest"}
            )
            expected["all_controls_" + k] = max(float(v[k]) for v in relevant)
        for arm in ARMS:
            group = [v for v in test if v["arm"] == arm]
            calc = lambda col: sum(int(q[col]) for q in group)
            same(len(group), 72, "OOD cell")
            expected[arm + "_n"] = 72
            expected[arm + "_correct"] = calc("hit")
            if arm in ["4", "0a"]:
                continue
            expected[arm + "_ms"] = calc("latency_ns") / 72e6
            expected[arm + "_compression"] = 72 * n / calc("tokens")
            if arm in ["P1", "P2"]:
                expected[arm + "_lookup_ms"] = calc("lookup_ns") / 72e6
                expected[arm + "_record_compression"] = 72 * n / calc("body")
                sec = float(ing["seconds"]) + float(measured[arm]["seconds"])
                j = float(ing["joules"]) + float(measured[arm]["joules"])
                expected[arm + "_live_mean_W"] = j / sec
                expected[arm + "_live_Wh"] = j / 3600
                expected[arm + "_live_J_per_tok"] = j / n
                expected[arm + "_live_tok_per_J"] = n / j
        compare(r, expected, "scaling")


def check_verdict(v, rows, scale, tear):
    totals = Counter()
    long = Counter()
    deep = Counter()
    noise = defaultdict(list)
    doc = Counter()
    diagnostics = 0
    false = 0
    for r in rows:
        arm = r["arm"]
        k = int(r["hit"])
        suite = r["suite"]
        if suite in ["T1", "T2", "T3"]:
            totals[arm] += k
        elif suite == OOD and int(r["length"]) == 524288:
            long[arm] += k
            if int(r["hops"]) > 2:
                deep[arm] += k
        elif suite == DOC:
            doc[arm] += k
            if arm == PREV:
                diagnostics += r["diagnostic"] == r["decoy"]
                false += r["answer"] == r["decoy"]
        if arm == NULL:
            noise[suite + "_" + r["length"] if suite == OOD else suite].append(k)
    same((totals["0a"], totals["4"], long["0a"]), (466, 639, 0), "anchor baselines")
    k1 = {}
    for a in ("P1", "P2", "0a", "4", FLAT):
        diff = deep[a] - deep[FLAT]
        k1[a] = dict(
            short=totals[a],
            ood512=long[a],
            deep=deep[a],
            deep_gain_pp=100 * diff / 36,
            qualifies=(
                a in ["P1", "P2"]
                and totals[a] > 466
                and totals[a] > totals[FLAT]
                and long[a] >= 54
                and diff >= 8
            ),
        )
    same(v["K1"], k1, "K1")
    m = [float(r["allocated_MiB"]) for r in scale]
    close(v["K2"]["change_pct"], (m[-1] - m[0]) * 100 / m[0], "growth")
    same(v["K2"]["start_MiB"], m[0], "K2 start")
    same(v["K2"]["end_MiB"], m[-1], "K2 end")
    delta = doc[PREV] - doc[CLAUSE]
    same(
        v["K3"],
        dict(
            prev=doc[PREV],
            clause=doc[CLAUSE],
            gain_pp=100 * delta / 72,
            draft_diagnostic=diagnostics,
            draft_final=false,
            n=72,
        ),
        "K3",
    )
    same(len(noise), 9, "null groups")
    same(v["null"], {k: [sum(a), len(a)] for k, a in noise.items()}, "null counts")
    decision = dict(
        K1=k1["P1"]["qualifies"] or k1["P2"]["qualifies"],
        K2=max(m) <= 3600 and m[-1] * 100 <= m[0] * 105 and not tear["ooms"],
        K3=delta >= 18 and max(false, diagnostics) <= 3,
        K4=all(sum(group) / len(group) <= 0.05 for group in noise.values()),
    )
    same(v["gates"], decision, "K gates")
    same(
        v["decision"],
        "PROMOTE" if all(decision.values()) else "DO_NOT_PROMOTE",
        "decision",
    )
    same(v["registered"], DESIGN, "verdict lock")
    need(
        "Invalid unless verify_astra70.py passes" in v["release_condition"],
        "verification condition",
    )


def check_diagnostic(ref, a, record):
    c = ref.c
    if ref.doc:
        arm = a["arms"][PREV]
        label = (
            "correct"
            if arm["answer"] == c["target"]
            else "draft"
            if arm["answer"] == c["decoy"]
            else "other"
        )
        compare(
            record,
            dict(
                key=a["key"],
                order=c["condition"],
                target=c["target"],
                draft=c["decoy"],
                local=a["arms"][CLAUSE]["answer"],
                with_previous=arm["answer"],
                isolated=a["diagnostic"]["answer"],
                calls=len(arm["trace"]),
                reached=int(len(arm["trace"]) == len(c["query"][1])),
                status=label,
            ),
            "frames",
        )
        return
    p, q, flat = [a["arms"][k] for k in ["P1", "P2", FLAT]]
    ok = lambda x: int(x["answer"] == c["target"])
    opts = lambda x: x["trace"][0]["options"][:-1] if x["trace"] else []
    leaves = opts(q)
    values = opts(flat)
    coverage = ""
    if c["test"] == OOD:
        # Independent reference via original subject/object pairs, without the fact permutation.
        tr = S.trial(c["seed"], ref.n, c["i"])
        path = tr["facts"][: c["h"]]
        required = [t for t in tr["base"] if any(x in t and y in t for x, r, y in path)]
        same(len(required), c["h"], "chain texts")
        selected = flat["trace"][0]["offsets"] if flat["trace"] else []
        coverage = int(all(ref.ends[ref.docs.index(t)] in selected for t in required))
    compare(
        record,
        dict(
            key=ref.key,
            suite=c["test"],
            length=ref.n,
            hops=c["h"],
            condition=c["condition"],
            parsed=ref.ok,
            P1=ok(p),
            P2=ok(q),
            BM25=ok(flat),
            P1_none=int(p["answer"] == "NONE"),
            P2_none=int(q["answer"] == "NONE"),
            leaves=len(leaves),
            leaf_available=int(c["target"] in leaves),
            sole_correct_leaf=int(len(leaves) == 1 and c["target"] in leaves),
            bm25_options=len(values),
            bm25_target_available=int(c["target"] in values),
            bm25_all_path_clauses=coverage,
            P2_clauses=len(q["trace"][0]["offsets"]) if q["trace"] else 0,
            P2_option_A=int(q["answer"] in leaves[:1]),
        ),
        "dossier",
    )


@functools.lru_cache(maxsize=1)
def frozen_control(suite, seed):
    """Decode old per-clause evidence as a separate check of each imported answer."""
    if suite == OOD:
        with contextlib.chdir(SRC):
            texts = [r[-1] for r in O.samples(seed, "new")] + S.corpus(seed)
        raw = restore(SRC / f"raw/new{seed}.data.gz")
        w = load(SRC / "LOCK.json")["hybrid"][str(seed)]
        return w, dict(zip(texts, raw["hybrid"], strict=True))
    tape = D.restore(f"{suite}_{seed}.json.gz")
    return D.read("LOCK.json")["entries"][str(seed)]["0a"]["cut"], {
        s: v[2]["probe"] for s, v in tape.items()
    }


def replay_control(ref):
    c = ref.c
    cut, evidence = frozen_control(c["test"], c["seed"])
    state = {}

    def diff(v):
        return v[0] - v[1]

    for x, r, y, _, s, _ in ref.edges:
        key = x, r
        if c["test"] == OOD:
            h, f, u, t = evidence[s]
            if diff(h) + cut["mix_f"] * diff(f) < cut["f"]:
                continue
            write = diff(t) + cut["mix_t"] * diff(u) >= cut["a"]
        else:
            live = 0 if key not in state else 1 if state[key] == y else 2
            a, b, d, e = evidence[s][live]
            if max(a, b) - max(d, e) < cut[0]:
                continue
            write = a - b >= cut[1]
        if write:
            state[key] = y
        else:
            state.pop(key, None)
    entity, roles = ref.q
    for r in roles:
        entity = state.get((entity, r), "")
    same(entity, c["baseline"], "historical eager replay")
