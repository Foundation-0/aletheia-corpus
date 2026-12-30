"""Receipt validation, NVML integration and input parity in the standard library."""

from analysis55 import *
from lock55 import SOURCES, seals
from register55 import plan
import ast, operator
from bisect import bisect_left, bisect_right

SERVE = ["serve_ladder", "serve_first", "serve_second", "serve_dense"]
TEST = ["test_" + m + "0x" + str(s) for m in MODELS for s in SEEDS]
EVALUATIONS = TEST + ["live_cuts", "live_0", "live_1", "live_2"] + SERVE
LABELS = ["fit_instruct", "fit_base", *EVALUATIONS, *[s + "fresh" for s in EVALUATIONS]]


def power_trace(tag):
    return json.loads(gzip.decompress(Path(tag + ".power.gz").read_bytes()))


def serving_labels():
    return [label + ("fresh" if domain() == "fresh" else "") for label in SERVE]


def expected_model(label):
    return "base" if label.startswith(("test_base", "fit_base")) else "instruct"


def verify_freeze(label, run, freeze, models, after):
    m = expected_model(label)
    h = models[m]["fingerprint"]
    check(
        freeze["worker"] == label
        and freeze["model"] == m
        and freeze["parameters"] == 1543714304
        and freeze["trainable"] == 0,
        "model identity",
    )
    check(
        run["opening_sha256"] == h == run["closing_sha256"] == freeze["before"] == freeze["after"],
        "model fingerprint",
    )
    check(
        run["guard"] == run["offline"] == "1" and run["device"] == "NVIDIA GeForce RTX 3080 Laptop GPU",
        "device",
    )
    check(run["state"] == "ok" and run["cleanup_ok"] is True and run["cleanup_bytes"] == 0, "worker cleanup")
    check(
        run["start"] <= freeze["start"] < freeze["end"] <= run["end"] < after[0]
        and 0 < run["end"] - run["start"] < 600 * 10**9,
        "worker chronology",
    )
    check(len(after) == 3 and after[1] == 0 and 0 <= after[2] < 50, "post exit")


def integral(trace, span):
    check(len(span["intervals"]) == 1, "single synchronized measurement")
    a, b = span["intervals"][0]
    ts = [x[0] for x in trace]
    check(ts[0] < a[0] < b[0] < ts[-1], "measurement bounds")
    points = [a] + trace[bisect_right(ts, a[0]) : bisect_left(ts, b[0])] + [b]
    sec = (b[0] - a[0]) * 1e-9
    area = sum((v[0] - u[0]) * (v[1] + u[1]) for u, v in zip(points, points[1:]))
    j = area / 2e12
    n = span["tokens"]
    check(
        n in LENGTHS
        and len(points) > 50
        and sec > 0
        and j > 0
        and all(0 < s[1] < 200000 and s[2] > 0 for s in points),
        "telemetry range",
    )
    stats = dict(
        samples=len(points),
        seconds=sec,
        joules=j,
        nvml_avg_power_w=j / sec,
        energy_j_per_tok=j / n,
        energy_tok_per_j=n / j,
        energy_wh_run=j / 3600,
    )
    check(span == dict(stats, intervals=span["intervals"], tokens=n), "power integral")
    return stats, max(x[2] for x in points)


def verify_telemetry(power, run):
    trace = power["trace"]
    check(power["units"] == ["monotonic_ns", "mW", "bytes"] and len(trace) >= 100, "NVML sample count")
    check(all(0 < t and 0 < p < 200000 and 0 < mem <= 8192 * 1048576 for t, p, mem in trace), "NVML units")
    check(
        all(b[0] > a[0] for a, b in zip(trace, trace[1:])) and max(x[2] for x in trace) == run["board_peak"],
        "NVML trace",
    )


def phase_status(label):
    """Classify the original receipts. Never infer a successful exit from score files."""

    def exists(ext):
        return Path("raw/" + label + "." + ext).is_file()

    files = {
        e for e in ("pre_mib", "mem_kib", "run.json", "power.gz", "freeze.json", "post_mib") if exists(e)
    }
    if not files:
        return "absent"
    if len(files) == 6:
        return "complete"
    check(files == {"pre_mib", "mem_kib", "run.json", "power.gz"}, "partial receipt set")
    run = obj("raw/" + label + ".run.json")
    check(
        run["cleanup_ok"] is False
        and run["cleanup_bytes"] > 0
        and not {"state", "opening_sha256", "closing_sha256"}.intersection(run),
        "incomplete worker evidence",
    )
    return "incomplete"


def inventory():
    # Require the complete plan or the recorded interrupted prefix. A missing file
    # in a completed run cannot silently downgrade the coverage expected here.
    states = [phase_status(label) for label in LABELS]
    stop = LABELS.index("test_base0x24043fresh")
    check(
        states == ["complete"] * len(LABELS)
        or states == ["complete"] * stop + ["incomplete"] + ["absent"] * (len(LABELS) - stop - 1),
        "worker sequence",
    )
    check(
        {p.name.split(".")[0] for p in Path("raw").glob("*.run.json")}
        == {label for label, state in zip(LABELS, states) if state != "absent"},
        "run inventory",
    )
    rows = []
    for label, state in zip(LABELS, states, strict=True):
        fresh = label.endswith("fresh")
        base = label.removesuffix("fresh")
        bank = "shared" if base.startswith("fit_") else "OOD-55" if fresh else "OOD-37"
        folder = "raw/fresh/" if fresh else "raw/"
        if base.startswith("test_"):
            model, seed = base[5:].split("0x")
            outputs = [folder + model + seed + ".ood.gz"]
            if model == "instruct":
                outputs.extend(
                    folder + model + seed + "." + x + ".gz"
                    for x in ["lengths", "events", "trials", "stage", "scores"]
                )
        elif base.startswith("serve_"):
            outputs = ["raw/" + label + ".serving.json"]
        elif base == "live_cuts":
            outputs = [folder + x + ".gz" for x in ["cuts", "pressure"]]
        elif base.startswith("live_"):
            outputs = [folder + "live" + str(SEEDS[int(base[-1])]) + ".gz"]
        else:
            outputs = ["raw/" + expected_model(label) + str(s) + ".val.json" for s in SEEDS]
        check(all(Path(f).is_file() == (state != "absent") for f in outputs), "phase outputs " + label)
        rows.append(dict(bank=bank, worker=label, status=state, expected_outputs=" ".join(outputs)))
    return rows


def worker_table(labels=LABELS):
    pr = obj("PREREGISTRATION.json")
    lock = obj("LOCK.json")
    op = obj("TEST_OPEN.json")
    previous = 0
    rows = []
    for label in labels:
        tag = "raw/" + label
        status = phase_status(label)
        if status == "absent":
            continue
        complete = status == "complete"
        run = obj(tag + ".run.json")
        fr = obj(tag + ".freeze.json") if complete else {}

        power = power_trace(tag)
        post = list(map(int, Path(tag + ".post_mib").read_text().split())) if complete else [None] * 3
        pre, free = map(int, Path(tag + ".pre_mib").read_text().split(","))
        mem = int(Path(tag + ".mem_kib").read_text())
        check(
            0 <= pre <= 5 and free > 7400 and mem >= 10485760 and previous < run["start"], "guard admission"
        )
        if complete:
            verify_freeze(label, run, fr, pr["models"], post)
        else:
            check(
                run["guard"] == run["offline"] == "1"
                and run["device"] == "NVIDIA GeForce RTX 3080 Laptop GPU"
                and run["start"] < run["end"]
                and run["cleanup_bytes"] <= run["peak_bytes"],
                "partial worker",
            )
        verify_telemetry(power, run)
        if not label.startswith("serve_"):
            check(not power["meters"], "unexpected serving")
        for f, h in pr["inputs"].items():
            if f.endswith((".py", ".cu", ".sh")) and f != "compile.sh":
                check(run["sources"][f] == h, "registered input " + f)
        if label.startswith("fit"):
            check(pr["registered_ns"] < run["start"] and post[0] < lock["locked_ns"], "fit chronology")
            for r, s in zip(fr["fits"], SEEDS, strict=True):
                check(fr["start"] <= r["start"] < r["end"] <= fr["end"] and r["seed"] == s, "head fit")
                check(r["sha"] == lock["artifacts"]["raw/" + fr["model"] + str(s) + ".pt"], "trained head")
        else:
            check(run["start"] > op["opened_ns"] and not fr.get("fits"), "held phase")
            for f, h in lock["sources"].items():
                if f.endswith(".py"):
                    check(run["sources"][f] == h, "locked eval source")
        # Serving resets the allocator high-water mark before each timed arm.
        # The raw worker value only covers the final reset interval.
        peak = run["peak_bytes"]
        if label.startswith("serve_"):
            measurements = obj(tag + ".serving.json")
            check(peak >= measurements[-1]["allocated"], "final interval peak")
            peak = max([peak] + [r["allocated"] for r in measurements])
        previous = post[0] if complete else run["end"]
        rows.append(
            dict(
                worker=label,
                status=status,
                device=run["device"],
                torch=run["torch"],
                model=expected_model(label),
                before=fr.get("before"),
                after=fr.get("after"),
                start=run["start"],
                end=run["end"],
                elapsed=(run["end"] - run["start"]) / 1e9,
                exit=post[1],
                post_ns=post[0],
                pre_MiB=pre,
                post_MiB=post[2],
                guard=run["guard"],
                available_KiB=mem,
                offline=run["offline"],
                peak_bytes=peak,
                cleanup_bytes=run["cleanup_bytes"],
                cleanup_ok=run["cleanup_ok"],
            )
        )
    return rows


def serving():
    rows = []
    gaps = []
    idx = 0
    lens, ev, lookup = read_bank("instruct", SEEDS[0])
    by = partitions(lens)
    for label in serving_labels():
        tag = "raw/" + label
        power = power_trace(tag)
        ms = power["meters"]
        z = obj(tag + ".serving.json")
        check(len(ms) == len(z) == (8 if label == serving_labels()[0] else 2), "paired measurements")
        for left, right in zip(z[::2], z[1::2], strict=True):
            n = LENGTHS[min(idx, 4)]
            seq = (
                sum([next(episodes(trial(SEEDS[0], 131072, i), lens, by))[1] for i in range(4)], [])
                if idx == 6
                else next(episodes(trial(SEEDS[0], n, 3), lens, by))[1]
            )
            pair = ["LOCAL", "WINNER-512K"]
            check([left["mode"], right["mode"]] == (pair[::-1] if idx % 2 else pair), "counterbalancing")
            check(
                ms[left["key"]]["intervals"][0][1][0] < ms[right["key"]]["intervals"][0][0][0], "time order"
            )
            check(
                left["token_sha"] == token_hash(seq) == right["token_sha"] and len(left["token_sha"]) == 64,
                "paired IDs",
            )
            padded = 0
            for j in range(0, len(seq), 8192):
                sub = seq[j : j + 8192]
                for lo, hi, b in [
                    (0, 16, 160),
                    (16, 24, 120),
                    (24, 32, 96),
                    (32, 48, 64),
                    (48, 80, 40),
                    (80, 256, 12),
                ]:
                    padded += math.ceil(sum(lo < lens[s] <= hi for s in sub) / b) * b * hi
            tab = Ledger()
            for s in seq:
                tab.step(*lookup[s])
            for r in [left, right]:
                check(
                    (r["n"], r["pin"]) == encoded_identity(seq, lens)
                    and r["n"] == n
                    and r["clauses"] == len(seq)
                    and r["padded"] == padded,
                    "serving stimulus",
                )
                local = r["mode"] == "LOCAL"
                check(r["proposed"] == (0 if local else sum(bool(ev[s][2]) for s in seq)), "prompt count")
                check(
                    r["event_sha"]
                    == (sha(b"") if local else sha(b"".join(struct.pack("<5q", *ev[s]) for s in seq))),
                    "timed event parity",
                )
                check(r["result"] == ("" if local else sha(tab.packed())), "serving ledger")
                check(r["key"] == r["mode"] + "_" + str(n) and ms[r["key"]]["tokens"] == n, "NVML key")
                stats, board = integral(power["trace"], ms[r["key"]])
                check(
                    2900 * 1048576 < r["allocated"] <= r["reserved"] <= 8192 * 1048576
                    and 0 <= r["prompt_ns"] < stats["seconds"] * 1e9,
                    "allocations",
                )
                rows.append(
                    dict(
                        pair=idx + 1,
                        workload=label,
                        mode=r["mode"],
                        tokens=n,
                        clauses=r["clauses"],
                        padded=padded,
                        proposals=r["proposed"],
                        batches=r["prompt_batches"],
                        prompt_seconds=r["prompt_ns"] / 1e9,
                        **stats,
                        tok_s=n / stats["seconds"],
                        allocated_MiB=r["allocated"] / 1048576,
                        reserved_MiB=r["reserved"] / 1048576,
                        board_MiB=board / 1048576,
                        pin=r["pin"],
                        token_sha=r["token_sha"],
                    )
                )
            idx += 1
    for pair in range(1, 9):
        sub = [r for r in rows if (r["pair"] == pair if pair != 8 else r["pair"] in [5, 6])]

        def total(k, mode):
            return sum(r[k] for r in sub if r["mode"] == mode)

        def delta(k):
            return (total(k, "WINNER-512K") / total(k, "LOCAL") - 1) * 100

        gaps.append(
            dict(
                pair=pair if pair != 8 else "pooled",
                tokens=total("tokens", "WINNER-512K"),
                seconds_local=total("seconds", "LOCAL"),
                seconds=total("seconds", "WINNER-512K"),
                joules_local=total("joules", "LOCAL"),
                joules=total("joules", "WINNER-512K"),
                nvml_avg_power_w=total("joules", "WINNER-512K") / total("seconds", "WINNER-512K"),
                energy_j_per_tok=total("joules", "WINNER-512K") / total("tokens", "WINNER-512K"),
                energy_wh_run=total("joules", "WINNER-512K") / 3600,
                energy_wh_mean=total("joules", "WINNER-512K") / 3600 / (len(sub) // 2),
                wall_pct=delta("seconds"),
                energy_pct=delta("joules"),
                tok_s=total("tokens", "WINNER-512K") / total("seconds", "WINNER-512K"),
                tok_J=total("tokens", "WINNER-512K") / total("joules", "WINNER-512K"),
            )
        )
    return dict(SERVING=rows, OVERHEAD=gaps)


@lru_cache(None)
def cached_weights(m):
    h = hashlib.sha256()
    n = 0
    with (cache(m) / "model.safetensors").open("rb") as f:
        header = json.loads(f.read(int.from_bytes(f.read(8), "little")))
        start = f.tell()
        for name, v in sorted(header.items()):
            if name == "__metadata__":
                continue
            check(name.startswith("model.") and v["dtype"] == "BF16", "frozen dtype")
            a, b = v["data_offsets"]
            count = math.prod(v["shape"])
            check(b - a == count * 2, "offset")
            n += count
            h.update(name[6:].encode() + b"\0")
            f.seek(start + a)
            for j in range(a, b, 2**20):
                h.update(f.read(min(2**20, b - j)))
    return h.hexdigest(), n


class BPE:
    """ASCII-only standard library replay of the two cached tokenizers on our fixtures."""

    def __init__(self, m, local=False):
        self.m = m
        if local:
            t = obj(cache(m) / "tokenizer.json")["model"]
            self.pairs = {tuple(s.split()): i for i, s in enumerate(t["merges"])}
            self.v = t["vocab"]
        else:
            t = json.loads(gzip.decompress(Path("inputs/bpe.gz").read_bytes()))
            self.pairs = {tuple(s.split()): i for s, i in t["ranks"].items()}
            self.v = t["vocab"]
        self.used = set()
        self.tokens = set()
        self.regex = re.compile(
            r"'s|'t|'re|'ve|'m|'ll|'d| ?[a-zA-Z]+| ?[^\sa-zA-Z\d]+|\s+(?!\S)|\s+"
            if m == "smol"
            else r"(?i:'s|'t|'re|'ve|'m|'ll|'d)|[^\r\na-zA-Z0-9]?[a-zA-Z]+|\d| ?[^\sa-zA-Z0-9]+[\r\n]*|\s*[\r\n]+|\s+(?!\S)|\s+"
        )

    @lru_cache(None)
    def encode_piece(self, s):
        a = list(s.replace(" ", "Ġ").replace("\n", "Ċ"))
        while len(a) > 1:
            rank, i = min((self.pairs.get(p, 10**9), i) for i, p in enumerate(zip(a, a[1:])))
            if rank == 10**9:
                break
            self.used.add(tuple(a[i : i + 2]))
            a[i : i + 2] = [a[i] + a[i + 1]]
        self.tokens.update(a)
        return tuple(self.v[w] for w in a)

    @lru_cache(None)
    def ids(self, s):
        check(s.isascii(), "ASCII fixtures")
        if self.m == "smol":
            pieces = [
                piece
                for seg in re.split(r"(\d)", s)
                for piece in ([seg] if seg.isdigit() else self.regex.findall(seg))
            ]
        else:
            pieces = self.regex.findall(s)
        check("".join(pieces) == s, "pretokenizer")
        return tuple(i for w in pieces for i in self.encode_piece(w))

    def encode(self, ss):
        from types import SimpleNamespace

        return [SimpleNamespace(ids=self.ids(s)) for s in ss]


def cache(m):
    info = obj("MODELS.json")["models"][m]
    return (
        Path.home()
        / ".cache/huggingface/hub"
        / ("models--" + info["repository"])
        / "snapshots"
        / info["revision"]
    )


def cpu_model_check(models=MODELS):
    rows = []
    for m in models:
        info = obj("MODELS.json")["models"][m]
        check(cache(m).name == info["revision"], "revision")
        for f in ["tokenizer.json", "config.json", "model.safetensors"]:
            check(digest(cache(m) / f) == info["files"][f], "snapshot " + f)
        h, n = cached_weights(m)
        check(h == info["fingerprint"] and n == 1543714304, "CPU model fingerprint")
        special = {
            a["content"]: a["id"] for a in obj(cache(m) / "tokenizer.json")["added_tokens"] if a["special"]
        }
        check(special["<|im_start|>"] == 151644 and special["<|im_end|>"] == 151645, "structural tokens")
        rows.append(dict(model=m, parameters=n, sha256=h, snapshot=info["revision"]))
    return rows


@lru_cache(None)
def tokenizer():
    return BPE("instruct")


def token_hash(ss):
    h = hashlib.sha256()
    for s in ss:
        u = tokenizer().ids(s)
        h.update(struct.pack("<" + "q" * len(u), *u))
    return h.hexdigest()


def length_audit(seeds=SEEDS):
    rows = []
    for seed in seeds:
        lengths, ev, bank = read_bank("instruct", seed)
        corpus = textbank("instruct", seed)
        held = [r[-1] for r in samples(seed, domain())]
        for name, ss in [("grid", corpus), (domain(), held)]:
            truth = [len(tokenizer().ids(s)) for s in ss]
            if name == "grid":
                check([lengths[s] for s in ss] == truth, "grid tokenizer")
            else:
                for m in MODELS:
                    if seed in observed_seeds(m):
                        check(one(root(m, seed) + ".ood.gz")["lens"] == truth, "tokenizer")
            rows.append(
                dict(
                    seed=seed,
                    bank=name,
                    clauses=len(ss),
                    tokens=sum(truth),
                    maximum=max(truth),
                    sha256=token_hash(ss),
                )
            )
    return rows


def byte_tokens():
    """Supplement the GPU fork audit by reconstructing every complete path on CPU."""
    tok = tokenizer()
    results = []
    for i, seed in enumerate(SEEDS):
        lens, _, _ = read_bank("instruct", seed)
        by = partitions(lens)
        for n in LENGTHS if i == 0 else LENGTHS[-1:]:
            for b, seq, _ in episodes(trial(seed, n, i or 3), lens, by):
                source = b"".join(b" " + s.encode("ascii") for s in seq)
                h = hashlib.sha256()
                total = 0
                for (_, s), target in zip(boundaries(source), seq, strict=True):
                    check(s == target, "byte boundary")
                    # Only CPU evidence reconstruction reuses the previously checked BPE expansions.
                    # The GPU direct byte path has no access to cached clause encodings.
                    ids = tok.ids(s)
                    check(len(ids) == lens[target], "retokenization")
                    h.update(struct.pack("<" + "q" * len(ids), *ids))
                    total += len(ids)
                check(total == n and h.hexdigest() == token_hash(seq), "complete token sequence")
                results.append(
                    dict(
                        seed=seed,
                        length=n,
                        condition=b,
                        clauses=len(seq),
                        bytes=len(source),
                        raw_sha=sha(source),
                        token_sha=h.hexdigest(),
                    )
                )
    return results


def tokenizer_subset():
    """Only BPE merges selected on the fixture vocabulary can affect its replay."""
    tok = BPE("instruct", local=True)
    previous = domain()
    for bank in ["ood", "fresh"]:
        select(bank)
        for s in SEEDS:
            for t in textbank("instruct", s) + [r[-1] for r in samples(s, bank)]:
                tok.ids(t)
    select(previous)
    return dict(
        ranks={" ".join(pair): tok.pairs[pair] for pair in sorted(tok.used)},
        vocab={v: tok.v[v] for v in sorted(tok.tokens)},
    )
