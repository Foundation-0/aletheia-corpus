"""One guarded run. No model tensors are serialized."""

from pathlib import Path
import gc, gzip, json, os, sys, time, random, re, traceback

sys.path.insert(0, str(Path(__file__).resolve().parent))
from design64 import *

os.chdir(SRC)
need(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1", "guard")
from worker58 import Meter
import torch
import engine55 as E
import streams48 as raw
from models64 import rebuild, train, infer, fingerprint
from replay64 import texts, search, select, test_seed, decision, index_tape, replay
from calibrate64 import count


def output(p, x):
    write(ROOT / p, x)


def archive(p, x):
    (ROOT / p).write_bytes(
        gzip.compress(
            json.dumps(x, allow_nan=False, separators=(",", ":")).encode(), mtime=0
        )
    )


def methods(nets):
    return dict(enumerate(nets))


def split(enc, ptr, nets, s, p):
    ss = texts(s, p)
    values = infer(enc, ptr, methods(nets), ss)
    data = dict(zip(ss, values, strict=True))
    archive(f"{PARTS[p]}_{s}.json.gz", data)
    return data


def closed(data):
    return [t for j, t in raw.boundaries(data)]


def mutations(enc, ptr, nets, s, tape, locked):
    rows = list(pairs(s, 2))[::2]
    subset = [t["text"] for t in rows[:84]]
    a, b = [], []
    for i, t in enumerate(subset):
        left = (t + " The next reco").encode()
        a.extend(closed(left + b"rd was erased."))
        b.extend(closed(left + b"rd remains intact."))
    aa = infer(enc, ptr, methods(nets), a)
    bb = infer(enc, ptr, methods(nets), b)
    same = sum(
        x == y == tape[t] for x, y, t in zip(aa[::2], bb[::2], subset, strict=True)
    )
    # Apply a bijection only to fixture generation, never pass names to inference.
    g = random.Random(500 + s)
    aliases = names(s + 9013, 2)
    g.shuffle(aliases)
    alias = dict(zip(names(s, 2), aliases, strict=True))
    need(not set(alias) & set(aliases), "fresh aliases")
    changed = [
        re.sub("[A-Za-z]+", lambda m: alias.get(m[0], m[0]), t["text"]) for t in rows
    ]
    vals = infer(enc, ptr, methods(nets), changed)
    exact = valid = clean = 0
    for t, sentence, (_, op, z) in zip(rows, changed, vals, strict=True):
        x, r, y = t["gold"]
        exact += op[:3] == [alias[x], [r], alias[y]]
        valid += bool(op[2])
        words = set(re.findall("[A-Za-z]+", sentence))
        clean += int(
            all(not q or q in words for q in [op[0], op[2]]) and sentence != t["text"]
        )
    abstain = count(
        [r for r in rows],
        [tape[t["text"]][1] for t in rows],
        [[0, 0, 0, 1]] * len(rows),
        [0, 0],
    )
    tests = dict(
        future=same == len(subset) and a[1::2] != b[1::2],
        names=clean == len(rows) and exact > 0 and valid > 0,
        abstain=not gates(abstain, 36)[0] and not g5(0, 0, 72, [0] * 4),
        no_ledger=all(v[2]["2"][0] == v[2]["2"][1] == v[2]["2"][2] for v in vals),
        frozen=[fingerprint(net) for net in nets]
        == [m["final"] for m in locked["models"]]
        and fingerprint(ptr) == locked["pointer"]["sha256"],
    )
    return {
        "pass": all(tests.values()),
        "tests": tests,
        "prefix_identical": same,
        "prefix_cases": len(subset),
        "prefix_sha": pin(aa[::2]),
        "future_sha": pin(bb[::2]),
        "changed": len(rows),
        "source_bound": clean,
        "renamed_valid": valid,
        "renamed_exact": exact,
        "renamed_sha": pin(vals),
        "abstain_counts": abstain,
    }


def measure(enc, ptr, nets, s, tape, results, board):
    lens, by = index_tape(tape, 2)
    out = []
    for ci, c in enumerate(streams(s, 2)):
        if c["i"] >= 4:
            continue
        seq = list(sequence(s, c, lens, by))
        # Preconstruct raw bytes. Reparse, retokenize, encode and score inside the timer.
        data = " ".join(seq).encode("ascii")
        order = list(range(6))
        random.Random(s + ci).shuffle(order)
        for a in order:
            tag = f"{s}_{c['length']}_{c['i']}_{a}"
            nets_now = {} if a == 5 else {a: nets[a]}
            cut = results[a]["cut"]

            def evaluate():
                ss = closed(data)
                need(ss == seq, "clause boundaries")
                tape_now = infer(enc, ptr, nets_now, ss)
                need(sum(v[0] for v in tape_now) == c["length"], "length")
                return replay(c, ss, tape_now, a, cut)

            torch.cuda.synchronize()
            torch.cuda.reset_peak_memory_stats()
            v = board.measure(tag, c["length"], evaluate)
            need(v == results[a]["ret"][ci], "live vs offline replay " + tag)
            out.append(
                dict(
                    tag=tag,
                    seed=s,
                    length=c["length"],
                    i=c["i"],
                    hops=c["h"],
                    arm=ARMS[a],
                    condition=c["condition"],
                    clauses=len(seq),
                    correct=v["hit"],
                    peak_MiB=torch.cuda.max_memory_allocated() / 2**20,
                )
            )
        print("timed", s, c["length"], c["i"], flush=True)
    return out


def run(board, info):
    enc = E.Frozen("instruct", "scope")
    info["encoder_open"] = enc.before
    need(
        enc.before == load("MODELS.json")["models"]["instruct"]["fingerprint"],
        "encoder",
    )
    models = {}
    locked = {}
    validation = {}
    for s in SEEDS:
        key = str(s)
        print("rebuilding", s, flush=True)
        ptr, ref = rebuild(enc, s)
        nets, train_receipt = train(enc, ptr, s, list(pairs(s, 0)))
        train_receipt["pointer"] = ref
        locked[key] = train_receipt
        models[s] = (ptr, nets)
        val = split(enc, ptr, nets, s, 1)
        validation[key] = search(s, 1, val)
        del val
        print(
            "validation",
            s,
            [k["feasible_cells"] for k in validation[key]["models"]],
            flush=True,
        )
        gc.collect()
        torch.cuda.empty_cache()
    primary = select(validation)
    output("VALIDATION.json", validation)
    lock = dict(
        parameters=locked,
        primary=primary,
        validation=sha(ROOT / "VALIDATION.json"),
        registered=sha(ROOT / "PREREGISTRATION.json"),
        thresholds={
            s: [d["witness"] for d in x["models"]] for s, x in validation.items()
        },
        locked_ns=time.time_ns(),
    )
    output("LOCK.json", lock)
    output(
        "TEST_OPEN.json", dict(lock=sha(ROOT / "LOCK.json"), opened_ns=time.time_ns())
    )
    info["fit_peak_MiB"] = torch.cuda.max_memory_allocated() / 2**20
    checks = {}
    tests = {}
    scores = {}
    tapes = {}
    for s in SEEDS:
        ptr, nets = models[s]
        key = str(s)
        t = split(enc, ptr, nets, s, 2)
        tapes[s] = t
        checks[key] = mutations(enc, ptr, nets, s, t, locked[key])
        scores[key] = test_seed(s, t, validation[key])
        tests[key] = search(s, 2, t)
        print(
            "test",
            s,
            [(v["correct"], v["gates"]) for v in scores[key]],
            checks[key],
            flush=True,
        )
    output("CAUSALITY.json", checks)
    output("TEST_FRONTIERS.json", tests)
    verdict = decision(scores, primary, checks)
    output("STAGE1_VERDICT.json", verdict)
    print("decision", verdict["verdict"], ARMS[primary], flush=True)
    timings = []
    for s in SEEDS:
        ptr, nets = models[s]
        timings.extend(measure(enc, ptr, nets, s, tapes[s], scores[str(s)], board))
        for net, d in zip(nets, locked[str(s)]["models"], strict=True):
            need(fingerprint(net) == d["final"], "end freeze")
        need(fingerprint(ptr) == locked[str(s)]["pointer"]["sha256"], "pointer freeze")
        output("TIMINGS.json", timings)
    info["encoder_close"] = E.fingerprint(enc.net)
    need(info["encoder_close"] == enc.before, "encoder drift")
    info["frozen"] = True
    del enc.net


def main():
    pr = load(ROOT / "PREREGISTRATION.json")
    need(not (ROOT / "TEST_OPEN.json").exists(), "test already opened")
    need(
        sha(ROOT / "PREREGISTRATION.json")
        == (ROOT / "PREREGISTRATION.sha256").read_text().split()[0],
        "seal",
    )
    for k, v in pr["hashes"].items():
        need(sha(ROOT / k) == v, k)
    need(audit() == pr["splits"] and not weights(), "inputs")
    torch.set_num_threads(2)
    torch.cuda.set_device(0)
    torch.cuda.init()
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    torch.cuda.reset_peak_memory_stats()
    info = dict(
        start_ns=time.time_ns(),
        torch=str(torch.__version__),
        device=torch.cuda.get_device_name(),
        guard=True,
        offline=True,
        initial_bytes=torch.cuda.memory_allocated(),
        registered=sha(ROOT / "PREREGISTRATION.json"),
    )
    need("3080" in info["device"], "device")
    board = Meter()
    good = False
    try:
        run(board, info)
        good = True
    except BaseException as exc:
        traceback.print_exc()
        traceback.clear_frames(exc.__traceback__)
    finally:
        torch.cuda.synchronize()
        gc.collect()
        torch.cuda.empty_cache()
        torch.cuda.synchronize()
        info.update(
            allocated_bytes=torch.cuda.memory_allocated(),
            reserved_bytes=torch.cuda.memory_reserved(),
            end_ns=time.time_ns(),
            success=good,
        )
        power = board.finish()
        archive("NVML.json.gz", power)
        output("WORKER.json", info)
        print(info, flush=True)
    need(good and info["allocated_bytes"] == 0, "worker failed")


if __name__ == "__main__":
    main()
