"""Single guarded GPU worker. Seal all seeds before scoring either test battery."""

import os, sys, time, traceback, gc
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from evaluate66 import *

os.chdir(SRC)
need(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1", "guard")
from worker58 import Meter
import streams48 as raw
import design48 as old
from models66 import torch, E, rebuild, train, infer, fingerprint


def get_split(enc, ptr, nets, s, p):
    if p > 1:
        need(read("TEST_OPEN.json")["lock"] == sha(ROOT / "LOCK.json"), "test access")
    ss = texts(s, p)
    tape = dict(zip(ss, infer(enc, ptr, nets, ss), strict=True))
    archive(tape_name(s, p), tape)
    return tape


def closed(data):
    return [t for j, t in raw.boundaries(data)]


def stable(ptr, nets, stats):
    return fingerprint(ptr) == stats["pointer"]["sha256"] and all(
        fingerprint(n) == stats["models"][k]["final"] for k, n in nets.items()
    )


def controls(enc, ptr, nets, s, p, tape, stats):
    rows = pairs(s, p)[::2]
    subset = [r["text"] for r in rows[:84]]
    changes = []
    for suffix in ("rd was erased.", "rd remains intact."):
        ss = [
            v for t in subset for v in closed((t + " The next reco" + suffix).encode())
        ]
        need(ss[::2] == subset, "prefix boundaries")
        changes.append(infer(enc, ptr, nets, ss)[::2])
    alias, changed = renamed(s, p)
    vals = infer(enc, ptr, nets, changed)
    archive(f"controls_{key(s, p)}.json.gz", dict(prefix=changes, changes=vals))
    exact = bound = 0
    for r, t, (_, op, _) in zip(rows, changed, vals, strict=True):
        x, j, y = r["gold"]
        exact += op[:3] == [alias[x], [j], alias[y]]
        bound += t != r["text"] and all(
            not w or w in re.findall("[A-Za-z]+", t) for w in (op[0], op[2])
        )
    null = controlled_null(s, p, tape)
    return dict(
        prefix=changes[0] == changes[1] == [tape[t] for t in subset],
        provenance=bound == 504 and exact > 0,
        noledger=all(
            sc["noledger"][0] == sc["noledger"][1] == sc["noledger"][2]
            for _, _, sc in list(tape.values()) + vals
        ),
        null=null,
        frozen=stable(ptr, nets, stats),
    )


def controlled_null(s, p, tape):
    rows, ops, _, _ = probes(s, p, tape, "gold")
    eff = [
        effect(t, o, D.choose([0, 0, 0, 1], [0, 0]))
        for t, o in zip(rows, ops, strict=True)
    ]
    counts = [sum(v) for v in zip(*eff, strict=True)]
    return (
        not any(counts[:6])
        and not D.gates(counts[:6], 72)[0]
        and not D.g5(0, 0, 72, [0] * 4)
    )


def measure(enc, ptr, nets, s, p, tape, entries, board):
    _, sequences = contexts(s, p, tape)
    observed = {a: restore(f"paths_{key(s, p)}_{a}.json.gz") for a in ARMS}
    for ci, (c, seq) in enumerate(zip(cases(s, p), sequences, strict=True)):
        i = c["i"]
        if (
            i >= 12
            or i % 4 != (SEEDS.index(s) + LENS.index(c["length"]) + i // 4 + p) % 4
        ):
            continue
        data = " ".join(seq).encode("ascii")
        order = list(range(7))
        random.Random(seed_for(s, p) + ci).shuffle(order)
        for j in order:
            a = ARMS[j]
            label = f"{key(s, p)}_{ci}_{a}"
            use = {} if j == 6 else {MODEL[j]: nets[MODEL[j]]}

            def work():
                ts = closed(data)
                need(ts == seq, "timed segmentation")
                vals = infer(enc, ptr, use, ts)
                need(sum(v[0] for v in vals) == c["length"], "BPE")
                return replay(c, ts, vals, j, entries[a]["cut"])

            torch.cuda.synchronize()
            torch.cuda.reset_peak_memory_stats()
            obs = board.measure(label, c["length"], work)
            need(obs == observed[a][ci], "timed replay " + label)
            yield dict(
                tag=label,
                split=PARTS[p],
                seed=s,
                ci=ci,
                length=c["length"],
                arm=a,
                hop=c["h"],
                condition=c["condition"],
                correct=obs["hit"],
                clauses=len(seq),
                peak=torch.cuda.max_memory_allocated(),
                reserved=torch.cuda.max_memory_reserved(),
                replay=pin(obs),
            )
        print("measured", key(s, p), ci, flush=True)


def escalation(enc, models, lock, board):
    verdict = read("STAGE1_VERDICT.json")
    selected = verdict["stage2"]
    need(
        selected
        and verdict["verdict"] == "SHORT_GATE_PASS"
        and decision(verdict["batteries"]) == verdict,
        "escalation",
    )
    old.select("new")
    scores = []
    long_timings = []
    for s in SEEDS:
        ptr, nets = models[s]
        use = {MODEL[ARMS.index(a)]: nets[MODEL[ARMS.index(a)]] for a in selected}
        bank = raw.corpus(s)
        tape = dict(zip(bank, infer(enc, ptr, use, bank), strict=True))
        archive(f"OOD58_{s}.json.gz", tape)
        lens = {t: v[0] for t, v in tape.items()}
        by = raw.partitions(lens)
        for length in (16384, 65536, 262144, 524288):
            for i in range(24):
                tr = raw.trial(s, length, i)
                for branch, seq, n in raw.episodes(tr, lens, by):
                    need(sum(map(lens.get, seq)) == length, "long tokens")
                    target = (
                        tr["new"]
                        if branch == "update"
                        else ""
                        if branch == "retract"
                        else tr["target"]
                    )
                    for a in selected:
                        j = ARMS.index(a)
                        cut = lock["entries"][str(s)][a]["cut"]

                        def eval_one(vals):
                            ledger, answer, _ = trace(seq, vals, j, cut)
                            return dict(
                                hit=int(
                                    answer == target
                                    and bool(vals[-1][1][0])
                                    and not vals[-1][1][2]
                                ),
                                ledger=pin(ledger.packed().hex()),
                                answer=answer,
                            )

                        res = eval_one([tape[t] for t in seq])
                        scores.append(
                            dict(
                                arm=a,
                                length=length,
                                seed=s,
                                i=i,
                                branch=branch,
                                target=target,
                                **res,
                            )
                        )
                        if (
                            length > 16384
                            and s == SEEDS[0]
                            and i == 3
                            and branch == "clean"
                        ):
                            tag = f"OOD58_{length}_{a}"

                            def work():
                                vals = infer(enc, ptr, {MODEL[j]: nets[MODEL[j]]}, seq)
                                return eval_one(vals)

                            torch.cuda.synchronize()
                            torch.cuda.reset_peak_memory_stats()
                            need(
                                board.measure(tag, length, work) == res,
                                "timed OOD replay",
                            )
                            long_timings.append(
                                dict(
                                    tag=tag,
                                    length=length,
                                    arm=a,
                                    correct=res["hit"],
                                    peak=torch.cuda.max_memory_allocated(),
                                )
                            )
        write("STAGE2.json", dict(scores=scores, timings=long_timings))


def run(board, info):
    enc = E.Frozen("instruct", "astra66")
    info["encoder_open"] = enc.before
    need(
        enc.before == load("MODELS.json")["models"]["instruct"]["fingerprint"],
        "encoder",
    )
    models = {}
    params = {}
    val = {}
    entries = {}
    for s in SEEDS:
        k = str(s)
        print("rebuilding", s, flush=True)
        ptr, ref = rebuild(enc, s)
        need(
            ref["replay"] == ref["reference"] and ref["identical"] == 384,
            "pointer identity",
        )
        nets, stats = train(enc, ptr, s, pairs(s, 0))
        models[s] = (ptr, nets)
        params[k] = dict(pointer=ref, **stats)
        tape = get_split(enc, ptr, nets, s, 1)
        val[k] = validate(s, tape)
        entries[k] = locks(stats, val[k])
        print("validation", k, entries[k], flush=True)
        del tape
        gc.collect()
        torch.cuda.empty_cache()
    info["fit_peak"] = torch.cuda.max_memory_allocated()
    write("VALIDATION.json", val, True)
    lock = dict(
        parameters=params,
        entries=entries,
        encoder=enc.before,
        validation=sha(ROOT / "VALIDATION.json"),
        registered=sha(ROOT / "PREREGISTRATION.json"),
        locked_ns=time.time_ns(),
    )
    write("LOCK.json", lock, True)
    write(
        "TEST_OPEN.json",
        dict(
            lock=sha(ROOT / "LOCK.json"),
            opened_ns=time.time_ns(),
            batteries=["T1", "T2"],
        ),
        True,
    )
    checks = {}
    results = {}
    for p in (2, 3):
        for s in SEEDS:
            ptr, nets = models[s]
            k = key(s, p)
            tape = get_split(enc, ptr, nets, s, p)
            checks[k] = controls(enc, ptr, nets, s, p, tape, params[str(s)])
            results[k] = test(s, p, tape, entries[str(s)], checks[k])
            print(
                k,
                checks[k],
                [
                    (a, v["counts"][:6], v["correct"], v["G"])
                    for a, v in results[k]["arms"].items()
                ],
                flush=True,
            )
            del tape
    write("CAUSALITY.json", checks, True)
    verdict = decision(results)
    write("STAGE1_VERDICT.json", verdict, True)
    print("decision", verdict["verdict"], verdict["stage2"], flush=True)
    timings = []
    for s in SEEDS:
        ptr, nets = models[s]
        for p in (2, 3):
            tape = restore(tape_name(s, p))
            for row in measure(enc, ptr, nets, s, p, tape, entries[str(s)], board):
                timings.append(row)
            write("TIMINGS.json", timings)
    if verdict["stage2"]:
        escalation(enc, models, lock, board)
    info["frozen"] = all(stable(*models[s], params[str(s)]) for s in SEEDS)
    info["encoder_close"] = E.fingerprint(enc.net)
    need(info["frozen"] and info["encoder_close"] == enc.before, "drift")
    del enc.net


def main():
    reg = read("PREREGISTRATION.json")
    need(
        sha(ROOT / "PREREGISTRATION.json")
        == (ROOT / "PREREGISTRATION.sha256").read_text().split()[0],
        "seal",
    )
    need(
        not (ROOT / "LOCK.json").exists() and not (ROOT / "TEST_OPEN.json").exists(),
        "sealed",
    )
    for f, h in reg["hashes"].items():
        need(sha(ROOT / f) == h, f)
    need(not weights() and audit() == reg["audit"], "fixtures")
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
    success = False
    try:
        run(board, info)
        success = True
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
            success=success,
            WEIGHTS=len(weights()),
        )
        power = board.finish()
        archive("NVML.json.gz", power)
        write("WORKER.json", info)
        write("GPU_TEARDOWN.json", info)
        print(info, flush=True)
    need(
        success
        and not (info["allocated_bytes"] or info["reserved_bytes"] or info["WEIGHTS"]),
        "worker failure",
    )


if __name__ == "__main__":
    main()
