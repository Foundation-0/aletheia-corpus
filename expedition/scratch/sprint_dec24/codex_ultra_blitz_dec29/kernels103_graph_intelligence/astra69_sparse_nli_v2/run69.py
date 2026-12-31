"""Single guarded GPU worker. Seal all seeds before scoring any test battery."""

import os, sys, time, traceback, gc
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from evaluate69 import *

os.chdir(SRC)
need(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1", "guard")
from worker58 import Meter
import streams48 as raw
import design48 as old
from models69 import torch, E, rebuild, train, infer, fingerprint, initialize_nli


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
        (fingerprint(n) if k == "probe" else pin(n)) == stats["models"][k]["final"]
        for k, n in nets.items()
    )


def parity(s,p,tape,stats):
    previous=load(PREV/"LOCK.json")["parameters"][str(s)]
    if previous["pointer"]!=stats["pointer"] or previous["models"]["probe"]!=stats["models"]["probe"]:
        return False
    if p==5:
        return True
    ref=restore(PREV/tape_name(s,p))
    return list(tape)==list(ref) and all(v[:2]==ref[t][:2] and v[2]["ptr"]==ref[t][2]["ptr"] and v[2]["probe"]==ref[t][2]["probe"] for t,v in tape.items())

def controls(enc, ptr, nets, s, p, tape, stats):
    rows = pairs(s, p)[::2]
    subset = [r["text"] for r in rows[:84]]
    suffixes = []
    changes = []
    for suffix in ("rd was erased.", "rd remains intact."):
        ss = [
            v for t in subset for v in closed((t + " The next reco" + suffix).encode())
        ]
        need(ss[::2] == subset, "prefix boundaries")
        observations = infer(enc, ptr, nets, ss)
        changes.append(observations[::2])
        suffixes.append(observations[1::2])
    alias, changed = renamed(s, p)
    vals = infer(enc, ptr, nets, changed)
    # Rerun the pointer on every scrambled retrieval sentence. No gate can return a
    # nonempty target outside the set of emitted objects in an initially empty ledger.
    stream_texts=list(dict.fromkeys(t for c in cases(s,p) for t in [c["q"]]+[row[0] for row in c["rows"]]))
    modified=[re.sub("[A-Za-z]+",lambda m:alias.get(m[0],m[0]),t) for t in stream_texts]
    scramble=dict(zip(stream_texts,infer(enc,ptr,nets,modified,"4"),strict=True))
    null_current=sum(int(r["cls"]==0 and v[1][:3]==[r["gold"][0],[r["gold"][1]],r["gold"][2]]) for r,v in zip(rows,vals,strict=True))
    null_retrieval=sum(int(c["target"] in {scramble[t][1][2] for t in [c["q"]]+[r[0] for r in c["rows"]]}) for c in cases(s,p))
    archive(
        f"controls_{key(s, p)}.json.gz",
        dict(prefix=changes, suffix=suffixes, changes=vals,scramble=scramble),
    )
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
        provenance=bound == 504 and exact > 0 and null_current==null_retrieval==0,
        parity=parity(s,p,tape,stats),
        sparse=all(
            bool(op[2]) == ("answer" in sc) for _, op, sc in list(tape.values()) + vals
        )
        and not any(tape[t][1][2] for t in fillers(p)),
        invariant=all(
            sc["zero"][0] == sc["zero"][1] == sc["zero"][2]
            for _, op, sc in list(tape.values()) + vals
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
        j = (SEEDS.index(s) + p + LENS.index(c["length"])) % 3
        if i != 4 * j + (p + SEEDS.index(s) + LENS.index(c["length"])) % 4:
            continue
        data = " ".join(seq).encode("ascii")
        order = list(range(len(ARMS)))
        random.Random(seed_for(s, p) + ci).shuffle(order)
        for j in order:
            a = ARMS[j]
            label = f"{key(s, p)}_{ci}_{a}"
            before = len(enc.invocations)

            def work():
                ts = closed(data)
                need(ts == seq, "timed segmentation")
                vals = infer(enc, ptr, nets, ts, a)
                need(sum(v[0] for v in vals) == c["length"], "BPE")
                return replay(c, ts, vals, j, entries[a]["cut"])

            torch.cuda.synchronize()
            torch.cuda.reset_peak_memory_stats()
            obs = board.measure(label, c["length"], work)
            need(obs == observed[a][ci], "timed replay " + label)
            calls = enc.invocations[before:]
            expected = sum(bool(tape[t][1][2]) for t in seq) if j in PRIORITY else 0
            need(sum(u["proposed"] for u in calls) == expected, "call count")
            yield dict(
                calls=calls,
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
    write("ESCALATION_UNLOCK.json",dict(verdict=sha(ROOT/"STAGE1_VERDICT.json"),
        lock=sha(ROOT/"LOCK.json"),winner=selected[0],unlocked_ns=time.time_ns()),True)
    old.select("new")
    scores = []
    long_timings = []
    for s in SEEDS:
        ptr, nets = models[s]
        need(stable(ptr, nets, lock["parameters"][str(s)]), "frozen OOD")
        samples = list(old.samples(s, "new"))
        bank = list(dict.fromkeys([r[-1] for r in samples] + raw.corpus(s)))
        tape = dict(zip(bank, infer(enc, ptr, nets, bank), strict=True))
        archive(f"OOD58_{s}.json.gz", tape)
        lens = {t: v[0] for t, v in tape.items()}
        by = raw.partitions(lens)
        for a in [*selected,"0a","4"]:
            j = ARMS.index(a)
            cut = lock["entries"][str(s)][a]["cut"]
            for kind, cue, frame, _, x, r, y, t in samples:
                _, op, sc = tape[t]
                gold=old.LABEL[old.KINDS.index(kind)]
                target=(0,0,2,3,3,3,1,0)[old.KINDS.index(kind)]
                for intervention in (0,1,2):
                    ledger=Ledger()
                    if intervention:
                        ledger.step(x,[r],y if intervention==1 else x,1.,0)
                    state=D.state(ledger,op)
                    raw_y=target if j==6 else D.choose(sc[MODEL[j]][state],cut) if op[2] or j==0 else 3
                    act=execute(j,state,gate(j,state,raw_y))
                    code,_=D.apply(ledger,op,act)
                    scores.append(
                        dict(
                            layer="AB",
                            arm=a,
                            seed=s,
                            kind=kind,
                            frame=frame,
                            state=state,intervention=intervention,code=code,raw_target=target,
                            exact=op[:3] == [x, [r], y],
                            text=t,
                            action=act,
                            raw=raw_y,
                            target=gold,
                            hit=int((0, 2, 1, 1)[raw_y] == gold),
                        )
                    )
            for length in old.LENGTHS:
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

                        def eval_one(vals):
                            ann=dict.fromkeys(tr["base"],0)
                            ann.update({u:(1 if branch=="retract" else 0 if branch=="update" else 3) for u in tr["branches"][branch]})
                            ledger, answer, events = trace(seq, vals, j, cut,ann)
                            return dict(
                                hit=int(
                                    answer == target
                                    and bool(vals[-1][1][0])
                                    and not vals[-1][1][2]
                                ),
                                ledger=pin(ledger.packed().hex()),
                                answer=answer,
                                events=events,
                                clauses=len(vals),
                                proposals=sum(bool(v[1][2]) for v in vals),
                            )

                        res = eval_one([tape[t] for t in seq])
                        scores.append(
                            dict(
                                layer="C",
                                arm=a,
                                length=length,
                                seed=s,
                                i=i,
                                branch=branch,
                                target=target,
                                **res,
                            )
                        )
                        if a in selected and s == SEEDS[0] and i == 3 and branch == "clean":
                            tag = f"OOD58_{length}_{a}"
                            data = " ".join(seq).encode("ascii")

                            def work():
                                ts = closed(data)
                                need(ts == seq, "long segmentation")
                                return eval_one(infer(enc, ptr, nets, ts, a))

                            before = len(enc.invocations)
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
                                    calls=enc.invocations[before:],
                                    peak=torch.cuda.max_memory_allocated(),
                                    reserved=torch.cuda.max_memory_reserved(),
                                )
                            )
        archive("STAGE2.json.gz", dict(scores=scores, timings=long_timings))
    write(
        "STAGE2.json",
        dict(
            arms=selected,
            sha256=sha(ROOT / "STAGE2.json.gz"),
            lock=sha(ROOT / "LOCK.json"),
        ),
        True,
    )


def run(board, info):
    enc = E.Frozen("instruct", "astra69")
    info["encoder_open"] = enc.before
    need(
        enc.before == load("MODELS.json")["models"]["instruct"]["fingerprint"],
        "encoder",
    )
    initialize_nli(enc)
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
        nets, stats, candidates = train(enc, ptr, s, pairs(s, 0))
        need(
            stats["models"]["probe"]["final"]
            == load(PREV / "LOCK.json")["parameters"][k]["models"]["probe"]["final"],
            "probe parity",
        )
        models[s] = (ptr, nets)
        params[k] = dict(pointer=ref, **stats)
        ss=texts(s,1)
        tape=dict(zip(ss,infer(enc,ptr,nets,ss),strict=True))
        val[k] = validate(s,tape,stats,nets,candidates)
        need(parity(s,1,tape,params[k]),"validation parity")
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
            batteries=list(PARTS[2:]),
        ),
        True,
    )
    checks = {}
    results = {}
    for p in TEST:
        for s in SEEDS:
            ptr, nets = models[s]
            k = key(s, p)
            tape = get_split(enc, ptr, nets, s, p)
            checks[k] = controls(enc, ptr, nets, s, p, tape, params[str(s)])
            results[k] = test(s, p, tape, entries[str(s)], checks[k])
            if p<5:
                ref=load(PREV/"STAGE1_VERDICT.json")["batteries"][k]
                need(all(results[k][field]==ref[field] for field in ("contexts","streams")) and
                    all(results[k]["arms"][a][field]==ref["arms"][a][field] for field in ("counts","cut","correct","hops") for a in ("0a","4")),"reference replay")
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
    if verdict["stage2"]:
        escalation(enc, models, lock, board)
    timings = []
    for s in SEEDS:
        ptr, nets = models[s]
        for p in TEST:
            tape = restore(tape_name(s, p))
            for row in measure(enc, ptr, nets, s, p, tape, entries[str(s)], board):
                timings.append(row)
            write("TIMINGS.json", timings)
    write("NLI_CALLS.json", enc.invocations, True)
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
