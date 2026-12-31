"""Frozen tape query benchmark. CPU validation is physically separate from the guarded worker."""
import argparse
import ast
import bisect
import collections
import contextlib
import csv
import gc
import gzip
import hashlib
import importlib.metadata
import io
import json
import math
import os
import subprocess
import sys
import time
import traceback
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import symcancel74 as M
import dev74
from fractions import Fraction
import metrics74 as metrics

need, ROOT = M.need, M.ROOT
OUT = ROOT / "phase2"
REG = ROOT / "PREREGISTRATION_GPU74.json"
VOCAB = 151936
BATCH = {"ID":4, "ROT":4, "CONTROL":12, "K4":12}
WIDTH = {"ID":120, "ROT":120, "CONTROL":120, "K4":192}
N_LABELS = {"ID":3, "ROT":3, "CONTROL":3, "K4":2}
NV_HASH = "e5adb2fc5764d8c0b4d622ff6ac202c86a45a14be41fcaa9ce442fa62e4e7ad6"
DEVICE = "NVIDIA GeForce RTX 3080 Laptop GPU"


def read(p):
    return json.loads(p.read_bytes())


def archive_json(name, data):
    raw = json.dumps(data, separators=(",", ":"), allow_nan=False).encode()
    with (OUT / name).open("xb") as dst:
        dst.write(gzip.compress(raw, compresslevel=4, mtime=0))


def receipt_checks():
    proof, mut, parity = [read(ROOT / f) for f in ("VERIFICATION.json", "MUTATIONS.json", "R4_PARITY.json")]
    from verify_symcancel74 import EXPECTED_CHECKS, complete
    need(proof["checks"] == list(EXPECTED_CHECKS) and
         complete([(k,proof[k]) for k in proof["checks"]]), "manifest completeness")
    need(proof["calibration"]["fit"] == dev74.validate() and
         proof["calibration"]["sha256"] == M.sha(dev74.DEV), "dev seal")
    need(proof["status"] == "PASS" and proof["algebra"]["residual"] == "0"
         and proof["oracle"]["rows"] == 1080 and proof["oracle"]["prefix_drift"] == 0
         and proof["oracle"]["annotated_disagreements"] == 0 and not proof["torch_imported"]
         and proof["extra_weight_bytes"] == 0, "CPU proof")
    need(mut["killed"] == mut["total"] == len(mut["results"]) == 117 and not mut["survivors"]
         and all(r["killed"] and r["check"] and r["assigned"] for r in mut["results"])
         and mut["source_sha256"] == M.sha(ROOT/"src/symcancel74.py"), "mutation receipt")
    need(parity["byte_identical"] and parity["status"] == "PASS", "parity")
    for stem, name in (("verify", "VERIFICATION.json"), ("mutate", "MUTATIONS.json")):
        runs = parity["runs"][stem + "_symcancel74.py"]
        need([r["flags"] for r in runs] == [["-I","-B"], ["-I","-O","-B"], ["-I","-B","-W","error"]]
             and len({r["stdout_sha256"] for r in runs}) == 1 and
             all(r["rc"] == r["stderr_bytes"] == 0 and r["json_sha256"] == M.sha(ROOT/name)
                 and hashlib.sha256(r["stdout"].encode()).hexdigest() == r["stdout_sha256"]
                 for r in runs), "R4 modes")
    need(not M.weight_files(), "unexpected weights")
    return True


def check_lock():
    lock = ROOT / "PREREGISTRATION_GPU74.sha256"
    need(lock.read_text() == f"{M.sha(REG)}  {REG.name}\n", "registration lock")
    reg = read(REG)
    need(reg["prompts"] == M.PROMPTS and reg["gates"] == metrics.GATES and reg["calibration"] == dev74.validate()
         and reg["archive"] == M.MANIFEST and reg["guard"] == M.sha(M.GUARD)
         and reg["encoder"] == read(M.ARCHIVE/"PREREGISTRATION.json")["encoder"], "plan drift")
    for name, digest in reg["inputs"].items():
        need(M.sha(ROOT/name) == digest, "registered file " + name)
    expected = reg["inputs"] | {REG.name:M.sha(REG),lock.name:M.sha(lock)}
    lines = "".join(f"{expected[k]}  {k}\n" for k in sorted(expected))
    need((ROOT/"SHA256SUMS.txt").read_text() == lines,"seal coverage")
    receipt_checks()
    return reg


def label_ids(f):
    labels = [f.ids(x) for x in M.LETTERS]
    need(all(len(e) == 1 for e in labels) and len(set(labels)) == 3, "non-atomic labels")
    return [e[0] for e in labels]


def meter_test(f):
    # Execute only the pinned numerical integrator with a fake trace. No driver bindings.
    src = f.SRC / "worker58.py"
    tree = ast.parse(src.read_text())
    meter = next(n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == "Meter")
    finish = next(n for n in meter.body if isinstance(n, ast.FunctionDef) and n.name == "finish")
    need("self.stop.wait(0.005)" in ast.unparse(meter), "poll interval")
    stub = types.SimpleNamespace(set=lambda: None, join=lambda: None, nvmlShutdown=lambda: None)
    scope = dict(bisect=bisect, nv=stub, require=need)
    exec(compile(ast.Module(body=[finish], type_ignores=[]), "<meter arithmetic>", "exec"), scope)
    a, b = [0, 50000, 1], [10000000, 50000, 1]
    test = types.SimpleNamespace(stop=stub, thread=stub, sample=lambda: b, errors=[],
                                 trace=[a, [5000000, 150000, 1]],
                                 spans={"probe": dict(tokens=5, intervals=[[a, b]])})
    record = scope["finish"](test)["meters"]["probe"]
    need(record["samples"] == 3 and record["joules"] == 1 and record["nvml_avg_power_w"] == 100,
         "energy integration")
    return dict(simulated=True, poll_ms=5, joules=record["joules"], board_only=True)


def hardware_files(f):
    for name in ("torch", "triton", "transformers", "tokenizers"):
        need(importlib.metadata.version(name), "missing offline distribution " + name)
    if not any((Path(p)/"pynvml.py").is_file() for p in sys.path):
        need(any(M.sha(p) == NV_HASH for p in (Path.home()/".cache/uv").glob("archive-v*/**/pynvml.py")),
             "NVML Python binding missing")
    model = f.MODEL
    base = Path.home()/".cache/huggingface/hub"/("models--"+model["repository"])/"snapshots"/model["revision"]
    for name, digest in model["files"].items():
        need(M.sha(base/name) == digest, "offline snapshot " + name)
    config = read(base/"config.json")
    need(config["vocab_size"] == VOCAB and config["tie_word_embeddings"]
         and config["num_hidden_layers"] == 28 and config["torch_dtype"] == "bfloat16", "architecture")
    subprocess.run(["bash", "-n", str(ROOT/"src/guard74.sh")], check=True)
    return dict(offline_files=len(model["files"]), guard_sha=M.sha(M.GUARD),
                nvml_binding_located=True, checkpoint_sha=model["files"]["model.safetensors"])


def torch_forward(enc, torch, ids):
    import engine55 as E
    need(enc.net.config.tie_word_embeddings and len(enc.net.layers) == 28, "tied Qwen")
    index = E.cuda(ids)

    def forward(batch, last, n):
        for layer, hidden in enc.layers(E.cuda(batch)):
            if layer == 27:
                need(hidden.ndim == 3, "last layer")
                break
        else:
            raise ValueError("missing final layer")
        rows = torch.arange(len(batch), device="cuda")
        z = enc.net.norm(hidden[rows, E.cuda(last)])
        del hidden
        # The common log partition cancels in every margin and centered score.
        return (z.float() @ enc.net.embed_tokens.weight[index[:n]].float().T).tolist()
    return forward


def synthetic_forward(batch, last, n):
    result = []
    for tokens, end in zip(batch,last,strict=True):
        need(all(x==0 for x in tokens[end+1:]) and tokens[end]!=0,"right padding")
        key = bytes.fromhex(M.pin(tokens[:end+1]))
        result.append([v/16 for v in key[:n]])
    return result


class Scorer:
    def __init__(self, tok, forward):
        self.tok, self.forward = tok, forward
        self.stats = collections.defaultdict(collections.Counter)
        self.digest = hashlib.sha256()

    def begin(self, label, key):
        self.label, self.key = label, key
        self.stats[label]["queries"] += 1
        self.trace = []
        self.ids = []

    def __call__(self, kind, prompts):
        n, width, size = N_LABELS[kind], WIDTH[kind], BATCH[kind]
        stats = self.stats[self.label]
        result = []
        enc = self.tok.encode_batch(prompts, add_special_tokens=False)
        for start in range(0, len(enc), size):
            seqs = [v.ids for v in enc[start:start+size]]
            need(all(0 < len(v) <= width for v in seqs), "width overflow " + self.key)
            last = [len(v)-1 for v in seqs]
            batch = [v + [0]*(width-len(v)) for v in seqs]
            rows = self.forward(batch, last, n)
            stats[kind+"_batches"] += 1
            stats[kind+"_prompts"] += len(batch)
            stats["padded_tokens"] += width*len(batch)
            stats["tokens"] += sum(map(len, seqs))
            stats["max_"+kind] = max(stats["max_"+kind], max(last)+1)
            for seq, row in zip(seqs, rows, strict=True):
                need(len(row)==n and all(map(math.isfinite, row)), "invalid logits")
                digest = M.pin(seq)
                self.ids.append(("K4" if n==2 else "C3",digest))
                self.trace.append(dict(kind=kind,input_sha=digest,tokens=len(seq),logits=row))
                result.append(tuple(Fraction(x) for x in row))
        return result


def grid(cases, scorer, measure, progress=False):
    rows, traces = [], []
    tau = Fraction(dev74.validate()["selection"]["tau"])
    pair_counts = collections.Counter()
    for i,c in enumerate(cases):
        doc = c.row["suite"] == M.DOC
        labels = ["original","reversed","scrambled"] if doc else ["original","scrambled"]
        if progress and i%60 == 0:
            print("Grid", i, "/", len(cases), c.row["suite"], flush=True)
        graph_pin = M.pin(c.graph.edges)
        for orientation in labels:
            null = orientation == "scrambled"
            rev = orientation == "reversed"
            g = M.scramble(c.graph) if null else c.graph
            group = c.row["suite"] if c.row["suite"]!=M.OOD else "OOD-"+c.row["length"]
            key = c.key+"/"+orientation
            scorer.begin(group+"/"+orientation,key)
            it = M.evaluate(g,c.query,scorer,tau,rev)
            n = int(c.row["length"])
            primary, stats = measure(key,n,lambda it=it:next(it))
            rest,_ = measure(key+"/controls",n,lambda it=it:list(it))
            results = [primary,*rest]
            for result in results:
                rows.append(metrics.row_for(c,result,orientation,stats if result is primary else {}))
            traces.append(dict(key=key,graph=M.pin(g.edges),query=c.query,results=results,
                               observations=scorer.trace))
            edges = M.candidates(g,c.query)
            buckets = M.buckets(edges)
            pairs = sum(len(v)*(len(v)-1)//2 for v in buckets.values())
            pair_counts[orientation] += pairs
            need(len(primary["selected"])==len(buckets) and len(primary["contrasts"])==pairs and
                 len(scorer.trace)==len(edges)*3+4*pairs, "coverage "+key)
            kinds = collections.Counter(t["kind"] for t in scorer.trace)
            need(kinds["K4"]==4*pairs and kinds["ROT"]==2*len(primary["fallback"]) and
                 kinds["ID"]==len(buckets),"lazy schedule "+key)
            scorer.digest.update(bytes.fromhex(M.pin([key,sorted(scorer.ids)])))
            if doc and not null:
                k4 = [digest for kind,digest in scorer.ids if kind=="K4"]
                if rev:
                    need(k4==original_k4[2:]+original_k4[:2] and sorted(scorer.ids)==original_ids,
                         "reversed evidence")
                else:
                    original_k4,original_ids = k4,sorted(scorer.ids)
        need(graph_pin==M.pin(c.graph.edges),"graph mutated")
    totals = collections.Counter()
    for stats in scorer.stats.values():
        totals.update({k:v for k,v in stats.items() if not k.startswith("max_")})
    unary = sum(totals[k+"_prompts"] for k in ("ID","ROT","CONTROL"))
    need(totals["queries"]==2232 and unary==15144 and pair_counts["original"]==4309 and
         pair_counts["reversed"]==72 and len(rows)==11160, "grid accounting")
    coverage = dict(pairs=pair_counts,prompt_digest=scorer.digest.hexdigest(),original_queries=len(cases),
                    reverse_queries=72,null_queries=len(cases),output_rows=len(rows),unary_prompts=unary,
                    pair_prompts=totals["K4_prompts"],tokens=totals["tokens"])
    return dict(coverage=coverage,totals=totals,groups=dict(scorer.stats)),rows,traces


def replay_grid(f,cases,traces,measure):
    source = iter(obs for record in traces for obs in record["observations"])

    def replay(batch,last,n):
        rows = []
        for tokens,end in zip(batch,last,strict=True):
            obs = next(source)
            need(obs["input_sha"]==M.pin(tokens[:end+1]) and len(obs["logits"])==n,"replay tokens")
            rows.append(obs["logits"])
        return rows
    plan, rows, regenerated = grid(cases,Scorer(f.tokenizer(),replay),measure)
    need(next(source,None) is None and M.pin(traces)==M.pin(regenerated),"raw trace replay")
    return plan, rows


def replay_files():
    M.cpu_only()
    check_lock()
    f = M.archive()
    traces = json.loads(gzip.decompress((OUT/"OUTPUTS.json.gz").read_bytes()))
    board = json.loads(gzip.decompress((OUT/"NVML.json.gz").read_bytes()))
    schedule, rows = replay_recordings(f,list(M.fixtures(f)),traces,board)
    need(schedule==read(OUT/"SCHEDULE.json") and
         schedule["coverage"]==read(ROOT/"DRY_RUN.json")["coverage"],"coverage drift")
    need(metrics.summarize(rows)==read(OUT/"SUMMARY.json"),"metric replay")
    need((OUT/"QUERIES.csv").read_bytes()==csv_rows(rows),"row replay")
    energy = metrics.energy(rows,board)
    need(energy==read(OUT/"ENERGY.json") and
         energy["trace"]["joules"]==read(OUT/"WORKER.json")["board_joules"],"board replay")
    print("PASS CPU replay",M.pin(traces))


def replay_recordings(f,cases,traces,board):
    need(board["board_only"] and board["poll_ms"]==5,"meter protocol")
    samples = board["trace"]
    times = [p[0] for p in samples]
    need(len(times)>2 and times==sorted(set(times)) and all(min(p)>0 for p in samples),"meter samples")
    spans = board["meters"].copy()

    def check_span(key,n,work):
        span = spans.pop(key)
        ((a,b),) = span["intervals"]
        pts = [a]+samples[bisect.bisect_right(times,a[0]):bisect.bisect_left(times,b[0])]+[b]
        j = sum((q[0]-p[0])*(q[1]+p[1]) for p,q in zip(pts[:-1],pts[1:],strict=True)) / 2e12
        need(span["samples"]==len(pts) and span["tokens"]==n and span["peak_bytes"]>0 and
             span["joules"]==j>0 and span["ns"]==b[0]-a[0]>0, "meter span")
        if not board.get("simulation"):
            need(span["seconds"]==span["ns"]*1e-9 and span["nvml_avg_power_w"]==j/span["seconds"]
                 and span["energy_j_per_tok"]==j/n and span["energy_tok_per_j"]==n/j
                 and span["energy_wh_run"]==j/3600, "power metrics")
        return work(),span

    check_span("warmup",1,lambda:None)
    schedule, rows = replay_grid(f,cases,traces,check_span)
    need(not spans,"extra meter spans")
    return schedule, rows


def dry_run():
    M.cpu_only()
    f = M.archive()
    receipt_checks()
    config = hardware_files(f)
    telemetry = meter_test(f)
    gate_tests = metrics.boundary_tests()
    scorer = Scorer(f.tokenizer(),synthetic_forward)
    cases = list(M.fixtures(f))
    board = dict(trace=[[1,50000,1]],meters={},board_only=True,poll_ms=5,simulation=True)

    def fake_measure(key,length,work):
        a = board["trace"][-1]
        b = [a[0]+10000000,50000,1]
        board["trace"].extend([[a[0]+5000000,150000,1],b])
        span = dict(ns=10000000,peak_bytes=1,tokens=length,intervals=[[a,b]],samples=3,joules=1)
        board["meters"][key] = span
        return work(),span

    fake_measure("warmup",1,lambda:None)
    schedule, rows, traces = grid(cases,scorer,fake_measure)
    recorded = json.loads(json.dumps(traces,allow_nan=False))
    replay_plan,replay_rows = replay_recordings(f,cases,recorded,board)
    need(schedule==replay_plan and csv_rows(rows)==csv_rows(replay_rows),"dry trace replay")
    summary = metrics.summarize(rows)
    need(all(d["order_flips"]==d["isolated_order_flips"]==0 for d in summary["doc"].values()),
         "mock order invariance")
    need(metrics.energy(rows,board)["groups"]["all_primary"]["joules"]==2232,"energy aggregation")
    need(len(traces)==2232 and "torch" not in sys.modules and "pynvml" not in sys.modules,"CPU path")
    samples = iter(("58","50","49"))
    need(post_mib(lambda *a,**kw:next(samples),lambda delay:None)==49,"post-worker polling")
    return dict(trace_replay=True,post_mib_simulation=True,mode="CPU_ONLY",status="PASS",
                dry_scores="synthetic",torch_imported=False,cuda_visible_devices=os.environ["CUDA_VISIBLE_DEVICES"],
                atomic_ids=label_ids(f),gate_boundary_tests=gate_tests,telemetry=telemetry,files=config,
                coverage=schedule["coverage"],hardware_measured=False,
                max_input={k:max(g.get("max_"+k,0) for g in schedule["groups"].values()) for k in WIDTH})


def guarded():
    env = os.environ
    need(sys.flags.isolated and sys.dont_write_bytecode
         and env.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1"
         and env.get("ALETHEIA_RESOURCE_GUARD_LOCK", "").endswith("heavy_model_loader.lock")
         and env.get("CUDA_VISIBLE_DEVICES") == "0" and env.get("HF_HUB_OFFLINE") == "1"
         and env.get("PYTORCH_CUDA_ALLOC_CONF") == "expandable_segments:True"
         and env.get("NVIDIA_TF32_OVERRIDE") == "0", "Phase 2 requires src/guard74.sh --gpu")


def csv_rows(rows):
    columns = list(dict.fromkeys(k for row in rows for k in row))
    with io.StringIO(newline="") as dst:
        writer = csv.DictWriter(dst, columns, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
        return dst.getvalue().encode()


def execute(f, cases, E, torch, meter, info):
    with contextlib.chdir(f.SRC):
        enc = E.Frozen("instruct", "74")
    info["encoder_open"] = enc.before
    need(enc.before == info["fingerprint"], "frozen parameters")
    info["setup_peak"] = torch.cuda.max_memory_allocated()
    info["trainable"] = sum(p.numel() for p in enc.net.parameters() if p.requires_grad)
    need(info["trainable"] == 0, "trainable weights")

    def measure(key, n, work):
        torch.cuda.synchronize()
        torch.cuda.reset_peak_memory_stats(0)
        result = meter.measure(key, n, work)
        span = meter.spans[key]
        a, b = span["intervals"][0]
        record = dict(ns=b[0]-a[0], peak_bytes=torch.cuda.max_memory_allocated(0),
                      reserved_bytes=torch.cuda.max_memory_reserved(0))
        span.update(record)
        return result, record

    with torch.inference_mode():
        scorer = Scorer(enc.tok, torch_forward(enc, torch, label_ids(f)))
        warm = M.Edge("X", 0, "Y", 1, "Y is the mentor of X.", "")
        scorer.begin("warmup", "warmup")
        measure("warmup", 1, lambda: scorer("ID", list(M.iso_prompts(M.Graph([warm]), warm))))
        scorer = Scorer(enc.tok, scorer.forward)
        schedule, rows, traces = grid(cases, scorer, measure, progress=True)
        need(schedule["coverage"] == read(ROOT/"DRY_RUN.json")["coverage"], "GPU prompt schedule drift")
        info["encoder_close"] = E.fingerprint(enc.net)
        need(info["encoder_close"] == enc.before, "encoder drift")
    with (OUT/"QUERIES.csv").open("xb") as dst:
        dst.write(csv_rows(rows))
    archive_json("OUTPUTS.json.gz", traces)
    M.dump(OUT/"SCHEDULE.json", schedule, True)
    M.dump(OUT/"SUMMARY.json", metrics.summarize(rows), True)
    return rows


def worker():
    guarded()
    check_lock()
    need(read(OUT/"TEST_OPEN.json")["registration"] == M.sha(REG), "worker open seal")
    f = M.archive()
    cases = list(M.fixtures(f))
    # These imports are unreachable on a CPU invocation. worker58 supplies the exact 5 ms meter.
    with contextlib.chdir(f.SRC):
        from worker58 import Meter, torch
        import engine55 as E
    torch.set_num_threads(2)
    torch.cuda.set_device(0)
    torch.cuda.init()
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    info = dict(success=False, device=torch.cuda.get_device_name(0), torch=str(torch.__version__),
                fingerprint=f.MODEL["fingerprint"], guard=True, start_ns=time.time_ns(),
                initial_bytes=torch.cuda.memory_allocated(), prefix_drift=0, extra_weight_bytes=0)
    need(info["device"] == DEVICE and info["initial_bytes"] == 0, "device or initial allocation")
    meter = Meter()
    try:
        rows = execute(f, cases, E, torch, meter, info)
        info["success"] = True
    except BaseException as error:
        traceback.print_exc()
        traceback.clear_frames(error.__traceback__)
    finally:
        gc.collect()
        torch.cuda.synchronize()
        torch.cuda.empty_cache()
        torch.cuda.synchronize()
        info.update(allocated_bytes=torch.cuda.memory_allocated(), reserved_bytes=torch.cuda.memory_reserved(),
                    ooms=torch.cuda.memory_stats()["num_ooms"], end_ns=time.time_ns())
        data = meter.finish()
        data.update(poll_ms=5, board_only=True)
        archive_json("NVML.json.gz", data)
        info["board_peak_bytes"] = max(s[2] for s in data["trace"])
        info["board_joules"] = sum((b[0]-a[0])*(a[1]+b[1]) for a,b in
                                   zip(data["trace"][:-1], data["trace"][1:], strict=True)) / 2e12
        if info["success"]:
            M.dump(OUT/"ENERGY.json",metrics.energy(rows,data),True)
        info["weight_files"] = M.weight_files()
        M.dump(OUT/"WORKER.json", info, True)
    need(info["success"] and not (info["allocated_bytes"] or info["reserved_bytes"] or
                                  info["ooms"] or info["weight_files"]), "worker failed")


def post_mib(query=subprocess.check_output, wait=time.sleep):
    for _ in range(60):
        raw = query(["nvidia-smi", "--id=0", "--query-gpu=memory.used",
                                       "--format=csv,noheader,nounits"], text=True, timeout=5)
        value = int(raw.strip())
        if 0 <= value < 50:
            return value
        wait(0.25)
    return value


def supervise():
    guarded()
    check_lock()
    OUT.mkdir(exist_ok=False)
    M.dump(OUT/"TEST_OPEN.json", dict(registration=M.sha(REG), start_ns=time.time_ns()), True)
    with (OUT/"WORKER.log").open("xb") as log:
        job = subprocess.run([sys.executable, "-I", "-B", "-u", str(Path(__file__).resolve()), "--worker"],
                             stdout=log, stderr=subprocess.STDOUT, cwd=ROOT, check=False)
    # The parent still holds the host guard. The CUDA process has exited.
    used = post_mib()
    info = read(OUT/"WORKER.json") if (OUT/"WORKER.json").exists() else dict(success=False)
    info.update(post_mib=used, exit_code=job.returncode, post_ns=time.time_ns())
    M.dump(OUT/"GPU_TEARDOWN.json", info, True)
    if job.returncode or not info["success"]:
        raise RuntimeError("GPU worker failed. See phase2/WORKER.log and GPU_TEARDOWN.json")
    check_lock()
    subprocess.run([sys.executable, "-I", "-B", str(Path(__file__).resolve()), "--replay"],
                   cwd=ROOT, env=dict(os.environ, CUDA_VISIBLE_DEVICES=""), check=True)
    summary = read(OUT/"SUMMARY.json")
    info["nvml_replayed"] = True
    outcome = metrics.gates(summary, info, receipt_checks())
    verdict = dict(gates=outcome, passed=all(outcome.values()), registration=M.sha(REG),
                   cpu_replay=True,nvml_replayed=True)
    M.dump(OUT/"VERDICT.json", verdict, True)
    paths = sorted(p for p in OUT.iterdir() if p.is_file())
    (OUT/"SHA256SUMS.txt").write_text("".join(f"{M.sha(p)}  {p.name}\n" for p in paths))
    subprocess.run(["sha256sum","-c","SHA256SUMS.txt"], cwd=OUT, check=True)
    print(json.dumps(verdict, sort_keys=True))
    need(metrics.cleanup_ok(info), "teardown failed")


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--dry-run", action="store_true")
    mode.add_argument("--replay", action="store_true")
    mode.add_argument("--gpu", action="store_true")
    mode.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.dry_run:
        if REG.exists():
            check_lock()
        data = dry_run()
        if (ROOT/"DRY_RUN.json").exists():
            need(data == read(ROOT/"DRY_RUN.json"), "CPU replay drift")
        else:
            need(not REG.exists() and not OUT.exists(),"dry-run after open")
            M.dump(ROOT/"DRY_RUN.json",data,True)
        print(json.dumps(data, indent=2, sort_keys=True))
    elif args.replay:
        replay_files()
    elif args.gpu:
        supervise()
    else:
        worker()


if __name__ == "__main__":
    main()
