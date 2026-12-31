"""Frozen tape query benchmark. CPU validation is physically separate from the guarded worker."""
import argparse
import ast
import bisect
import contextlib
import csv
import gc
import gzip
import hashlib
import importlib.metadata
import io
import json
import os
import subprocess
import sys
import time
import traceback
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
for var in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[var]="1"
import numpy as np
from archive76 import M, ROOT, OUT, REG, ENGINE, cpu, archive, dump, read, sha, need, pin
import benchmark76 as B
import metrics76 as metrics
import synthetic_train_gen as S
import semcal as W

VOCAB = 151936
NV_HASH = "e5adb2fc5764d8c0b4d622ff6ac202c86a45a14be41fcaa9ce442fa62e4e7ad6"
DEVICE = "NVIDIA GeForce RTX 3080 Laptop GPU"


def archive_json(name, data):
    raw = json.dumps(data, separators=(",", ":"), allow_nan=False).encode()
    with (OUT / name).open("xb") as dst:
        dst.write(gzip.compress(raw, compresslevel=4, mtime=0))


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
    for name in ("torch", "triton", "transformers", "tokenizers", "numpy"):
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
    subprocess.run(["bash", "-n", str(ROOT/"src/guard76.sh")], check=True)
    return dict(offline_files=len(model["files"]), guard_sha=M.sha(M.GUARD),
                nvml_binding_located=True, checkpoint_sha=model["files"]["model.safetensors"])


def guarded():
    env = os.environ
    need(sys.flags.isolated and sys.dont_write_bytecode
         and env.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1"
         and env.get("ALETHEIA_RESOURCE_GUARD_LOCK", "").endswith("heavy_model_loader.lock")
         and env.get("CUDA_VISIBLE_DEVICES") == "0" and env.get("HF_HUB_OFFLINE") == "1"
         and env.get("PYTORCH_CUDA_ALLOC_CONF") == "expandable_segments:True"
         and env.get("NVIDIA_TF32_OVERRIDE") == "0", "Phase 2 requires src/guard76.sh --gpu")


def csv_rows(rows):
    columns = list(dict.fromkeys(k for row in rows for k in row))
    with io.StringIO(newline="") as dst:
        writer = csv.DictWriter(dst, columns, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
        return dst.getvalue().encode()


def post_mib(query=subprocess.check_output, wait=time.sleep):
    for _ in range(60):
        raw = query(["nvidia-smi", "--id=0", "--query-gpu=memory.used",
                                       "--format=csv,noheader,nounits"], text=True, timeout=5)
        value = int(raw.strip())
        if 0 <= value < 50:
            return value
        wait(0.25)
    return value


def replay_recordings(f,cases,traces,board,features,w):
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

    check_span("synthetic",1170,lambda:None)
    schedule, rows = B.replay_grid(f.tokenizer(),cases,traces,check_span,features,w)
    need(not spans,"extra meter spans")
    return schedule, rows


def mock(batch,last):
    out = []
    for seq,j in zip(batch,last,strict=True):
        need(not any(seq[j+1:]),"right padding")
        key = bytes.fromhex(pin(seq[:j+1]))
        out.append([v/32 for v in key[:5]])
    return np.array(out,dtype=np.float32)


def digests(weights):
    return [hashlib.sha256(w.tobytes()).hexdigest() for w in weights]


def synthetic_replay(tok,samples,obs,z,stats):
    it = iter(obs)
    again,meta,checks = B.synthetic_features(samples,tok,B.recorded_forward(it))
    need(next(it,None) is None and meta==stats and pin(obs)==pin(checks)
         and np.array_equal(again,z),"training logits")


def dry_run():
    cpu()
    f = archive()
    config = hardware_files(f)
    telemetry = meter_test(f)
    samples = read(S.CORPUS)
    need(S.generate()==samples and pin(samples)==read(S.AUDIT)["corpus_sha"],"synthetic pin")
    S.enforce(read(S.AUDIT)["suites"])
    tok = f.tokenizer()
    z,stats,obs = B.synthetic_features(samples,tok,mock)
    synthetic_replay(tok,samples,obs,z,stats)
    w,fit = B.fit_only(samples,z)
    need(digests(B.fit_only(samples,z)[0])==digests(w),"fit parity")
    rejected = 0
    for a in (np.zeros((4097,2),np.float32),w[0].astype(np.float64),np.full(w[0].shape,np.nan,np.float32)):
        try:
            W.validate(a,W.D)
        except ValueError:
            rejected += 1
    need(rejected==3,"malformed probe")
    board = dict(trace=[[1,50000,1]],meters={},board_only=True,poll_ms=5,simulation=True)

    def fake_measure(key,length,work):
        a = board["trace"][-1]
        b = [a[0]+10000000,50000,1]
        board["trace"].extend([[a[0]+5000000,150000,1],b])
        span = dict(ns=10000000,peak_bytes=1,tokens=length,intervals=[[a,b]],samples=3,joules=1)
        board["meters"][key] = span
        return work(),span

    fake_measure("synthetic",1170,lambda:None)
    cases = list(M.fixtures(f))
    schedule,rows,traces,features = B.grid(cases,tok,mock,w,fake_measure)
    recorded = json.loads(json.dumps(traces,allow_nan=False))
    plan,replayed = replay_recordings(f,cases,recorded,board,features,w)
    need(schedule==plan and csv_rows(rows)==csv_rows(replayed),"dry trace replay")
    summary = metrics.summarize(rows)
    need(all(d["order_flips"]==d["isolated_order_flips"]==0 for d in summary["doc"].values()),
         "mock order invariance")
    need(metrics.energy(rows,board)["groups"]["all_primary"]["joules"]==2232,"energy aggregation")
    need(len(traces)==2232 and "torch" not in sys.modules and "pynvml" not in sys.modules,"CPU path")
    samples = iter(("58","50","49"))
    need(post_mib(lambda *a,**kw:next(samples),lambda delay:None)==49,"post-worker polling")
    return dict(trace_replay=True,mode="CPU_ONLY",status="PASS",torch_imported=False,
                atomic_ids=B.letter_ids(tok),gate_boundary_tests=metrics.boundary_tests(),
                telemetry=telemetry,files=config,synthetic=stats,probe_test="mock features, fit twice",
                coverage=schedule["coverage"],hardware_measured=False,
                max_input=max(g["max_tokens"] for g in schedule["groups"].values()),totals=schedule["totals"])


def frozen_fit(enc,E,torch,measure,info):
    # The fit has no path to fixture generation, archive labels, or any evaluation observations.
    samples = read(S.CORPUS)
    forward = B.torch_forward(enc,torch,E)
    (z,stats,obs),_ = measure("synthetic",1170,lambda:B.synthetic_features(samples,enc.tok,forward))
    need(stats==read(REG)["synthetic_inputs"],"synthetic prompt parity")
    np.save(OUT/"synthetic_features.npy",z,allow_pickle=False)
    archive_json("SYNTHETIC_LOGITS.json.gz",obs)
    start = time.perf_counter_ns()
    w,fit = B.fit_only(samples,z)
    ns = time.perf_counter_ns()-start
    np.save(OUT/"W_cal.npy",w[0],allow_pickle=False)
    np.save(OUT/"W_no_delta.npy",w[1],allow_pickle=False)
    digest = digests(w)
    info.update(probe_scalars=w[0].size,probe_bytes=w[0].nbytes,ablation_scalars=w[1].size,probe_sha=digest,fit_ns=ns)
    dump(OUT/"FIT.json",dict(fit=fit,stats=stats,fit_ns=ns,freeze_ns=time.time_ns(),
                            synthetic_sha=sha(S.CORPUS),weights_sha=digest),True)
    print("Frozen",digests(w),ns,"ns",flush=True)
    return forward,w


def execute(E,torch,meter,info):
    with contextlib.chdir(ENGINE):
        enc = E.Frozen("instruct","76")
    info["encoder_open"] = enc.before
    info["trainable"] = sum(p.numel() for p in enc.net.parameters() if p.requires_grad)
    info["run_peak"] = torch.cuda.max_memory_allocated()
    need(enc.before==info["fingerprint"] and info["trainable"]==0,"frozen encoder")

    def measure(key,n,work):
        torch.cuda.synchronize()
        torch.cuda.reset_peak_memory_stats(0)
        result = meter.measure(key,n,work)
        span = meter.spans[key]
        a,b = span["intervals"][0]
        record = dict(ns=b[0]-a[0],peak_bytes=torch.cuda.max_memory_allocated(0),
                      reserved_bytes=torch.cuda.max_memory_reserved(0))
        info["run_peak"] = max(info["run_peak"],record["peak_bytes"])
        span.update(record)
        return result,record

    with torch.no_grad(),torch.inference_mode():
        forward,w = frozen_fit(enc,E,torch,measure,info)
        dump(OUT/"TEST_OPEN.json",dict(registration=sha(REG),fit=sha(OUT/"FIT.json"),start_ns=time.time_ns()),True)
        f = archive()
        cases = list(M.fixtures(f))
        schedule,rows,traces,features = B.grid(cases,enc.tok,forward,w,measure,True)
        need(schedule["coverage"]==read(REG)["coverage"] and schedule["totals"]==read(REG)["dry_schedule"],"coverage drift")
        info["probe_unchanged"] = (all(not a.flags.writeable for a in w) and digests(w)==info["probe_sha"])
        info["encoder_close"] = E.fingerprint(enc.net)
        need(info["probe_unchanged"] and enc.before==info["encoder_close"],"model drift")
    del forward,enc
    (OUT/"QUERIES.csv").write_bytes(csv_rows(rows))
    np.save(OUT/"eval_features.npy",features,allow_pickle=False)
    archive_json("OUTPUTS.json.gz",traces)
    dump(OUT/"SCHEDULE.json",schedule,True)
    dump(OUT/"SUMMARY.json",metrics.summarize(rows),True)


def worker():
    guarded()
    from register76 import check_lock
    plan = check_lock()
    need(read(OUT/"RUN_OPEN.json")["registration"]==sha(REG),"run pin")
    # Exclusive creation also rejects a second worker in the same guarded run.
    dump(OUT/"WORKER_OPEN.json",dict(pid=os.getpid(),time_ns=time.time_ns()),True)
    sys.path.insert(0,str(ENGINE))
    with contextlib.chdir(ENGINE):
        from worker58 import Meter,torch
        import engine55 as E
    torch.set_num_threads(1)
    torch.manual_seed(S.SEED)
    torch.cuda.set_device(0)
    torch.cuda.init()
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    info = dict(success=False,device=torch.cuda.get_device_name(0),torch=str(torch.__version__),
                fingerprint=plan["encoder"]["fingerprint"],guard=True,start_ns=time.time_ns(),
                initial_bytes=torch.cuda.memory_allocated(),prefix_drift=read(ROOT/"VERIFICATION.json")["oracle"]["prefix_drift"],poll_ms=5)
    need(info["device"]==DEVICE and info["initial_bytes"]==0,"device or initial allocation")
    meter = Meter()
    try:
        execute(E,torch,meter,info)
        info["success"]=True
    except BaseException as error:
        traceback.print_exc()
        traceback.clear_frames(error.__traceback__)
    finally:
        gc.collect()
        torch.cuda.synchronize()
        torch.cuda.empty_cache()
        torch.cuda.synchronize()
        info.update(allocated_bytes=torch.cuda.memory_allocated(),reserved_bytes=torch.cuda.memory_reserved(),
                    ooms=torch.cuda.memory_stats()["num_ooms"],end_ns=time.time_ns())
        data = meter.finish()
        data.update(poll_ms=5,board_only=True)
        archive_json("NVML.json.gz",data)
        info["board_peak_bytes"] = max(s[2] for s in data["trace"])
        info["board_joules"] = sum((b[0]-a[0])*(a[1]+b[1]) for a,b in
                                   zip(data["trace"][:-1],data["trace"][1:],strict=True))/2e12
        dump(OUT/"WORKER.json",info,True)
    need(info["success"] and not (info["allocated_bytes"] or info["reserved_bytes"] or info["ooms"]),
         "worker failed")


def replay_files():
    cpu()
    from register76 import check_lock
    plan = check_lock()
    training = read(OUT/"FIT.json")
    opening = read(OUT/"TEST_OPEN.json")
    need(opening["registration"]==sha(REG) and opening["fit"]==sha(OUT/"FIT.json") and
         training["freeze_ns"]<=opening["start_ns"] and training["synthetic_sha"]==sha(S.CORPUS),"freeze order")
    z,full,base,features = [np.load(OUT/(k+".npy"),allow_pickle=False) for k in ("synthetic_features","W_cal","W_no_delta","eval_features")]
    w = (W.validate(full,W.D),W.validate(base,W.BASE))
    f = archive()
    need(hardware_files(f)==read(ROOT/"DRY_RUN.json")["files"],"post-run model files")
    obs = json.loads(gzip.decompress((OUT/"SYNTHETIC_LOGITS.json.gz").read_bytes()))
    synthetic_replay(f.tokenizer(),read(S.CORPUS),obs,z,training["stats"])
    params,fit = B.fit_only(read(S.CORPUS),z)
    need(fit==training["fit"] and digests(w)==digests(params)==training["weights_sha"]
         and training["stats"]==plan["synthetic_inputs"],"CPU refit")
    traces = json.loads(gzip.decompress((OUT/"OUTPUTS.json.gz").read_bytes()))
    board = json.loads(gzip.decompress((OUT/"NVML.json.gz").read_bytes()))
    need(not board.get("simulation") and board["units"]==["monotonic_ns","mW","bytes"],"live NVML")
    schedule,rows = replay_recordings(f,list(M.fixtures(f)),traces,board,features,w)
    need(schedule==read(OUT/"SCHEDULE.json") and schedule["coverage"]==plan["coverage"],"coverage drift")
    need(metrics.summarize(rows)==read(OUT/"SUMMARY.json"),"metric replay")
    need((OUT/"QUERIES.csv").read_bytes()==csv_rows(rows),"row replay")
    energy = metrics.energy(rows,board)
    need(energy["trace"]["joules"]==read(OUT/"WORKER.json")["board_joules"],"board replay")
    if (OUT/"ENERGY.json").exists():
        need(energy==read(OUT/"ENERGY.json"),"energy drift")
    else:
        dump(OUT/"ENERGY.json",energy,True)
    print("PASS CPU replay",pin(traces))


def supervise():
    guarded()
    from register76 import check_lock
    check_lock()
    OUT.mkdir(exist_ok=False)
    dump(OUT/"RUN_OPEN.json",dict(registration=sha(REG),start_ns=time.time_ns()),True)
    with (OUT/"WORKER.log").open("xb") as log:
        job=subprocess.run([sys.executable,"-I","-B","-u",str(Path(__file__).resolve()),"--worker"],
                           stdout=log,stderr=subprocess.STDOUT,cwd=ROOT,check=False)
    used = post_mib()
    info = read(OUT/"WORKER.json") if (OUT/"WORKER.json").exists() else dict(success=False)
    info.update(post_mib=used,exit_code=job.returncode,post_ns=time.time_ns())
    dump(OUT/"GPU_TEARDOWN.json",info,True)
    need(job.returncode==0 and info["success"],"worker failure, see phase2/WORKER.log")
    subprocess.run([sys.executable,"-I","-B",str(Path(__file__).resolve()),"--replay"],
                   cwd=ROOT,env=dict(os.environ,CUDA_VISIBLE_DEVICES=""),check=True)
    check_lock()
    outcome = metrics.gates(read(OUT/"SUMMARY.json"),info|dict(nvml_replayed=True),True)
    verdict = dict(gates=outcome,passed=all(outcome.values()),registration=sha(REG),cpu_replay=True,nvml_replayed=True)
    dump(OUT/"VERDICT.json",verdict,True)
    paths=sorted(p for p in OUT.iterdir() if p.is_file())
    (OUT/"SHA256SUMS.txt").write_text("".join(f"{sha(p)}  {p.name}\n" for p in paths))
    subprocess.run(["sha256sum","-c","SHA256SUMS.txt"],cwd=OUT,check=True)
    print(json.dumps(verdict,sort_keys=True))
    need(metrics.cleanup_ok(info),"teardown failed")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("mode",choices=["dry","guarded","worker","replay"])
    args=parser.parse_args([sys.argv[1].removeprefix("--"),*sys.argv[2:]])
    if args.mode=="dry":
        data = dry_run()
        if REG.exists():
            need(read(ROOT/"DRY_RUN.json")==data,"dry drift")
        else:
            dump(ROOT/"DRY_RUN.json",data)
        print(json.dumps(data,indent=2))
    elif args.mode=="guarded":
        supervise()
    elif args.mode=="worker":
        worker()
    else:
        replay_files()


if __name__=="__main__":
    main()
