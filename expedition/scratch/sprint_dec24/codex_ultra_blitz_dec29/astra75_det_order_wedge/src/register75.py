"""Fail closed on missing evidence, unregistered code, stale receipts or a second opening."""
import hashlib
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent))
from archive75 import (ROOT,SRC,REG,OUT,GUARD,PREV,ENGINE,REV,PHASE1,PHASE2,M,
                       read,sha,need,cpu,dump,encode,pin,LENGTHS)
import metrics75 as metrics
import benchmark75 as B
import wedge_probe as W
import synthetic_train_gen as S
import verify_astra75 as V
from run_r4 import MODES

FILES = ["BRIEF_ASTRA75_DET_ORDER_WEDGE.md","SYNTHETIC75.json","DISJOINTNESS_AUDIT.json",
         "VERIFICATION.json","MUTATIONS.json","R4_PARITY.json","DRY_RUN.json"]
LOCK = REG.with_suffix(".sha256")
MANIFEST = ROOT/"SHA256SUMS.txt"


def inputs():
    files = FILES+sorted("src/"+p.name for p in SRC.iterdir() if p.suffix in (".py",".sh"))
    return {k:sha(ROOT/k) for k in files}


def qualify():
    proof,mut,parity,dry = (read(ROOT/name) for name in FILES[-4:])
    need(proof["checks"]==list(V.EXPECTED) and V.complete([(k,proof[k]) for k in proof["checks"]])
         and proof["status"]=="PASS" and proof["cpu_only"] and proof["residual"]=="0"
         and proof["oracle"]["prefix_drift"]==0 and proof["oracle"]["rows"]==1080,"verification")
    need(proof["hygiene"]==V.hygiene(),"AST or file drift")
    audit,samples=read(S.AUDIT),read(S.CORPUS)
    S.enforce(audit["suites"])
    need(proof["disjoint"]["sha256"]==sha(S.AUDIT) and samples==S.generate()
         and audit["corpus_sha"]==pin(samples) and audit["status"]=="PASS","data seals")
    need(mut["status"]=="PASS" and mut["killed"]==mut["total"]==len(mut["results"])>=45
         and not mut["survivors"] and not mut["misattributed"]
         and all(r["killed"] and r["actual"]==r["assigned"] and r["assigned"] for r in mut["results"])
         and all(sha(SRC/k)==v for k,v in mut["sources"].items()),"mutants")
    need(parity["status"]=="PASS" and parity["byte_identical"],"R4")
    for stem,name in (("verify","VERIFICATION.json"),("mutate","MUTATIONS.json")):
        runs=parity["runs"][stem+"_astra75.py"]
        need([tuple(r["flags"]) for r in runs]==list(MODES) and len({r["stdout"] for r in runs})==1
             and all(r["rc"]==r["stderr_bytes"]==0 and r["json_sha256"]==sha(ROOT/name)
                     and hashlib.sha256(r["stdout"].encode()).hexdigest()==r["stdout_sha256"]
                     and r["stdout"]=="PASS "+pin(read(ROOT/name))+"\n" for r in runs),"R4 receipts")
    need(dry["status"]=="PASS" and dry["mode"]=="CPU_ONLY" and dry["trace_replay"]
         and not dry["torch_imported"] and not dry["hardware_measured"] and dry["synthetic"]["n"]==870
         and dry["gate_boundary_tests"]==metrics.boundary_tests() and dry["coverage"]["edges"]==5048
         and dry["coverage"]["pairs"]==0 and dry["coverage"]["outputs"]==6696,"rehearsal")
    return dry


def plan():
    dry=qualify()
    model=read(ENGINE/"MODELS.json")["models"]["instruct"]
    need(model["revision"]==REV and model["files"]["model.safetensors"]==dry["files"]["checkpoint_sha"]
         and dry["files"]["guard_sha"]==sha(GUARD),"snapshot")
    return dict(study="ASTRA-75",schema=1,inputs=inputs(),encoder=model,device="NVIDIA GeForce RTX 3080 Laptop GPU",
        engine={k:sha(ENGINE/k) for k in ("engine55.py","worker58.py","ledger48.py","prompts55.py","MODELS.json")},
        previous=dict(adapter=PHASE1,observations=PHASE2,tapes=M.MANIFEST,fixture_plan=M.REG70),
        guard=dict(path=str(GUARD),sha256=sha(GUARD),min_mem_gib=10,require_gpu_idle=True,timeout_seconds=1800),
        execution="One guarded offline CUDA worker. BF16 SDPA, no gradients or backbone updates, FP32 projection, TF32 off. A second phase2 directory creation fails. No selection after opening.",
        primary=metrics.PRIMARY,reference=metrics.REF,additional_control=metrics.FIXED,control_weight_bytes=0,
        population="All 1080 originals, 1080 matched scrambles and 72 independent reversed DOC queries. Short T1/T2/T3 each 216, 216 edits included in short. OOD 72 per length. No query exclusions.",
        lengths=list(LENGTHS),seeds=[24017,24043,24089],coverage=dry["coverage"],
        graph="Archive BFS <=24 distinct records. Classify each once. Sort ascending by positive integer end offset and canonical ID (x,r,y,text,prev). WRITE replaces, RETRACT clears entire key even on value mismatch, NONBINDING preserves. Walk parsed route, stop on missing key.",
        features="Two L2-normalized 1536-dimensional last-real-token residual states after blocks 22 and 28, before final RMSNorm. Concatenate once in one pass. Previous sentence masked when another proposal. Parsed subject and role. No letter output or fallback.",
        probe=dict(**W.budget(),seed=S.SEED,training=720,validation=150,l2_grid=list(W.GRID),
                   objective="Closed-form centered ridge, sum of squared errors plus lambda times squared slope norm. Unpenalized intercept. Isometric two-coordinate zero-sum logits, FP64 solve, stationarity max <1e-7 before FP32 storage. Select by validation hits then smaller MSE then larger lambda. No refit on validation. CPU solve target <5 seconds.",
                   inputs="Only SYNTHETIC75 for feature extraction and fit. Audit is a lexical veto only. No test score decisions."),
        synthetic_inputs=dry["synthetic"],primary_prompt=B.PROMPT,control_prompt=M.PROMPTS["iso"],
        control_options=M.PROMPTS["options"],letter_ids=dry["atomic_ids"],class_order=["WRITE","RETRACT","NONBINDING"],
        controls="Shared FIXED identity. MGC3 adds exactly two inverse-mapped rows iff top-two gap <= ln 2 by rational bounds. Center and average three rows. First argmax on ties. Zero pair prompts.",
        width=B.WIDTH,batch=B.BATCH,padding="Right zero. No cross-query reuse.",
        scoring="End-to-end target match, OOD additionally requires query_ok. Decoys and flips on full DOC. Separate isolated diagnostic at competing key and 36 frame swaps. Hash-rotated endpoints and provenance, unchanged query/target.",
        failure_partition="Oracle first, then first differing gold hop. Singleton ignored/retracted. Contested last effective nonbinding or obsolete write, otherwise suppressed correct write ignored/retracted. No tournaments. Partition every original miss independently for all arms.",
        measurement="Precomputed tape. Separate primary and shared control intervals include BFS, tokenization, forwards, actions, graph walk and device synchronization. Synthetic extraction primes model. Each OOD peak is max across its 72 original primary spans. Global peak also covers setup and controls. NVML board-only requested 5 ms, span endpoints plus trapezoids, logical tape tokens. Post-worker nvidia-smi under guard. CPU replay and validation before verdict.",
        gates=metrics.GATES,decision="Only primary counts. All gates required for PASS. No partial credit within a gate.")


def manifest(data):
    entries=data["inputs"]|{REG.name:sha(REG),LOCK.name:sha(LOCK)}
    return "".join(f"{entries[k]}  {k}\n" for k in sorted(entries))


def check_lock():
    need(LOCK.read_text()==f"{sha(REG)}  {REG.name}\n","registration lock")
    data=plan()
    need(encode(data)==REG.read_bytes() and MANIFEST.read_text()==manifest(data),"seal mismatch")
    return data


def main():
    cpu()
    if not REG.exists():
        need(not OUT.exists() and not LOCK.exists() and not MANIFEST.exists(),"already open")
        data=plan()
        dump(REG,data,True)
        with LOCK.open("x") as f:
            f.write(f"{sha(REG)}  {REG.name}\n")
        with MANIFEST.open("x") as f:
            f.write(manifest(data))
        for file in [*map(lambda name:ROOT/name,data["inputs"]),REG,LOCK,MANIFEST]:
            if not file.name.startswith("BRIEF_"):
                file.chmod(0o555 if file.suffix==".sh" else 0o444)
    check_lock()
    print("Verified",sha(REG))


if __name__=="__main__":
    main()
