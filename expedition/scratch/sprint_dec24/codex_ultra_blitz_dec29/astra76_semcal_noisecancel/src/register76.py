"""Fail closed on missing evidence, unregistered code, stale receipts or a second opening."""
import hashlib
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent))
from archive76 import (ROOT,SRC,REG,OUT,GUARD,PREV,ENGINE,REV,PHASE1,PHASE2,M,
                       read,sha,need,cpu,dump,encode,pin,LENGTHS)
import metrics76 as metrics
import benchmark76 as B
import semcal as W
import synthetic_train_gen as S
import verify_astra76 as V
from run_r4 import MODES

FILES = ["BRIEF_ASTRA76_SEMCAL_NOISECANCEL.md","SYNTHETIC75.json","SYNTHETIC76.json","DISJOINTNESS_AUDIT.json",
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
        runs=parity["runs"][stem+"_astra76.py"]
        need([tuple(r["flags"]) for r in runs]==list(MODES) and len({r["stdout"] for r in runs})==1
             and all(r["rc"]==r["stderr_bytes"]==0 and r["json_sha256"]==sha(ROOT/name)
                     and hashlib.sha256(r["stdout"].encode()).hexdigest()==r["stdout_sha256"]
                     and r["stdout"]=="PASS "+pin(read(ROOT/name))+"\n" for r in runs),"R4 receipts")
    need(dry["status"]=="PASS" and dry["mode"]=="CPU_ONLY" and dry["trace_replay"]
         and not dry["torch_imported"] and not dry["hardware_measured"] and dry["synthetic"]["n"]==1170
         and dry["gate_boundary_tests"]==metrics.boundary_tests() and dry["coverage"]["edges"]==5048
         and dry["coverage"]["pairs"]==0 and dry["coverage"]["outputs"]==8928,"rehearsal")
    return dry


def plan():
    dry=qualify()
    model=read(ENGINE/"MODELS.json")["models"]["instruct"]
    need(model["revision"]==REV and model["files"]["model.safetensors"]==dry["files"]["checkpoint_sha"]
         and dry["files"]["guard_sha"]==sha(GUARD),"snapshot")
    return dict(study="ASTRA-76",schema=1,inputs=inputs(),encoder=model,device="NVIDIA GeForce RTX 3080 Laptop GPU",
        engine={k:sha(ENGINE/k) for k in ("engine55.py","worker58.py","ledger48.py","prompts55.py","MODELS.json")},
        previous=dict(adapter=PHASE1,observations=PHASE2,tapes=M.MANIFEST,fixture_plan=M.REG70),
        guard=dict(path=str(GUARD),sha256=sha(GUARD),min_mem_gib=10,require_gpu_idle=True,timeout_seconds=1500),
        execution="One guarded offline CUDA worker. BF16 SDPA, no gradients or backbone updates, FP32 projection, TF32 off. A second phase2 directory creation fails. No selection after opening.",
        primary=metrics.PRIMARY,ablation=metrics.ABLATION,reference=metrics.REF,additional_control=metrics.FIXED,control_weight_bytes=0,
        population="All 1080 originals, 1080 matched scrambles and 72 independent reversed DOC queries. Short T1/T2/T3 each 216, 216 edits included in short. OOD 72 per length. No exclusions. ASTRA-75 counted 2232 x 3 = 6696 outputs. Adding the fourth arm gives 8928 outputs.",
        lengths=list(LENGTHS),seeds=[24017,24043,24089],coverage=dry["coverage"],
        graph="Archive BFS <=24 distinct records. Classify each once. Sort ascending by positive integer end offset and canonical ID (x,r,y,text,prev). WRITE replaces, RETRACT clears entire key even on value mismatch, NONBINDING preserves. Walk parsed route, stop on missing key.",
        features=list(W.NAMES),K=W.D,questions=list(B.QUESTIONS),tokens=list(B.TOKENS),
        representation="Three C3 rows, centered and inverse-permuted exactly as rationals from FP32, averaged then rounded to FP32. Binary centered Yes minus No logits (log probability ratio, common normalizer cancels). FP32 context minus isolated for the same three questions. Previous proposals and missing contexts use a dash and exact zero deltas. Only answer logits leave the GPU. No raw residual features.",
        calibrator=dict(**W.budget(),seed=S.SEED,extension_seed=760619,training=960,validation=210,l2_grid=list(W.GRID),
                   ablation=dict(**W.budget(W.BASE),K=W.BASE,features=list(W.NAMES[:W.BASE])),
                   objective="Sum multinomial NLL + lambda/2 times squared Frobenius norm of slopes. No intercept penalty. Damped Newton using analytic gradient and Hessian in an orthonormal zero-sum basis, FP64 solve from zero, full gradient max <1e-7 before FP32 export. Independently select both heads by minimum mean validation NLL on exported scores, then larger lambda. No refit, extra threshold or fallback. First argmax.",
                   inputs="SYNTHETIC75 unchanged plus 300 disjoint directory examples. Audit is a lexical veto. CPU oracle and mock rehearsal cannot supply features, prompts, scores or labels to training. Seal both heads before GPU test fixture access."),
        contrast="Compare primary and ablation successes, gains and losses on identical cases. Strict joint improvement requires more correct answers on both DOC and OOD. This diagnostic does not change any gate.",
        synthetic_inputs=dry["synthetic"],primary_prompt=B.PROMPT,control_prompt=M.PROMPTS["iso"],
        control_options=M.PROMPTS["options"],letter_ids=dry["atomic_ids"],class_order=["WRITE","RETRACT","NONBINDING"],
        controls="Shared FIXED identity. MGC3 uses the two remaining cached inverse-mapped rows iff top-two gap <= ln 2 by rational bounds. Center and average three rows. First argmax on ties. Zero pair prompts.",
        width=B.WIDTH,edges_per_batch=B.BATCH,padding="Right zero. Up to three edges in one batch with all 6 or 9 prompts per edge. No cross-query reuse.",
        scoring="End-to-end target match, OOD additionally requires query_ok. Decoys and flips on full DOC. Separate isolated diagnostic at competing key and 36 frame swaps. Hash-rotated endpoints and provenance, unchanged query/target.",
        failure_partition="Oracle first, then first differing gold hop. Singleton ignored/retracted. Contested last effective nonbinding or obsolete write, otherwise suppressed correct write ignored/retracted. No tournaments. Partition every original miss independently for all arms.",
        measurement="Precomputed tape. Primary intervals include BFS, tokenization, forwards, actions, graph walk and device synchronization. Controls replay cached logits outside primary spans. Synthetic extraction primes model. Each OOD peak is max across its 72 original primary spans. Global peak also covers setup and controls. NVML board-only requested 5 ms, span endpoints plus trapezoids, logical tape tokens. Post-worker nvidia-smi under guard. CPU replay and validation before verdict.",
        dry_schedule=dry["totals"],gates=metrics.GATES,decision="Only primary counts. All gates required for PASS. No partial credit within a gate.")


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
