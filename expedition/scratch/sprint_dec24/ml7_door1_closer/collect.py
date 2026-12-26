"""Offline aggregation. Refuse incomplete GPU runs, inconsistent splits or stale checks."""
import runpy, hashlib, json
from pathlib import Path
base=Path(__file__).resolve().parent
core=runpy.run_path(str(base/"door1_ml7_closer.py"))
require=core["require"]
def sha(name):
    return hashlib.sha256((base/name).read_bytes()).hexdigest()

def read(name):
    return json.loads((base/(name+".json")).read_text())

def collect():
    first,second,gem,work=[read(f) for f in ("cycle1","cycle2","gemma","worked")]
    out=read("output")
    r4=read("r4")
    idle=read("idle")
    source=sha("door1_ml7_closer.py")
    require(r4["sha256"]==source and idle["used_MiB"]<50,"terminal check")
    history=read("source_history")
    for expected,edits in history.items():
        lines=(base/"door1_ml7_closer.py").read_text().splitlines(keepends=True)
        for i,j,replace in reversed(edits):
            lines[i:j]=replace
        require(hashlib.sha256("".join(lines).encode()).hexdigest()==expected,"history")
    for x in (first,second,gem,work,out):
        require(x["allocated_exit"]==0 and x["peak_reserved"]<=6.5*2**30,"cleanup")
        require(x["source"] in (source,*history),"source hash mismatch")
    require(first["data_sha256"]==second["data_sha256"]==out["data_sha256"],"split mismatch")
    _,cal,ev=core["dataset"]()
    require(core["digest"](json.dumps([cal,ev,core["TASKS"]]).encode())==first["data_sha256"],"source split")
    lengths=[len(s)-1 for s in ev[6:]]
    for run in (first,second,out,work):
        for k,row in run["arms"].items():
            if k=="CAL":
                continue
            require(row["tokens"]==sum(lengths) and len(row["blocks"])==6,"token count")
            for m in ("nll","kl","top1"):
                weighted=sum(n*v[m] for n,v in zip(lengths,row["blocks"]))/sum(lengths)
                require(abs(weighted-row[m])<1e-10,"block mismatch")
            if k.startswith("RESTORE_"):
                continue
            require(len(row["answers"])==len(row["eos"])==6,"missing task")
            pred=[s.splitlines()[-1].strip() if s and run is work else s for s in row["answers"]]
            correct=sum(x==gold and end for x,(_,gold),end in zip(pred,core["TASKS"],row["eos"]))
            require(correct==row["correct"],"task mismatch")
            if run is not work:
                require(all(row["eos"]),"direct truncation")
    a,b=first["arms"],second["arms"]
    require(len(a)==20 and len(b) in (9,11) and len(work["arms"])==10,"incomplete run")
    for k in ("C2_O","C2_DIAG_O"):
        require(sum(out["arms"][k]["rows"].values())==35328,"budget")
        b[k]=out["arms"][k]
    require(out["arms"]["BF16_REF"]["nll"]==a["BF16_REF"]["nll"],"output reference")
    require(a["BF16_REF"]["answers"]==b["BF16_REF"]["answers"] and a["BF16_REF"]["nll"]==b["BF16_REF"]["nll"],"reference mismatch")
    require(a["ML7B_TRACE_W4W6"]["mask_sha256"]==a["ML7AB_BRAID"]["mask_sha256"]==b["C2_PULLBACK"]["mask_sha256"],"routing")
    for k,z in work["arms"].items():
        if k!="CAL":
            require(all(z[m]==(a|b)[k][m] for m in ("nll","kl","top1")),"NLL changed with batch peers")
    cands=["ML7B_TRACE_W4W6","ML7A_INPUT_GAUGE","ML7AB_BRAID"]
    ranked=sorted(cands,key=lambda k:a[k]["kl"])
    win=ranked[0]
    def compare(z):
        result={}
        for m in ("kl","nll"):
            tests={}
            for name in ("NULL_RAND","NULL_MAG","NULL_FREQ_OR_SCRAMBLED"):
                if name=="NULL_MAG":
                    margins=[u[m]-v[m] for u,v in zip(a[name]["blocks"],z["blocks"])]
                    unit="blocks"
                    delta=a[name][m]-z[m]
                else:
                    margins=[a[f"{name}_{seed}"][m]-z[m] for seed in core["SEEDS"]]
                    delta=sum(margins)/len(margins)
                    unit="seeds"
                tests[name]=dict(unit=unit,delta=delta,margins=margins,wins=sum(y>0 for y in margins),
                                 p=core["signp"](margins))
            for r,p in zip(tests.values(),core["holm"]([r["p"] for r in tests.values()])):
                r["holm"]=p
            result[m]=tests
        return result
    nulls={k:compare((a|b)[k]) for k in cands+["C2_DIAG","C2_PULLBACK","C2_O","C2_DIAG_O"]}
    gain={k:1-z["kl"]/a["W4_RTN"]["kl"] for k,z in (a|b).items() if "kl" in z}
    gateA=a["CAL"]["fp64"]<=1e-12 and a["CAL"]["bf16_peak"]<=.003 and a["ML7B_TRACE_W4W6"]["gate_error"]==0
    gateB=any(gain[k]>=.2 and all(v["holm"]<.01 and v["delta"]>0 and
        (v["unit"]=="blocks" or v["wins"]==5) for test in nulls[k].values() for v in test.values()) for k in cands)
    gateC=all(a[win]["eos"]) and (a[win]["correct"]>a["W4_RTN"]["correct"] or a[win]["correct"]==a["BF16_REF"]["correct"])
    kv={m:a["KV_Q4"][m]/a["KV_Q8"][m] for m in ("key_error_variance","kl")}
    result=dict(cycle1=first,cycle2={**second,"arms":{k:v for k,v in b.items() if k not in ("C2_O","C2_DIAG_O")}},output_run=out,gemma=gem,supplement=work,r4=r4,idle=idle,
        tests=nulls,relative_kl_reduction=gain,kv_q4_over_q8=kv,kv_bf16_arm="BF16_REF",cycle1_best_kl=win,
        gates=dict(A=gateA,B=gateB,C_literal=gateC,C_floor=a["BF16_REF"]["correct"]==0,
                   D_measured=True),terminal="CLOSED_ARTIFACT",
        source_sha256={n:sha(n) for n in ("door1_ml7_closer.py","source_history.json","collect.py","verify.py")},
        scope="Runnable experiment. No claim of superiority or general impossibility.")
    result["protocol"]=dict(calibration_prompts=core["CAL"],eval_nll=core["BLOCKS"],eval_gen=core["TASKS"],
        dory_loops=4,weight_group=128,kv_group=32,seeds=core["SEEDS"],max_new_tokens=16,
        split_counts=dict(cal_tokens=sum(map(len,cal)),nll_targets=sum(lengths),tasks=6),
        paired_test="One-sided exact sign, Holm across three controls per arm and metric",
        gate_B_min_gain=.20,gate_B_alpha=.01,gate_B_max_increment_bpw=.25)
    result["gemma"]["verdict"]="NULL for improvement" if gem["64"]["nll"]>=gem["1"]["nll"] else "lower NLL"
    core["save"]("results_door1_ml7.json",result)
    return result
if __name__=="__main__":
    print(collect()["gates"])
