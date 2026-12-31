#!/usr/bin/env bash
# Independent CPU reconstruction. Run only once the worker has exited and the verdict is sealed.
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=2
test -f phase2/VERDICT.json
sha256sum --quiet -c SHA256SUMS.txt
(cd phase2 && sha256sum --quiet -c SHA256SUMS.txt)
"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B - <<'PY'
import sys,csv,gzip,json,bisect,hashlib,math
from fractions import Fraction as Q
from collections import Counter,defaultdict
from pathlib import Path
sys.path.insert(0,'src')
from archive76 import ROOT,OUT,REG,need,read,sha,pin,cpu,M,archive,encode,DOC,OOD
cpu()
import numpy as np

plan=read(REG)
verdict=read(OUT/"VERDICT.json")
need(verdict["registration"]==sha(REG) and verdict["cpu_replay"] and verdict["nvml_replayed"],"verdict")
prior=ROOT.parent/"astra75_det_order_wedge"
M.check_manifest(prior,"2acfe0d38e38f79a25bd6e4f62d3d22ed1c460acd7576c524495060bfca4c035",22)
M.check_manifest(prior/"phase2","2a31ef4d3028dd44717412eb5921f581808962e94e9596c0c5c9e3e32412b81b",17)
def load(p):
    return json.loads(gzip.decompress(p.read_bytes()))
def table(directory):
    with (directory/"QUERIES.csv").open(newline="") as fd:
        rows=list(csv.DictReader(fd))
    index={(r["key"]+"/"+r["orientation"],r["arm"]):r for r in rows}
    need(len(index)==len(rows),"CSV duplicates")
    return index
def coords(o):
    rows=o["logits"]
    need(len(rows) in (6,9) and all(len(y)==2 for y in rows[3:]),"orbit size")
    c3=[tuple(map(Q,v)) for v in rows[:3]]
    z=M.cyclic(c3)
    q=[np.float32(float(Q(a)-Q(b))) for a,b in rows[3:]]
    base=q[3:] or q
    delta=[np.float32(float(a)-float(b)) for a,b in zip(q[:3],base,strict=True)]
    return np.array([float(v) for v in z]+q[:3]+delta,dtype=np.float32),c3

def npy(k):
    return np.load(OUT/(k+".npy"),allow_pickle=False)

arms=[plan[k] for k in ("primary","ablation","additional_control","reference")]
heads=[npy("W_cal"),npy("W_no_delta")]
fit=read(OUT/"FIT.json")
syn=read(ROOT/"SYNTHETIC76.json")
synth=np.stack([coords(o)[0] for o in load(OUT/"SYNTHETIC_LOGITS.json.gz")])
need(np.array_equal(synth,npy("synthetic_features")),"synthetic features")
diagnostics={}
n=len(syn["train"])
labels=np.array([r["label"] for r in syn["train"]+syn["val"]])
for j,head in enumerate(heads):
    k=[9,6][j]
    need(head.shape==(3,k+1) and head.dtype==np.float32 and head.size<=48,"storage")
    need(hashlib.sha256(head.tobytes()).hexdigest()==fit["weights_sha"][j],"head hash")
    rows=fit["fit"][arms[j]]
    choice=min(rows["grid"],key=lambda r:(r["val_nll"],-float(r["l2"])))
    need(choice["l2"]==rows["chosen"],"selection")
    # Full three-class gradient at the serialized head, computed independently of the solver.
    design=np.column_stack([synth[:,:k],np.ones(len(labels))])
    z=design@head.T
    p=np.exp(z-z.max(axis=1,keepdims=True))
    p/=p.sum(axis=1,keepdims=True)
    residual=(p[:n]-np.eye(3)[labels[:n]]).T @ design[:n]
    residual[:,:-1]+=float(rows["chosen"])*head[:,:-1].astype(np.float64)
    vloss=-np.log(p[np.arange(n,len(labels)),labels[n:]]).mean()
    need(abs(vloss-choice["val_nll"])<1e-5 and np.max(abs(residual))<0.05,"export fit")
    matrix={}
    for split,sl in (("train",slice(None,n)),("val",slice(n,None))):
        matrix[split]=np.bincount(3*labels[sl]+z[sl].argmax(1),minlength=9).reshape(3,3).tolist()
    diagnostics[arms[j]]=dict(true_by_predicted=matrix,l2=choice["l2"],parameters=head.size,
                              fp32_head_gradient_inf=float(np.max(abs(residual))),val_nll=float(vloss))

csv75=table(prior/"phase2")
csv76=table(OUT)
need(len(csv75)==6696 and len(csv76)==8928,"populations")
old={t["key"]:t for t in load(prior/"phase2/OUTPUTS.json.gz")}
new={t["key"]:t for t in load(OUT/"OUTPUTS.json.gz")}
need(len(old)==len(new)==2232,"case coverage")
counts=Counter()
cross=defaultdict(Counter)
feature_rows=[]
delta_groups=defaultdict(list)
paired_edges=defaultdict(Counter)
tags=plan["class_order"]
f=archive()
for case in M.fixtures(f):
    for orientation in (["original","reversed","scrambled"] if case.row["suite"]==DOC else ["original","scrambled"]):
        key=case.key+"/"+orientation
        g=M.scramble(case.graph) if orientation=="scrambled" else case.graph
        a=old.pop(key)
        b=new.pop(key)
        need(a["query"]==b["query"] and pin(b["query"])==pin(case.query) and
             a["graph"]==b["graph"]==pin(g.edges),"tape")
        edges=M.candidates(g,case.query)[::(-1 if orientation=="reversed" else 1)]
        before={r["arm"]:r for r in a["results"]}
        after={r["arm"]:r for r in b["results"]}
        need(set(after)==set(arms),"arm identity")
        # Reconstruct every historical and new CSV answer using the archived per-key ledger.
        for version,results,table_rows in ((75,before,csv75),(76,after,csv76)):
            for arm,res in results.items():
                row=table_rows.pop((key,arm))
                need([e.t for e in edges]==res["offsets"] and row["stream_sha"]==case.row["stream_sha"],"tape join")
                actions={e:M.ACTIONS[tags.index(x)] for e,x in zip(edges,res["actions"],strict=True)}
                result=M.resolve(g,case.query,actions)
                multi=[v for v in M.buckets(edges).values() if len(v)>1]
                iso=M.replay(multi[0],actions) if len(multi)==1 else None
                need(result==res["answer"]==row["answer"] and case.hit(result)==int(row["hit"]) and
                     res["isolated"]==iso and (iso or "")==row["isolated"] and row["target"]==case.row["target"]
                     and int(row["selected"])==len(edges) and row["pairs"]=="0","ledger replay")
                counts[f"rows_{version}"]+=1
                if version==76 and arm in before:
                    cross[arm].update(rows=1,changed_answers=int(before[arm]["answer"]!=result),
                        changed_actions=sum(x!=y for x,y in zip(before[arm]["actions"],res["actions"],strict=True)))
        legacy=[o for o in a["observations"] if o["kind"]=="ID"]
        rotations={t:[] for t in before[arms[3]]["fallback"]}
        rots=iter(o for o in a["observations"] if o["kind"]=="ROT")
        for t in rotations:
            rotations[t]=[next(rots),next(rots)]
        need(next(rots,None) is None,"rotation count")
        weak=[]
        for i,(e,o,ident) in enumerate(zip(edges,b["observations"],legacy,strict=True)):
            x,c3=coords(o)
            feature_rows.append(x)
            need((len(o["logits"])==9)==bool(e.prev and e.t not in g.prior_proposals),"mask")
            need(o["hashes"][0]==ident["input_sha"],"identity prompt")
            if e.t in rotations:
                need(o["hashes"][1:3]==[r["input_sha"] for r in rotations[e.t]],"rotation prompts")
                counts["archived_rotations"]+=2
            counts["identity_prompts"]+=1
            counts["identity_logits_changed"]+=int(o["logits"][0]!=ident["logits"])
            counts["framed" if len(o["logits"])==9 else "bare"]+=1
            if orientation=="original":
                gold=tags[min(2,case.gold.get(e.text,3))]
                first,second=[after[arm]["actions"][i] for arm in arms[:2]]
                for suite in ([case.row["suite"]] if case.row["suite"] in (DOC,OOD) else
                              ["T1-T3"]+(["edit_stress"] if case.row["condition"]=="edit_stress" else [])):
                    for context in ("all","framed" if len(o["logits"])==9 else "bare"):
                        name="/".join((suite,gold,context))
                        delta_groups[name].append(x[6:].tolist())
                        paired_edges[name].update(n=1,primary=int(first==gold),ablation=int(second==gold),
                            gains=int(first==gold and second!=gold),losses=int(second==gold and first!=gold),
                            actions_changed=int(first!=second))
            if M.uncertain(c3[0],M.LN2):
                weak.append(e.t)
            decisions=[M.classify(M.cyclic(c3[:1],fixed=True)),M.gated(c3[0],lambda:c3[1:],M.LN2)]
            for arm,expected in zip(arms[2:],decisions,strict=True):
                need(after[arm]["actions"][i]==tags[M.ACTIONS.index(expected)],"legacy algebra")
            for arm,head in zip(arms[:2],heads,strict=True):
                # Use a separate FP64 dot as a decision robustness check.
                val=head.astype(np.float64)@np.append(x[:head.shape[1]-1],1.)
                need(after[arm]["actions"][i]==tags[val.argmax()],"calibration argmax")
                counts["calibrated_decisions"]+=1
        need(weak==after[arms[3]]["fallback"],"ln2 branch")
        counts["weak"]+=len(weak)
        counts["variants"]+=1
need(not csv75 and not csv76 and not old and not new,"unjoined")
need(np.array_equal(np.stack(feature_rows),npy("eval_features")),"semantic cache")

power=load(OUT/"NVML.json.gz")
trace=power["trace"]
ts=[s[0] for s in trace]
gaps=sorted(b-a for a,b in zip(ts,ts[1:]))
need(gaps[0]>0 and power["poll_ms"]==5 and power["board_only"],"live trace")
def integral(points):
    # Sum exact rational trapezoids in milliwatt nanoseconds.
    return float(Q(sum((a[1]+b[1])*(b[0]-a[0]) for a,b in zip(points,points[1:])),2*10**12))
joules=integral(trace)
energy=read(OUT/"ENERGY.json")
hardware=read(OUT/"GPU_TEARDOWN.json")
need(energy["trace"]["joules"]==joules==hardware["board_joules"],"full energy")
empty=Counter()
spans=[]
rounding={}
for key,s in power["meters"].items():
    ((a,b),)=s["intervals"]
    points=[a]+trace[bisect.bisect_right(ts,a[0]):bisect.bisect_left(ts,b[0])]+[b]
    val=integral(points)
    dt=b[0]-a[0]
    # The archived meter divides the integer area by a binary64 constant.
    # Verify that exact operation separately from single rounding of the rational.
    area=sum((u[1]+v[1])*(v[0]-u[0]) for u,v in zip(points,points[1:]))
    meter_val=area/2e12
    need(s["joules"]==meter_val and s["ns"]==dt and s["samples"]==len(points) and val>0,"meter replay")
    if val!=meter_val:
        need(abs(val-meter_val)<=math.ulp(val),"rational rounding discrepancy")
        rounding[key]=dict(recorded_j=meter_val,rational_rounded_j=val,absolute_j=abs(val-meter_val),
                           ulps=abs(val-meter_val)/math.ulp(val),area_mW_ns_twice=area)
    for k,t in (("nvml_avg_power_w",val*1e9/dt),("energy_j_per_tok",val/s["tokens"]),
                ("energy_tok_per_j",s["tokens"]/val),("energy_wh_run",val/3600)):
        need(math.isclose(t,s[k],rel_tol=1e-14),"energy units")
    if len(points)==2:
        empty[key.split("/")[-1]]+=1
    spans.append((a[0],b[0]))
spans.sort()
need(len(spans)==2233 and all(x[1]<=y[0] for x,y in zip(spans,spans[1:])),"interval partition")
longest=max(zip(ts,ts[1:]),key=lambda pair:pair[1]-pair[0])
telemetry=dict(rational_rounding=rounding,exact_meter_replay_mismatches=0,spans=len(spans),samples=len(trace),endpoint_only=empty,trace_joules=joules,median_gap_ns=gaps[len(gaps)//2],
               p99_gap_ns=gaps[len(gaps)*99//100],max_gap_ns=gaps[-1],gaps_over_10ms=sum(d>10000000 for d in gaps),
               longest_gap_intersects_spans=sum(x<longest[1] and longest[0]<y for x,y in spans),board_only=True)
audit=read(ROOT/"AUDIT76.json")
contrast={}
for key in (DOC,"T1-T3","edit_stress",OOD,"OOD-524288"):
    primary=audit["groups"][arms[0]][key]
    base=audit["groups"][arms[1]][key]
    gain,loss=primary["gain_vs_ablation"],primary["loss_vs_ablation"]
    need(primary["hit"]-base["hit"]==gain-loss,"paired differences")
    contrast[key]=dict(n=primary["n"],primary=primary["hit"],without_delta=base["hit"],gain=gain,loss=loss,net=gain-loss)
for k,x in delta_groups.items():
    paired_edges[k]["mean_delta"]=np.mean(x,axis=0).tolist()
    paired_edges[k]["median_delta"]=np.median(x,axis=0).tolist()
    if k.endswith("/bare"):
        need(not np.any(x),"empty context cancellation")
out=dict(status="PASS",posthoc=True,paired_edges=paired_edges,receipt=sha(OUT/"SHA256SUMS.txt"),audit=sha(ROOT/"AUDIT76.json"),
         counts=counts,operators_vs_astra75=cross,fit=diagnostics,delta_vs_no_delta=contrast,
         strict_joint_improvement=all(contrast[g]["net"]>0 for g in (DOC,OOD)),
         telemetry=telemetry,ood_reachable_by_form=audit["ood_reachable_by_form"],
         replay_residual=0,class_order=tags)
sys.stdout.buffer.write(encode(out))
PY
