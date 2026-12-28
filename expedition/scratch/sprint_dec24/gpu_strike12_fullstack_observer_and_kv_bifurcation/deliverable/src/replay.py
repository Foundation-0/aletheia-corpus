"""Recompute paired comparisons, sensor integrals and gate decisions offline."""
import ast
import csv
import gzip
import json
import math
import sys
from pathlib import Path
from statistics import mean,median

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"src"))
from meter import aggregate,integrate

DISCLAIMER="Uncontrolled laptop GPU board-only telemetry (excluding CPU, RAM, and display); power and energy readings depend on thermal state, ambient temperature, fan curve, and dynamic power limits."
LENS=["raw_v4_turbo","dark_only","diag_affine","costar_mse_r16","costar_mse_r32","costar_kl_r16","costar_kl_r32","orth_null","scramble_null","shuffle_null"]
KV=["raw","static_dark","prefix_pilot","iso_shrink","orth","scramble","shuffle"]
POINTER=["A","B","small_delta","raw_margin","innovation_risk","perm","scramble","iso"]
RANKS=[1,4,8,16,32,64,128]
def require(ok,msg):
    if not ok:
        raise ValueError(msg)
def same(x,y):
    require(math.isclose(x,y,rel_tol=2.e-10,abs_tol=1.e-11),f"{x} != {y}")
def read(name):
    return json.loads((ROOT/"results"/(name+".json")).read_text())

def inspect_tree():
    size=0
    for path in ROOT.rglob("*"):
        require(not path.is_symlink() and path.name!="__pycache__","tree")
        if path.is_dir():
            continue
        size+=path.stat().st_size
        require(path.suffix not in {".safetensors",".pt",".bin",".pth",".gguf",".so",".o",".log",".pyc"} and not path.read_bytes().startswith(b"\x7fELF"),str(path))
        if path.suffix==".py":
            tree=ast.parse(path.read_text())
            for node in ast.walk(tree):
                require(not isinstance(node,ast.Assert),"bare assertion")
                if isinstance(node,(ast.For,ast.AsyncFor)):
                    names={t.id for t in ast.walk(node.target) if isinstance(t,ast.Name)}
                    for inner in ast.walk(node):
                        if inner is node or not isinstance(inner,(ast.For,ast.AsyncFor,ast.comprehension)):
                            continue
                        require(not any(isinstance(part,ast.Name) and part.id in names for part in ast.walk(inner.target)),f"loop {path}:{node.lineno}")
    require(size<=10*2**20,"size")

def telemetry(name):
    info=read(name+".nvml")
    idle=list(map(int,(ROOT/"results"/(name+".idle")).read_text().split()))
    require(0<=idle[0]<50 and idle[1]==info["cleanup_bytes"]==0,"exit")
    require(info["disclaimer"]==DISCLAIMER and info["sm"]==86 and "3080" in info["board"],"device")
    with gzip.open(ROOT/"results"/(name+".csv.gz"),"rt") as f:
        reader=csv.reader(f)
        require(next(reader)==["t","power","temp","active","supported","memory_mib","utilization"],"trace fields")
        trace=[tuple(map(float,r)) for r in reader]
    require(len(trace)==info["monitor_samples"] and all(b[0]>a[0] for a,b in zip(trace,trace[1:])),"clock")
    require(max(r[5] for r in trace)==info["nvml_peak_mib"]<=5939,"board peak")
    rows=info["timed"]
    prev=trace[0][0]
    for row in rows:
        require(prev<=row["start"]<row["end"],"time")
        prev=row["end"]
        for k,v in integrate(trace,row["start"],row["end"],row["tokens"]).items():
            same(row[k],v)
        require(row["min_hz"]>=99 and row["max_gap_ms"]<=50,"sampling")
        if name!="depth":
            require(len(row["ids"])==row["tokens"],"token count")
    summary=aggregate(rows)
    for k,v in summary.items():
        same(info[k],v)
    warm=[r for r in rows if r.get("phase")=="warmup" or r["round"]==-1]
    require((len(rows),len(warm))=={"lens":(60,30),"pilot":(84,21),"depth":(168,24)}[name],"coverage")
    summary.update(warmups=len(warm),board_mib=info["nvml_peak_mib"],idle=idle,monitor_samples=len(trace))
    return summary,rows

def paired(rows,names,base):
    by_arm={}
    for name in names:
        trials=[w for w in rows if w["arm"]==name]
        require([w["round"] for w in trials]==[0,1,2],"rounds")
        by_arm[name]=trials
    require(len(rows)==3*len(names),"extra trials")
    out={}
    for name,trials in by_arm.items():
        baseline=by_arm[base]
        ratios=[w["tps"]/r["tps"] for w,r in zip(trials,baseline,strict=True)]
        joules=[w["energy_tok_per_j"]/r["energy_tok_per_j"] for w,r in zip(trials,baseline,strict=True)]
        out[name]=dict(speed=median(ratios),latency=median(1/x for x in ratios),efficiency=median(joules),
                       tps=median(w["tps"] for w in trials),tpj=median(w["energy_tok_per_j"] for w in trials))
    return out

def verify_quality(q,n):
    require(len(q["windows"])==n and .25<=q["temperature"]<=4,"quality")
    a,b,k,t=map(mean,zip(*q["windows"],strict=True))
    for x,y in zip([a,math.exp(a),math.exp(b),k,100*t],[q["nll"],q["ppl"],q["fitted_ppl"],q["kl"],q["top1"]],strict=True):
        same(x,y)
    require(0<=t<=1 and k>=0,"domain")
    return {k:v for k,v in q.items() if k!="windows"}

def outcome(checks):
    return "PASS" if all(checks.values()) else "FAIL"

def sources(data,layout):
    require([(q["part"],q["offset"],q["rows"],q["width"]) for q in data["sources"]]==layout,"source layout")
    require(len(set(q["ids_sha256"] for q in data["sources"]))==3,"distinct inputs")
    for q in data["sources"]:
        require(q["file_sha256"]==read("inputs")["corpus"][q["part"]],"corpus hash")

def lens(rows):
    d=read("lens")
    sources(d,[("train",32768,8,256),("test",180224,8,256),("math",0,8,256)])
    require(d["after_teacher_bytes"]==0,"teacher")
    spec=d["spectrum"]
    sv=spec["singular_values"]
    require(len(sv)==2048 and sorted(sv,reverse=True)==sv and min(sv)>=0,"spectrum")
    total=math.fsum(x*x for x in sv)
    cumulative=0.
    for v,q in zip(sv,spec["cumulative"],strict=True):
        cumulative+=v*v
        same(q,cumulative/total)
    for key,dist in (("effective_rank",sv),("energy_rank",[v*v for v in sv])):
        mass=math.fsum(dist)
        same(spec[key],math.exp(-math.fsum(x/mass*math.log(x/mass) for x in dist if x)))
    key=d["selected"]
    require(key==min(d["cal_kl"],key=d["cal_kl"].get) and key in LENS[5:7],"rank choice")
    require(set(d["matched"])==set([key]+LENS[-3:]),"controls")
    for r,n,b in d["matched"].values():
        require(r==int(key[-2:]) and math.isclose(n,d["matched"][key][1],rel_tol=1e-5) and math.isclose(b,d["matched"][key][2],rel_tol=1e-5),"null matching")
    for warm,test in zip(rows[::2],rows[1::2],strict=True):
        require(warm["tokens"]==8 and test["tokens"]==64 and warm["arm"]==test["arm"] and warm["prompt"]==test["prompt"],"warmup")
    times=paired(rows[1::2],LENS,LENS[0])
    gates={"latency":times[key]["latency"]<=1.015}
    quality={}
    for split in ("eval_in","eval_ood"):
        q=quality[split]={k:verify_quality(d["quality"][split][k],8) for k in LENS}
        base=q[LENS[0]]
        for a in q.values():
            dk=a["kl"]-base["kl"]
            dn=a["nll"]-base["nll"]
            a.update(delta_kl=dk,delta_nll=dn,delta_label=dn-dk,reduction=-100*dk/base["kl"])
        p=q[key]
        gates.update({split+"_kl":p["reduction"]>=5,split+"_ppl":p["ppl"]<base["ppl"],
                      split+"_fitted":p["fitted_ppl"]<base["fitted_ppl"],split+"_agreement":p["top1"]>=base["top1"]-.05})
        for control in LENS[-3:]:
            gates[split+"_"+control]=all(p[field]<q[control][field] for field in ("kl","ppl"))
    return dict(verdict=outcome(gates),gates=gates,selected=key,quality=quality,timing=times,
                ranks=[[r,sv[r-1],spec["cumulative"][r-1]] for r in RANKS],
                **{k:spec[k] for k in ("effective_rank","energy_rank","dark_fraction")})

def pilot(rows):
    d=read("pilot")
    sources(d,[("train",65536,128,257),("validation",32768,8,257),("test",131072,32,257)])
    regimes={}
    for regime in ("A","B3","B4"):
        rec=d["regimes"][regime]
        timings=paired([w for w in rows if w["regime"]==regime and w["round"]>=0],KV,"raw")
        metrics={}
        sums={}
        for name in KV:
            quality={h:verify_quality(rec["quality"][name][h],32) for h in ("both","0","1")}
            metrics[name]=dict(quality=quality,**timings[name])
            errors=rec["errors"][name]
            require(len(errors)==32 and len(errors[0][0])==(1 if regime=="A" else 2),"cache records")
            for index in (0,1):
                heads=[math.fsum(store[h] for example in errors for store in example[index]) for h in range(2)]
                sums[name,index]=[sum(heads),*heads]
        for name in KV:
            for metric,index,ref in (("transfer",0,"raw"),("point",1,"raw"),("vs_dark",0,"static_dark")):
                metrics[name][metric]=[num/den for num,den in zip(sums[name,index],sums[ref,index],strict=True)]
        m=metrics["prefix_pilot"]
        p=m["quality"]["both"]
        gates={}
        if regime=="A":
            gates["boundary"]=m["transfer"][0]>=.98
        else:
            gates.update(overall=m["transfer"][0]<=.85,heads=max(m["transfer"][1:])<=.90,
                         latency=m["latency"]<=1.03)
            for key in ("raw","orth","scramble","shuffle"):
                g=metrics[key]["quality"]["both"]
                gates[key+"_kl"]=p["kl"]<=.85*g["kl"]
                gates[key+"_ppl"]=p["ppl"]<g["ppl"]
        regimes[regime]=dict(arms=metrics,gates=gates,verdict=outcome(gates))
    return dict(regimes=regimes,verdict=outcome({k:v["verdict"]=="PASS" for k,v in regimes.items()}))

def depth(rows):
    d=read("depth")
    runs={}
    checks={}
    for seed in (11,22,33):
        record=d[str(seed)]
        require(len(set(record["splits"]))==5 and all(trace[-1][0]==400 for trace in record["training"].values()),"training")
        best=min((q for q in record["options"] if q[1]<=1.005*record["options"][-1][1]),key=lambda q:(-q[2],q[1]))
        require(record["thresholds"]["raw_margin"][:2]==[best[0],best[2]],"validation")
        for split in ("S1","S2"):
            tag=str(seed)+split
            test=record["tests"][split]
            y,hops=test["y"],test["hops"]
            require(len(y)==len(hops)==2048 and all(h in (1,2,3,4) and (split!="S2" or h!=3) for h in hops),"structure")
            hard=sum(h>2 for h in hops)
            require(test["flat"]==hard>0,"flat hard cases")
            trials=[w for w in rows if w["seed"]==seed and w["split"]==split]
            arms=paired(trials,POINTER,"B")
            margin=paired(trials,POINTER,"raw_margin")["innovation_risk"]
            for key in POINTER:
                evidence=test["arms"][key]
                correct=[int(pred==target) for pred,target in zip(evidence["pred"],y,strict=True)]
                hard_correct=sum(c for c,h in zip(correct,hops,strict=True) if h>2)
                flags=evidence.get("deep",[int(key=="B")]*len(y))
                require(len(flags)==2048 and set(flags)<={0,1},"flags")
                arms[key].update(acc=sum(correct)/len(y),hard=hard_correct/hard,hits=hard_correct,
                                 exits=len(y)-sum(flags),nll=evidence["nll"])
                if key in ("A","B"):
                    require(test["premise"][key]==hard_correct,"live premise")
            p=arms["innovation_risk"]
            gates=dict(premise=arms["B"]["hard"]>=.95 and arms["A"]["hard"]<=.15,
                       speed=p["speed"]>=1.25,energy=p["efficiency"]>=1.20,
                       margin=p["acc"]>=arms["raw_margin"]["acc"] and margin["speed"]>=1)
            if split=="S2":
                gates.update(collapse=arms["small_delta"]["hard"]<arms["B"]["hard"],
                             accuracy=p["hard"]>=.99 and abs(p["hard"]-arms["B"]["hard"])<=.01)
                for k in ("small_delta","perm","scramble","iso"):
                    gates["beat_"+k]=p["hard"]>arms[k]["hard"]
            checks[tag]=all(gates.values())
            runs[tag]=dict(hard=hard,arms=arms,gates=gates,margin_speed=margin["speed"],verdict=outcome(gates))
    return dict(verdict=outcome(checks),runs=runs)

def compute():
    inspect_tree()
    results={"telemetry":{}}
    for name,fn in (("lens",lens),("pilot",pilot),("depth",depth)):
        results["telemetry"][name],windows=telemetry(name)
        results[name]=fn(windows)
    return results

def main():
    results=compute()
    import render
    page=render.results_page(results)
    compact=json.dumps(results,sort_keys=True,allow_nan=False,separators=(",",":"))+"\n"
    if sys.argv[1:]==["--render"]:
        (ROOT/"results/summary.json").write_text(compact)
        (ROOT/"RESULTS.md").write_text(page)
    else:
        require(not sys.argv[1:],"unexpected argument")
        require((ROOT/"results/summary.json").read_text()==compact,"summary")
        require((ROOT/"RESULTS.md").read_text()==page,"results")
        for path in ("README.md","RESULTS.md"):
            body=(ROOT/path).read_text()
            require(body.count(DISCLAIMER)==1,"disclaimer")
    print(compact,end="")

if __name__=="__main__":
    main()
