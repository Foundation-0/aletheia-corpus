"""CPU-only reconstruction. Invalid evidence raises, missed scientific gates are reported."""
import ast
import json
import math
import os
from pathlib import Path
from statistics import fmean
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from live_v5 import TRACE,SOURCES,sha
from telemetry_v5 import Controller,PERIOD,shuffle_key
BATCH = (1,2,8,32)
LOCK = (35,25)


def check(ok,msg):
    if not ok:
        raise RuntimeError(msg)


def provenance(d):
    check(d["seed"]==3255 and d["sms"]==48 and d["schema"]==5 and d["sm"]==86 and "3080" in d["device"],"device")
    check(d["sources"]=={p:sha(ROOT/p) for p in SOURCES},"sources")
    for f in [ROOT/p for p in SOURCES if p.endswith(".py")]+[Path(__file__)]:
        check(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(f.read_bytes()))),"syntax")
    check(sha(ROOT/"replay_v3.json")=="96cc13286438ce7c718e2e8e076c789c571d73b3913779906e083a7ec6fc1cb5","V3 anchor")
    check(sha(ROOT/"replay_v4.json")=="2c0c8f1ae35f0beb0ea86f0ad232a8b1207c251e6211364be21cdc5746c9d54f","V4 anchor")
    check(d["corpus"]==json.loads((ROOT/"replay_v4.json").read_bytes())["corpus"],"V4 corpus")


def cleanup(d):
    check(d["allocated_exit"]==d["rc"]==0 and 0<=d["post_exit_mib"]<50,"exit")
    check(0<d["peak_mib"]<=d["reserved_mib"]<4096 and d["worker_seconds"]<360,"peak")
    check(len(d["warm"])==8 and all(z-a>=2e9 for a,z in d["warm"]),"preheat")


def corpus(d):
    c = d["corpus"]
    check(c["model"]=="8faed761d45a263340a0528343f099c05c9a4323","revision")
    check(d["calibration"]==dict(split="train",inputs=2048,clip=[1.,.975,.95,.925,.9,.875,.85,.825,.8],
                                protected=[0,26,27],damp=.01),"calibration")
    train,test = (c[s] for s in ("train","test"))
    check(train["blob"]!=test["blob"] and len(train["tokens"])==2049 and len(test["tokens"])==1025,"split")
    def windows(r):
        t = r["tokens"]
        return {tuple(t[i:i+256]) for i in range(len(t)-255)}
    check(windows(train).isdisjoint(windows(test)),"overlap")
    old = json.loads((ROOT/"replay_v3.json").read_bytes())["corpus"]
    check(all(c[k]==old[k] for k in ("train","test","weight","model","wiki")),"V3 split")


def packing(d):
    names = ["self_attn."+s+"_proj" for s in "qkvo"]+["mlp."+s+"_proj" for s in ("gate","up","down")]
    shapes = [[n,1536] for n in (1536,256,256,1536,8960,8960)]+[[1536,8960]]
    check(len(d["matrices"])==196,"matrix count")
    for i,m in enumerate(d["matrices"]):
        check((m["l"],m["name"],m["shape"])==(i//7,names[i%7],shapes[i%7]),"projection")
        q = m["w4"]
        check(q["scales"]*128==m["w2"]["roundtrip"]==q["roundtrip"]==math.prod(m["shape"]),"scope")
        check(len(q["bytes"])==16 and all(0<=v<=14 for v in q["codes"]) and
              [v for x in q["bytes"] for v in (x&15,x>>4)]==q["codes"],"W4 corruption")
        check(all(len(h)==64 for h in [q["scale"],q["packed"],m["w2"]["packed"],m["w2"]["scale"]]),"hashes")
        t = m["w2"]
        check(t["damp"]>0 and t["panels"]==m["shape"][1]//128 and t["feedback"]>0,"GPTQ")
    check(len(d["thresholds"])==28,"threshold coverage")
    for t in d["thresholds"]:
        check(0<t["35"]["tau"]<t["25"]["tau"],"threshold order")
        for p in LOCK:
            x = t[str(p)]
            check(x["below"]<=x["index"]<x["below"]+x["at"]<=2048*8960 and
                  x["index"]==(2048*8960-1)*(100-p)//100,"quantile")


def optimum(row):
    path = row["opt"]
    check(path[0][0]==1 and max(abs(x-y) for x,y in zip(path[0][1:5],row["nll"]))<2e-5,"raw temperature")
    for step in path:
        check(len(step)==7 and all(map(math.isfinite,step)) and step[0]>=0 and step[-1]>=-1e-5,"moments")
    # Re-execute safeguarded Newton from the four-window loss/gradient/curvature cache.
    b,lo,hi = 1.,0.,math.inf
    for i,step in enumerate(path):
        check(step[0]==b,"Newton step")
        g,h = step[-2:]
        if abs(g)<2e-6 or (b==0 and g>=0):
            check(i==len(path)-1,"Newton stopping")
            break
        if g>0:
            hi = b
        else:
            lo = b
        trial = b-g/max(h,1e-12)
        b = trial if lo<trial<hi else (lo+hi)/2 if math.isfinite(hi) else 2*b
    ordered = sorted(path)
    for a,b in zip(ordered,ordered[1:]):
        u = fmean(b[1:5])-fmean(a[1:5])
        dx = b[0]-a[0]
        check(a[-2]*dx-2e-5<=u<=b[-2]*dx+2e-5,"convexity")
    b,*loss,g,h = path[-1]
    check((abs(g)<2e-6 or (b==0 and g>=0)) and fmean(loss)<=fmean(row["nll"])+2e-5,"optimum")
    return math.exp(fmean(loss)),1/b if b else None


def quality(d):
    active = {}
    for r in d["quality"]:
        name = r["arm"] if r["arm"]!="w4" else str(r["p"])
        check(name not in active and r["draw"]==0 and r["seed"] is None,"active")
        check(len(r["kl_full"])==(4 if r["arm"]=="w4" else 0),"reference coverage")
        check(len(r["nll"])==len(r["kl"])==4 and min(r["kl"])>=-1e-6,"endpoint")
        scaled,t = optimum(r)
        active[name] = dict(ppl=math.exp(fmean(r["nll"])),kl=fmean(r["kl"]),
                            full=fmean(r["kl_full"]) if r["kl_full"] else None,scaled=scaled,t=t)
    check(set(active)=={"dense","ternary","protected","100","35","25"},"arms")
    check(abs(active["dense"]["kl"])<1e-6 and abs(active["100"]["full"])<1e-6,"self KL")
    return active


def draws(d,active):
    data = {p:{} for p in LOCK}
    for row in d["null"]:
        p,j = row["p"],row["draw"]
        check(p in LOCK and 1<=j<=600 and j not in data[p],"draw identity")
        check(len(row["nll"])==len(row["kl"])==4 and all(math.isfinite(x) and x>=0 for x in row["kl"]),"null loss")
        scaled,t = optimum(row)
        data[p][j] = dict(ppl=math.exp(fmean(row["nll"])),kl=fmean(row["kl"]),scaled=scaled,t=t)
    tests = []
    for p in LOCK:
        check(len(data[p])==600,"missing draw")
        for field in ("ppl","kl","scaled"):
            x = active[str(p)][field]
            vals = [v[field] for v in data[p].values()]
            wins = sum(x<y for y in vals)
            tests.append(dict(budget=p,metric=field,active=x,mean=fmean(vals),lo=min(vals),hi=max(vals),
                              wins=wins,rank=601-wins,p=(601-wins)/601))
    high = 0
    for i,test in enumerate(sorted(tests,key=lambda t:t["rank"])):
        high = min(601,max(high,(6-i)*test["rank"]))
        test.update(adjusted=high,holm=high/601)
    return tests


def budget(d):
    import hashlib,struct
    rows = d["unions"]
    check(len(rows)==224,"union coverage")
    result = {}
    token = {}
    for p in LOCK:
        for b in BATCH:
            group = [r for r in rows if (r["p"],r["b"])==(p,b)]
            check([r["l"] for r in group]==list(range(28)),"union layers")
            for r in group:
                x = r["counts"]
                check(len(x)==1024//b and 0<=min(x)<=max(x)<=8960,"union bounds")
                if b==1:
                    token[p,r["l"]] = (sum(x),hashlib.sha256(struct.pack("<1024q",*x)).hexdigest())
            vals = [k/8960 for r in group for k in r["counts"]]
            mu = 1-math.prod(((1-p/100)*8.2+i)/(8.2+i) for i in range(b))
            result[f"{p}-{b}"] = dict(mean=fmean(vals),prediction=mu,lo=min(vals),hi=max(vals))
    seen = {}
    for r in d["shuffle"]:
        p,l,o = r["p"],r["l"],r["offset"]
        check(o in (0,200,400) and p in LOCK and 0<=l<28 and (p,l,o) not in seen,"shuffle coverage")
        check(r["seed"]==325500000+100*o+l and len(r["sha"])==64,"shuffle seed")
        check(token[p,l]==(r["kept"],r["tokens"]),"token budgets")
        seen[p,l,o] = r["sha"]
    check(len(seen)==168 and len(set(seen.values()))==84 and
          all(seen[35,l,o]==seen[25,l,o] for p,l,o in seen),"paired masks")
    return result


def sensors(d):
    ctrl = Controller()
    paused = False
    for i,v in enumerate(d["samples"]):
        check(v["events"]==0 and v["throttle"]&0xc8==0 and 0<=v["vram_mib"]<4096,"NVML")
        _,state = ctrl.update(v)
        check(v["seq"]==i and v["state"]==state and v["action"]==LOCK[int(ctrl.cool)],"SEIG-5")
        j = (i//4-1)*4+(i+1)%4 if i>=4 else 0
        key = shuffle_key(d["samples"][j])
        paused = v["gpu_c"]>=78 or (paused and v["gpu_c"]>75)
        check(v["word"]==(i<<8)|((key+1)<<1)|int(ctrl.cool) and v["paused"]==paused,"dispatch")
        check(v["ns"]<=v["power_ns"]<=v["published"] and v["power_w"]>0,"telemetry")
        if i:
            check(v["ns"]>d["samples"][i-1]["ns"],"sensor clock")


def numeric(d):
    check([(r["n"],r["pos"]) for r in d["xor"]]==[(n,p) for n in (4,8) for p in (4095,1000000)],"xor cases")
    for r in d["xor"]:
        n = r["n"]
        check(r["correct"]==n*n and r["drift"]<1e-14,"RoPE")
        for i in range(n*n):
            key = i//n ^ i%n
            check(abs(r["fp32"][i]-key)<1e-4 and abs(r["scores"][i]-key)<1e-12 and
                  r["masks"][i]==list(range(14*key,14*key+14)),"XOR")
            phi = r["features"][i]
            check(len(phi)==64 and abs(sum(v*v for v in phi)-1)<1e-12,"Hermitian unit")
            for g in range(8):
                bit = g%(n.bit_length()-1)
                x,y = (i//n>>bit)&1,(i%n>>bit)&1
                z = int(x==y)
                check(all(abs(phi[g*8+j]-v*phi[g*8+1])<1e-13 for j,v in
                          enumerate([z,1,z,z,1,z,y-x,y-x])),"Hermitian bands")
    check([(v["b"],v["l"]) for v in d["local"]]==[(b,l) for b in BATCH for l in range(28)],"local coverage")
    local = {}
    for b in BATCH:
        rows = [v for v in d["local"] if v["b"]==b]
        for r in rows:
            check(len(r["parity"])==3 and len(r["errors"])==6,"fusion")
            check([v["p"] for v in r["down"]]==[100,35,25],"down coverage")
            check(8960==r["down"][0]["union"]>=r["down"][1]["union"]>=r["down"][2]["union"]>=0,"union")
        errs = [e for r in rows for e in r["errors"]+[x["error"] for x in r["down"]]]
        parity = [e for r in rows for e in r["parity"]]
        check(all(0<=x<1 for x in errs+parity),"errors")
        local[b] = dict(max=max(errs),parity=max(parity),
                        tap=[fmean(r["down"][i]["union"]/8960 for r in rows) for i in (1,2)])
    check([(x["b"],x["p"]) for x in d["logits"]]==[(b,p) for b in BATCH for p in (100,35,25)],"logits")
    logits = {}
    for x in d["logits"]:
        check(all(len(x[k])==x["b"] and all(0<=v<10 for v in x[k]) for k in ("free","frozen")),"logit KL")
        logits[f'{x["b"]}-{x["p"]}'] = {k:fmean(x[k]) for k in ("free","frozen")}
    return local,logits


def cycle(d):
    s = d["samples"]
    a,r,h,z = d["cycle"]
    check(0<a<r<h<z<len(s) and r-a>=5 and h-r>=30 and z-h>=35,"stress intervals")
    check(s[r-1]["ns"]<=d["load"][0]<=s[r]["ns"] and s[h-1]["ns"]<=d["load"][1]<=s[h]["ns"],"load alignment")
    edges = [i for i in range(1,len(s)) if s[i]["action"]!=s[i-1]["action"]]
    loop = [i for i in edges if a<=i<z]
    n = sum(j==i+1 for i,j in zip(edges,edges[1:]))
    ok = (len(loop)==2 and r<=loop[0]<h<=loop[1] and s[loop[0]]["gpu_c"]<72 and
          s[loop[0]]["state"]["upper"]>=.98 and s[loop[1]]["state"]["upper"]<=.92 and
          s[a]["action"]==s[z-1]["action"]==35 and min(d["stress_steps"])>0 and n==0)
    return dict(edges=edges,loop=loop,chatter=n,ok=ok)


def timing(d):
    check(d["dispatch"]=={"1":35,"2":35,"8":100,"32":100},"dispatch")
    s = d["samples"]
    times = {}
    for w in d["windows"]:
        b,names = w["b"],w["names"]
        check(len(w["rows"])>=12 and b in BATCH,"window")
        for i,group in enumerate(w["rows"]):
            check([r[0] for r in group]==(names[::-1] if i%2 else names),"pair order")
            snap = group[0][1]
            sample = s[snap>>8]
            check(sample["word"]==snap and not sample["paused"],"snapshot")
            if len(group)>1:
                check(group[0][3]<=group[1][2] and group[1][3]-sample["ns"]<PERIOD and
                      group[1][3]<=s[(snap>>8)+1]["published"],"epoch")
            for name,word,a,z,cost,ev in group:
                check(word==snap and sample["published"]<=a and w["start"]<=a<z<=w["end"],"step time")
                check(0<=cost<z-a and 0<ev<100 and (cost>0)==("fixed" in names and name!="fixed"),"read")
                times.setdefault((b,name),[]).append(((z-a)/1e6,ev,sample["power_w"],cost))
    expected = {(b,k) for b in BATCH for k in ("fp16_stack","fixed","stack_35","stack_25","stack_100")}
    expected.update((1,n) for scope in ("core","routed","mlp") for n in
                    ["fp16_"+scope,scope+"_100",scope+"_35",scope+"_25"])
    check(set(times)==expected,"timing coverage")
    stats = {}
    for (b,k),rows in times.items():
        t,e,p,c = map(fmean,zip(*rows))
        energy = fmean(w*ms/1000 for ms,_,w,_ in rows)
        stats[f"{b}-{k}"] = dict(n=len(rows),ms=t,event=e,power=p,energy=energy,edp=energy*t/1000,tax=c/t/1e4)
    gains = {}
    for b in BATCH:
        ref = stats[f"{b}-fp16_stack"]
        test = stats[f'{b}-stack_{d["dispatch"][str(b)]}']
        fixed = stats[f"{b}-fixed"]
        check(test["n"]==fixed["n"],"paired count")
        gains[b] = dict(speed=ref["ms"]/test["ms"],edp=ref["edp"]/test["edp"],
                        overhead=100*(test["ms"]/fixed["ms"]-1),tax=test["tax"])
    mlp = stats["1-fp16_mlp"]["ms"]/stats["1-mlp_35"]["ms"]
    drop = 100*(1-stats["1-routed_25"]["ms"]/stats["1-routed_35"]["ms"])
    return stats,gains,mlp,drop


def judge(active,tests,local,logits,loop,gains,mlp,drop):
    cond = [
        dict(normal_ppl=active["35"]["ppl"]<=21,normal_kl=active["35"]["full"]<=.15,
             wins=all(t["wins"]>=595 for t in tests),holm=all(t["holm"]<.01 for t in tests)),
        dict(b1=gains[1]["speed"]>=2.4,b8=gains[8]["speed"]>=1.4,b32=gains[32]["speed"]>=1.25,
             mlp=mlp>=1.5,edp=gains[1]["edp"]>=5,paired=max(x["overhead"] for x in gains.values())<=1.5),
        dict(cycle=loop["ok"],tax=max(x["tax"] for x in gains.values())<=.1,
             local=max(v["max"] for v in local.values())<=5e-4,
             fusion=max(v["parity"] for v in local.values())<=1e-4,
             logits=max(max(v.values()) for v in logits.values())<=1e-3,xor=True,cool=drop>=15)
    ]
    return cond


def planted(d,active):
    hits = []
    def plant(name,obj,k,value,fn):
        old = obj[k]
        obj[k] = value
        try:
            fn(d)
        except RuntimeError as exc:
            hits.append([name,str(exc)])
        else:
            raise RuntimeError("escaped fault "+name)
        finally:
            obj[k] = old
    for key,invalid in (("allocated_exit",1),("post_exit_mib",50),("worker_seconds",361),("rc",1),
                        ("peak_mib",8192),("warm",[])):
        plant(key,d,key,invalid,cleanup)
    plant("compute capability",d,"sm",80,provenance)
    plant("revision",d["corpus"],"model","changed",corpus)
    plant("calibrate on test",d["calibration"],"split","test",corpus)
    plant("protection",d["calibration"],"protected",[0,27],corpus)
    for split in ("train","test"):
        plant(split+" drift",d["corpus"][split]["tokens"],4,-1,corpus)
    mat = d["matrices"][0]
    plant("missing layer",d,"matrices",d["matrices"][:-7],packing)
    plant("projection order",mat,"l",1,packing)
    plant("bad nibble",mat["w4"]["codes"],0,15,packing)
    plant("scale count",mat["w4"],"scales",0,packing)
    plant("ternary round trip",mat["w2"],"roundtrip",0,packing)
    plant("damping",mat["w2"],"damp",0,packing)
    plant("missing feedback",mat["w2"],"feedback",0,packing)
    plant("threshold order",d["thresholds"][0]["25"],"tau",0,packing)
    plant("wrong quantile",d["thresholds"][1]["35"],"index",0,packing)
    plant("lost ternary",d,"quality",d["quality"][:1]+d["quality"][2:],quality)
    plant("self KL",d["quality"][0]["kl"],0,.1,quality)
    plant("wrong raw loss",d["quality"][1]["nll"],0,100.,quality)
    for key,value in (("seed",0),("kept",10),("tokens","bad"),("sha","0"*64)):
        plant("shuffle "+key,d["shuffle"][0],key,value,budget)
    plant("union overflow",d["unions"][0]["counts"],0,8961,budget)
    def test_draws(trace):
        draws(trace,active)
    plant("duplicate draw",d["null"][1],"draw",1,test_draws)
    plant("lost draw",d,"null",d["null"][:-1],test_draws)
    plant("temperature gradient",d["null"][0]["opt"][-1],-2,4.,test_draws)
    plant("curvature",d["null"][1]["opt"][0],-1,-1.,test_draws)
    plant("negative KL",d["null"][0]["kl"],0,-1.,test_draws)
    plant("XOR",d["xor"][0]["fp32"],0,10.,numeric)
    plant("LUT",d["xor"][2]["masks"][0],0,8,numeric)
    plant("unit norm",d["xor"][0]["features"][0],1,12.,numeric)
    plant("local truncation",d["local"][0],"errors",[],numeric)
    plant("fusion coverage",d["local"][0],"parity",[],numeric)
    plant("logit length",d["logits"][0],"free",[],numeric)
    for bit in (8,64,128):
        plant("NVML "+hex(bit),d["samples"][1],"throttle",bit,sensors)
    plant("Xid",d["samples"][1],"events",8,sensors)
    plant("diode",d["samples"][2],"gpu_c",80,sensors)
    plant("posterior",d["samples"][3]["state"],"upper",-1,sensors)
    plant("dispatch word",d["samples"][4],"word",0,sensors)
    plant("reverse load",d,"load",d["load"][::-1],cycle)
    plant("wrong regime",d["dispatch"],"8",35,timing)
    pair = next(w["rows"][0] for w in d["windows"] if "fixed" in w["names"])
    plant("pair order",pair[0],0,"fixed",timing)
    plant("epoch crossing",pair[1],3,pair[1][3]+50000000,timing)
    plant("word mismatch",pair[1],1,0,timing)
    plant("read duration",pair[0],4,-1,timing)
    check(len(hits)>=30,"fault count")
    return hits


def replay():
    check(sys.flags.isolated and sys.dont_write_bytecode and os.getenv("CUDA_VISIBLE_DEVICES")=="","isolation")
    check(TRACE.with_suffix(".sha256").read_text()==f"{sha(TRACE)}  {TRACE.name}\n","trace hash")
    d = json.loads(TRACE.read_bytes())
    for fn in (provenance,cleanup,corpus,packing,sensors):
        fn(d)
    check(d["sensors"]["watch"]==d["sensors"]["supported"]&11 and d["sensors"]["watch"]&8,"Xid watch")
    active = quality(d)
    tests = draws(d,active)
    unions = budget(d)
    local,logits = numeric(d)
    loop = cycle(d)
    stats,gains,mlp,drop = timing(d)
    cond = judge(active,tests,local,logits,loop,gains,mlp,drop)
    hits = planted(d,active)
    cond.append(dict(hardware=True,semantic_faults=len(hits)>=30))
    verdicts = ["PASS" if all(r.values()) else "FAIL" for r in cond]
    print(json.dumps(dict(trace=sha(TRACE),active=active,tests=tests,unions=unions,local=local,logits=logits,
                          cycle=loop,stats=stats,gains=gains,mlp=mlp,drop=drop,checks=cond,verdicts=verdicts,
                          faults=hits),sort_keys=True,allow_nan=False))


if __name__=="__main__":
    if sys.argv[1:]==["--null-replay"]:
        import time
        t0 = time.perf_counter()
        check(os.getenv("CUDA_VISIBLE_DEVICES")=="","CPU only")
        src = json.loads(TRACE.read_bytes())
        budget(src)
        tests = draws(src,quality(src))
        print(json.dumps(dict(seconds=time.perf_counter()-t0,tests=tests)))
    else:
        replay()
