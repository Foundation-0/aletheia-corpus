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
from live_v4 import TRACE,SOURCES,sha
from telemetry_v3 import Controller,PERIOD,shuffle_key
BATCH = (1,8,32)
PCTS = (15,20,25,35,50,70,100)
LOCK = (35,25)


def check(ok,msg):
    if not ok:
        raise RuntimeError(msg)


def provenance(d):
    check(d["schema"]==4 and d["sm"]==86 and "3080" in d["device"],"device")
    check(d["sources"]=={p:sha(ROOT/p) for p in SOURCES},"sources")
    for f in [ROOT/p for p in SOURCES if p.endswith(".py")]+[Path(__file__)]:
        check(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(f.read_bytes()))),"syntax")
    check(sha(ROOT/"replay_v3.json")=="96cc13286438ce7c718e2e8e076c789c571d73b3913779906e083a7ec6fc1cb5","V3 anchor")


def cleanup(d):
    check(d["allocated_exit"]==d["rc"]==0 and 0<=d["post_exit_mib"]<50,"exit")
    check(0<d["peak_mib"]<=d["reserved_mib"]<4096 and d["worker_seconds"]<420,"peak")
    check(len(d["warm"])==6 and all(z-a>=2e9 for a,z in d["warm"]),"preheat")


def corpus(d):
    c = d["corpus"]
    check(c["model"]=="8faed761d45a263340a0528343f099c05c9a4323","revision")
    check(d["calibration"]==dict(split="train",inputs=2048,clip=[1.,.975,.95,.925,.9,.875,.85,.825,.8],
                                ternary="had128-diag"),"calibration")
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
        check(all(len(h)==64 for h in [q["scale"],q["packed"],m["w2"]["packed"],m["w2"]["diag"]]),"hashes")


def optimum(row):
    path = row["opt"]
    check(path[0][0]==1 and max(abs(x-y) for x,y in zip(path[0][1:5],row["nll"]))<2e-5,"raw temperature")
    for step in path:
        check(len(step)==7 and all(map(math.isfinite,step)) and step[0]>=0 and step[-1]>=-1e-5,"moments")
    ordered = sorted(path)
    for a,b in zip(ordered,ordered[1:]):
        u = fmean(b[1:5])-fmean(a[1:5])
        dx = b[0]-a[0]
        check(a[-2]*dx-2e-5<=u<=b[-2]*dx+2e-5,"convexity")
    b,*loss,g,h = path[-1]
    check((abs(g)<2e-6 or (b==0 and g>=0)) and fmean(loss)<=fmean(row["nll"])+2e-5,"optimum")
    return math.exp(fmean(loss)),1/b if b else None


def quality(d):
    results = {}
    expected = {("dense",100,0),("w2",100,0)}
    expected.update(("w2",p,j) for p in LOCK for j in (0,1))
    expected.update(("w4",p,j) for p in PCTS for j in range(101 if p in LOCK else 1 if p==100 else 2))
    for r in d["quality"]:
        p,j = r["p"],r["draw"]
        key = r["arm"],p,j
        check(key in expected and key not in results,"draw identity")
        check(r["seed"]==(325400000+100*j if j else None) and r["k"]==p*8960//100,"shuffled draw")
        for field in ("nll","kl","kl_full"):
            a = r[field]
            check(len(a)==(0 if field=="kl_full" and (j or r["arm"]!="w4") else 4)
                  and all(math.isfinite(v) and v>=-1e-5 for v in a),"loss")
        scaled,t = optimum(r)
        results[key] = dict(ppl=math.exp(fmean(r["nll"])),kl=fmean(r["kl"]),
                            kf=fmean(r["kl_full"]) if r["kl_full"] else None,scaled=scaled,t=t)
    check(results.keys()==expected,"missing draw")
    dense,full = results["dense",100,0],results["w4",100,0]
    check(abs(dense["kl"])<1e-6 and abs(full["kf"])<1e-6,"reference")
    arms = {}
    tests = []
    for arm in ("w4","w2"):
        for p in (PCTS if arm=="w4" else (25,35,100)):
            active = results[arm,p,0]
            null = [v for (a,k,j),v in results.items() if a==arm and k==p and j]
            entry = arms[f"{arm}-{p}"] = dict(active=active,n=len(null))
            if not null:
                continue
            for metric in ("ppl","kl","scaled","t"):
                xs = [x[metric] for x in null]
                wins = sum(active[metric]<v for v in xs)
                info = entry[metric] = dict(mean=fmean(xs),lo=min(xs),hi=max(xs),first=xs[0],wins=wins,
                                            gain=1-active[metric]/fmean(xs),worst=1-active[metric]/min(xs))
                if len(xs)==100 and metric!="t":
                    info["p"] = (101-wins)/101
                    tests.append(info)
    highest = 0.
    for i,test in enumerate(sorted(tests,key=lambda v:v["p"])):
        highest = max(highest,min(1.,(len(tests)-i)*test["p"]))
        test["holm"] = highest
    return dict(dense=dense,arms=arms)


def antinull(q):
    for p in LOCK:
        entry = q["arms"][f"w4-{p}"]
        check(entry["ppl"]["wins"]==entry["kl"]["wins"]==100,"null swap")
        check(entry["scaled"]["wins"]==100,"T* inversion")


def cycle(d):
    samples = d["samples"]
    a,r,s,z = d["cycle"]
    check(0<a<r<s<z<=len(samples) and r-a>=5 and s-r>=30 and z-s>=35,"cycle scope")
    edges = [i for i in range(a+1,z) if samples[i]["action"]!=samples[i-1]["action"]]
    chatter = sum(j-i==1 for i,j in zip(edges,edges[1:]))
    pure = []
    cool = False
    for i in range(a,z):
        upper = samples[i]["state"]["upper"]
        decision = upper>=.98 or (cool and upper>.92)
        if decision!=cool:
            pure.append(i)
        cool = decision
    check(samples[r-1]["ns"]<=d["load"][0]<=samples[r]["ns"] and
          samples[s-1]["ns"]<=d["load"][1]<=samples[s]["ns"],"stress bounds")
    for w,key,t,u in d["stress_steps"]:
        check(d["load"][0]<=t<u<=d["load"][1] and samples[w>>8]["word"]==w
              and key==("Cool" if w&1 else "Normal"),"stress dispatch")
    check(len(d["stress_steps"])>0 and d["load"][1]-d["load"][0]>=2.5e9,"ramp")
    return dict(edges=edges,pure=pure,chatter=chatter,initial=samples[a]["action"],final=samples[z-1]["action"],
                cool=sum(w&1 for w,*_ in d["stress_steps"]),steps=len(d["stress_steps"]))


def sensors(d):
    ctrl = Controller()
    paused = False
    for i,v in enumerate(d["samples"]):
        check(v["throttle"]&0xc8==0 and 0<=v["vram_mib"]<4096,"NVML")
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
    for r in d["local"]:
        b = r["b"]
        check(r["parity"]==[0,0,0] and len(r["errors"])==6,"fusion")
        check([(v["p"],v["null"]) for v in r["down"]]==[(100,False),(35,False),(35,True),(25,False),(25,True)],"down coverage")
        for v in r["down"]:
            expected = v["union"] if b>1 and v["p"]!=100 else v["p"]*8960//100
            check(0<v["union"]<=v["executed"]==expected<=8960,"executed union")
        errs = r["errors"]+[v["error"] for v in r["down"]]
        check(all(0<=x<1 for x in errs),"local range")
        local[b] = max(local.get(b,0),max(errs))
    chains = {}
    check([(v["b"],v["p"]) for v in d["chains"]]==[(b,p) for b in BATCH for p in (0,100,35,25)],"chains")
    for c in d["chains"]:
        check(len(c["local"])==len(c["errors"])==28 and all(0<=x<10 for x in c["local"]+c["errors"]),"chain length")
        rms = math.sqrt(fmean(x*x for x in c["local"]))
        chains[f'{c["b"]}-{c["p"]}'] = dict(rms=rms,bound=1.25*math.sqrt(28)*rms,
                final=c["errors"][-1],peak=max(c["errors"]),local=max(c["local"]))
    unions = {}
    check(len(d["unions"])==168,"union layers")
    for p in LOCK:
        for b in BATCH:
            rows = [r for r in d["unions"] if (r["b"],r["p"])==(b,p)]
            check([r["l"] for r in rows]==list(range(28)) and all(len(r["counts"])==1024//b for r in rows),"union tokens")
            u = [x/8960 for r in rows for x in r["counts"]]
            check(0<min(u)<=max(u)<=min(1.,p*b/100),"union budget")
            unions[f"{b}-{p}"] = dict(mean=fmean(u),lo=min(u),hi=max(u))
    return dict(local=local,chains=chains,unions=unions)


def timing(d):
    samples = d["samples"]
    pairs = dict(Normal="Null35",Cool="Null25",Adaptive="NullAdaptive",Down35="Down25",Core35="Core25")
    groups = {}
    expected = {(b,k) for b in BATCH for k in ("Dense","Full","Normal","Cool","Adaptive","DownFull","Down35","CoreFull","Core35")}
    for w in d["windows"]:
        b,policy = w["b"],w["policy"]
        check((b,policy) in expected and w["rows"],"window")
        expected.remove((b,policy))
        names = [policy,pairs[policy]] if policy in pairs else [policy]
        for i,group in enumerate(w["rows"]):
            check([r[0] for r in group]==(names[::-1] if i%2 else names),"A/B order")
            word = group[0][2]
            idx = word>>8
            s = samples[idx]
            check(word==s["word"] and not s["paused"],"snapshot")
            if len(group)>1:
                check(group[0][4]<=group[1][3] and group[1][4]-s["ns"]<PERIOD and
                      group[1][4]<=samples[idx+1]["published"],"epoch")
            for row in group:
                name,key,snap,a,z,read,ev = row
                graph = {"Adaptive":("Cool" if word&1 else "Normal"),
                         "NullAdaptive":("Null25" if word&1 else "Null35")}.get(name,name)
                check(word==snap and key==graph,"equal budget")
                check(w["start"]<=a<z<=w["end"] and s["published"]<=a and 0<=read<z-a and ev>0,"wall")
                groups.setdefault((b,name),[]).append(row)
    check(not expected,"missing window")
    perf = {}
    for (b,name),rows in groups.items():
        ns = sum(r[4]-r[3] for r in rows)
        wall = ns/len(rows)/1e6
        energy = fmean((r[4]-r[3])*samples[r[2]>>8]["power_w"]/1e9 for r in rows)
        perf.setdefault(b,{})[name] = dict(n=len(rows),ms=wall,event=fmean(r[6] for r in rows),
               joules=energy,watts=energy*1000/wall,edp=energy*wall/1000,
               tax=sum(r[5] for r in rows)/ns,cool=sum(r[1] in ("Cool","Null25") for r in rows))
    for p in perf.values():
        for name,stats in p.items():
            stats.update(speed=p["Dense"]["ms"]/stats["ms"],edp_gain=p["Dense"]["edp"]/stats["edp"])
            if name in pairs:
                stats["over"] = stats["ms"]/p[pairs[name]]["ms"]-1
    return perf


def judge(q,n,p,c):
    normal,cool = (q["arms"][f"w4-{k}"] for k in LOCK)
    full = q["arms"]["w4-100"]["active"]
    base = full["ppl"]<=min(18.4,1.2*q["dense"]["ppl"])
    budget = normal["active"]["ppl"]<=1.1*full["ppl"] or normal["active"]["kf"]<=.25
    raw = all(x["ppl"]["worst"]>=.90 and x["kl"]["worst"]>=.80 and
              all(x[m]["wins"]==100 and x[m]["p"]<.01 for m in ("ppl","kl","scaled")) for x in (normal,cool))
    adj = all(x[m]["holm"]<.01 for x in (normal,cool) for m in ("ppl","kl","scaled"))
    g1 = dict(base=base,normal=budget,raw=raw,holm=adj)
    g2 = dict(speed=all(p[b]["Normal"]["speed"]>=(3 if b==1 else 2.5) for b in BATCH),
              edp=all(p[b]["Normal"]["edp_gain"]>=4 for b in BATCH),
              down=p[1]["DownFull"]["ms"]>=1.5*p[1]["Down35"]["ms"],
              overhead=all(p[b][a]["over"]<=.05 for a in ("Normal","Cool","Adaptive") for b in BATCH),
              tax=all(p[b][a]["tax"]<=.001 for a in ("Normal","Cool","Adaptive") for b in BATCH))
    chains = n["chains"]
    g3 = dict(cycle=len(c["edges"])==2 and c["initial"]==c["final"]==35 and 0<c["cool"]<c["steps"],
              chatter=c["chatter"]==0,
              drop=all(p[b]["Down25"]["ms"]<=.85*p[b]["Down35"]["ms"] for b in BATCH),
              cool=cool["active"]["ppl"]<=1.2*normal["active"]["ppl"] and cool["ppl"]["worst"]>=.90,
              local=max(n["local"].values())<5e-4,
              chain=all(v["final"]<chains[k.split("-")[0]+"-0"]["final"] and v["final"]<=v["bound"]
                        for k,v in chains.items() if not k.endswith("-0")))
    return [g1,g2,g3]


def planted(d):
    detected = []
    def plant(label,obj,key,value,fn):
        old = obj[key]
        obj[key] = value
        try:
            fn(d)
        except RuntimeError:
            detected.append(label)
        else:
            raise RuntimeError("undetected "+label)
        finally:
            obj[key] = old
    plant("exit allocation",d,"allocated_exit",1,cleanup)
    plant("post exit",d,"post_exit_mib",50,cleanup)
    plant("peak",d,"peak_mib",4096,cleanup)
    plant("warmup",d["warm"],0,[0,1999999999],cleanup)
    plant("revision",d["corpus"],"model","other",corpus)
    plant("test calibration",d["calibration"],"split","test",corpus)
    plant("train leakage",d["corpus"]["test"],"tokens",d["corpus"]["train"]["tokens"][:1025],corpus)
    plant("test mismatch",d["corpus"]["test"]["tokens"],991,-1,corpus)
    m = d["matrices"][73]
    plant("scope",m,"shape",[128,128],packing)
    plant("bad W4 nibble",m["w4"]["bytes"],0,m["w4"]["bytes"][0]^1,packing)
    plant("W2 count",m["w2"],"roundtrip",0,packing)
    plant("QKV parity",d["local"][0]["parity"],0,1,numeric)
    plant("gate-up parity",d["local"][58]["parity"],2,1,numeric)
    plant("union overflow",d["unions"][1]["counts"],3,8961,numeric)
    plant("XOR",d["xor"][2]["fp32"],0,1.,numeric)
    plant("chain truncated",d["chains"][2],"errors",[],numeric)
    plant("bad draw",d["quality"][-1],"draw",101,quality)
    plant("null seed",d["quality"][-1],"seed",123,quality)
    plant("matched budget",d["quality"][-1],"k",3136,quality)
    plant("temperature slope",d["quality"][0]["opt"][-1],-2,.1,quality)
    # Swap measured losses between active and null while preserving their labels and seeds.
    a,r = [next(v for v in d["quality"] if (v["arm"],v["p"],v["draw"])==("w4",35,j)) for j in (0,1)]
    def dominance(trace):
        antinull(quality(trace))
    idx = d["quality"].index(a)
    plant("shuffled null swap",d["quality"],idx,dict(a,nll=r["nll"],kl=r["kl"],opt=r["opt"]),dominance)
    # A valid convex temperature curve whose minimum reverses the raw ranking.
    i = d["quality"].index(r)
    y = fmean(r["nll"])
    alt = [[1.,*r["nll"],2*(y-2)/.8,2*(y-2)/.64],[.2,2.,2.,2.,2.,0.,2*(y-2)/.64]]
    inverted = dict(r,opt=alt)
    check(optimum(inverted)[0]<optimum(a)[0],"invalid inversion control")
    plant("T* inversion",d["quality"],i,inverted,dominance)
    for bit in (8,64,128):
        plant(f"NVML {bit:#x}",d["samples"][10],"throttle",bit,sensors)
    plant("posterior",d["samples"][1],"state",{},sensors)
    def no_chatter(trace):
        check(cycle(trace)["chatter"]==0,"one tick")
    a = d["cycle"][0]+2
    plant("one-tick chatter",d["samples"][a],"action",60-d["samples"][a]["action"],no_chatter)
    plant("stress inversion",d["stress_steps"][0],1,"bad",cycle)
    group = next(w["rows"][0] for w in d["windows"] if w["policy"]=="Normal")
    plant("pair budget",group[1],1,"Null25",timing)
    plant("pair order",group[0],0,"Null35",timing)
    plant("epoch straddle",group[1],4,group[0][3]+PERIOD,timing)
    plant("word drift",group[1],2,group[0][2]+256,timing)
    plant("read tax",group[0],5,10**10,timing)
    check(len(detected)>=16,"too few faults")
    return detected


def replay():
    check(sys.flags.isolated and sys.dont_write_bytecode and os.environ.get("CUDA_VISIBLE_DEVICES")==""
          and os.environ.get("HF_HUB_OFFLINE")=="1","isolated CPU replay only")
    h = sha(TRACE)
    check(TRACE.with_suffix(".sha256").read_text().strip()==f"{h}  {TRACE.name}","seal")
    d = json.loads(TRACE.read_bytes())
    for fn in (provenance,cleanup,corpus,packing,sensors):
        fn(d)
    q,n,c,p = quality(d),numeric(d),cycle(d),timing(d)
    antinull(q)
    check(c["chatter"]==0,"one tick")
    faults = planted(d)
    check(len(c["pure"])==2 and c["pure"][1]-c["pure"][0]>1,"Schmitt replay")
    checks = judge(q,n,p,c)
    verdicts = ["PASS" if all(g.values()) else "FAIL" for g in checks]
    if checks[0]==dict(base=True,normal=True,raw=True,holm=False):
        verdicts[0] = "PARTIAL"
    return dict(sha256=h,quality=q,numeric=n,cycle=c,timing=p,tests=checks,verdicts=verdicts,faults=faults,
                nvml_peak=max(v["vram_mib"] for v in d["samples"]))


if __name__=="__main__":
    print(json.dumps(replay(),sort_keys=True,allow_nan=False,separators=(",",":")))
