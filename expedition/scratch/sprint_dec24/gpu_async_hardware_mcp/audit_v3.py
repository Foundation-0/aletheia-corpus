"""Stdlib-only reconstruction from measured losses, device checks and step traces."""
import ast
import hashlib
import json
import math
import random
from statistics import fmean
from pathlib import Path
from telemetry_v3 import Controller, REGIMES, PERIOD, shuffle_key

ROOT = Path(__file__).resolve().parent
BATCH = (1,8,32)
ARMS = ("Dense","Full","Fixed","MCP","Null")


def require(cond,msg):
    if not cond:
        raise RuntimeError(msg)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def sources(d):
    for f,h in d["sources"].items():
        require(sha(ROOT/f)==h,"source "+f)
    for p in ROOT.glob("*v3.py"):
        require(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(p.read_bytes()))),"bare assertion")


def safe(d):
    require(d["rc"]==0 and d["allocated_exit"]==0 and d["post_exit_mib"]<50,"cleanup")
    require(d["peak_mib"]<4096 and d["worker_seconds"]<420,"resources")
    require(d["warm"][1]-d["warm"][0]>=2e9,"warmup")


def sensor(d):
    samples = d["samples"]
    ctrl = Controller()
    changes = []
    paused = False
    for i,s in enumerate(samples):
        action,state = ctrl.update(s)
        require(s["seq"]==i and s["state"]==state,"SEIG posterior")
        require(list(action)==s["action"],"Schmitt state")
        j = (i//4-1)*4+(i+1)%4 if i>=4 else 0
        key = shuffle_key(samples[j])
        paused = s["gpu_c"]>=78 or (paused and s["gpu_c"]>75)
        require(s["paused"]==paused and s["shuffled_seq"]==j and s["shuffled_key"]==key,"sensor mux")
        require(s["word"]==(i<<8)|((key+1)<<1)|REGIMES.index(action),"sensor word")
        require(s["ns"]<=s["power_ns"]<=s["published"] and s["power_w"]>0,"sample")
        if i:
            require(s["ns"]>samples[i-1]["ns"],"clock")
            if s["action"]!=samples[i-1]["action"]:
                changes.append(i)
    return changes


def deadband():
    c = Controller()
    powers = [40]*32+[80]*32+[74.39,74.41]*50+[40]*32
    decisions = [c.update(dict(gpu_c=55,cpu_c=60,pkg_w=20,vram_mib=500,
                               power_w=w,throttle=0))[0] for w in powers]
    require(sum(a!=b for a,b in zip(decisions,decisions[1:]))==2 and
            all(a==(10,4) for a in decisions[64:164]),"deadband")


def check_corpus(c):
    tr,te = c["train"],c["test"]
    require((tr["split"],te["split"])==("train","test") and tr["blob"]!=te["blob"],"split")
    require(len(tr["tokens"])==2049 and len(te["tokens"])==1025,"token count")
    def seqs(a):
        return {tuple(a[i:i+256]) for i in range(len(a)-255)}
    require(seqs(tr["tokens"]).isdisjoint(seqs(te["tokens"])),"overlap")
    require(len(c["layers"])==28,"layers")
    for layer in c["layers"]:
        require([row["shape"] for row in layer]==[[n,1536] for n in (1536,256,256,1536,8960,8960)]+[[1536,8960]],"scope")
        for op in layer:
            require(op["gamma"]>0 and len(op["g"])==64 and min(op["g"])>=0,"calibration")


def check_xor(d):
    require([(a["n"],a["pos"]) for a in d["xor"]]==[(n,p) for n in (4,8) for p in (4095,1000000)],"positions")
    for row in d["xor"]:
        n = row["n"]
        require(row["drift"]<1e-14 and row["correct"]==n*n,"rotation")
        for i in range(n*n):
            xor = i//n ^ i%n
            require(abs(row["scores"][i]-xor)<1e-12 and abs(row["fp32_scores"][i]-xor)<1e-4,"XOR")
            require(row["masks"][i]==d["routes"][xor],"mask")
            feat = row["features"][i]
            require(len(feat)==64 and abs(sum(t*t for t in feat)-1)<1e-12,"unit")
            for g in range(8):
                a,b = (i//n>>(g%(n.bit_length()-1)))&1,(i%n>>(g%(n.bit_length()-1)))&1
                z = int(a==b)
                raw = [z,1,z,z,1,z,b-a,b-a]
                require(all(abs(feat[8*g+j]-v*feat[8*g+1])<1e-13 for j,v in enumerate(raw)),"Hermitian")


def check_kernels(d):
    rng = random.Random(325)
    require(d["nulls"]==[[rng.sample(range(64),14) for _ in range(8)] for _ in range(64)],"random LUT")
    require(d["routes"]==[[(8*i+j)%64 for j in range(14)] for i in range(8)],"route LUT")
    for i,byte in enumerate(d["bytes"]):
        for q in range(4):
            v = ((byte>>(2*q))&3)-1
            require(v in (-1,0,1) and v==d["decoded"][q][i],"packing")
    require(len(d["checks"])==18,"chains")
    for c in d["checks"]:
        for key in ("local_l2","rel_l2"):
            require(len(c[key])==32 and all(0<=x<1 for x in c[key]),"invalid error")
        if c["tiles"]:
            require(max(c["local_l2"])<.001,"local kernel error")
    require({tuple(c[:3]) for c in d["real_checks"]}==
            {(b,r,i) for b in BATCH for r in (4,8,16) for i in range(196)} and
            len(d["real_checks"])==196*9 and all(0<=c[3]<.001 for c in d["real_checks"]),"real checks")


def group_check(g,policy,samples,i):
    arms = {"pair":["MCP","Null"],"switch":["Fixed","Cool"]}.get(policy,[policy])
    require([r[0] for r in g]==(arms[::-1] if i%2 else arms),"A/B order")
    word = g[0][5]
    s = samples[word>>8]
    require(s["word"]==word and not s["paused"],"paired snapshot")
    for arm,a,z,ev,read,w,idx,cmd in g:
        req = word&1 if policy=="pair" else int(arm=="Cool")
        table = (word>>1)&127 if arm=="Null" else 0
        require(w==word and idx==req and cmd==table*4+i%4,"pair budget/table")
        require(s["published"]<=a<z and 0<=read<z-a and ev>0,"wall")
    if len(g)==2:
        require(g[0][2]<=g[1][1] and g[-1][2]-s["ns"]<PERIOD
                and g[-1][2]<=samples[(word>>8)+1]["published"],"epoch")


def timing(d):
    samples = d["samples"]
    steps = {}
    require(len(d["windows"])==57,"window count")
    for w in d["windows"]:
        b,policy = w["b"],w["policy"]
        for i,g in enumerate(w["rows"]):
            group_check(g,policy,samples,i)
            for r in g:
                name = r[0] if policy!="switch" else "force"+r[0]
                steps.setdefault((b,name),[]).append(r)
                if name=="MCP":
                    steps.setdefault((b,"live"+str(r[6])),[]).append(r)
    perf = {}
    for (b,name),rows in steps.items():
        ns = sum(r[2]-r[1] for r in rows)
        wall = ns/len(rows)/1e6
        joules = sum((r[2]-r[1])*samples[r[5]>>8]["power_w"] for r in rows)/1e9/len(rows)
        perf.setdefault(str(b),{})[name] = dict(n=len(rows),ms=wall,ev=fmean(r[3] for r in rows),
            read_ns=fmean(r[4] for r in rows),tax=sum(r[4] for r in rows)/ns,cool=sum(r[6] for r in rows),
            watts=joules*1e3/wall,j=joules,edp=joules*wall/1e3)
    for p in perf.values():
        for arm,a in p.items():
            a["speed"] = p["Dense"]["ms"]/a["ms"]
            a["edp_gain"] = p["Dense"]["edp"]/a["edp"]
        require(p["MCP"]["cool"]==p["Null"]["cool"] and p["MCP"]["n"]==p["Null"]["n"],"matching")
    return perf


def quality(d):
    q = {}
    for row in d["quality"]:
        k,r,j = row["k"],row["r"],row["draw"]
        require(len(row["nll"])==len(row["kl"])==8 and min(row["kl"])>=-1e-5,"quality chunks")
        draws = q.setdefault(f"{k}/{r}",{})
        require(j not in draws,"draw identity")
        draws[j] = (math.exp(fmean(row["nll"])),fmean(row["kl"]))
    require(set(q)=={f"{k}/8" for k in range(1,65)}|{"14/16","10/4"},"frontier")
    results = {}
    for key,rows in q.items():
        n = 100 if key in ("14/8","10/4") else 1
        require(set(rows)==set(range(n+1)),"null count")
        run = results[key] = dict(n=n)
        for i,metric in enumerate(("ppl","kl")):
            active = rows[0][i]
            null = [rows[j][i] for j in range(1,n+1)]
            wins = sum(active<t for t in null)
            run[metric] = dict(active=active,null=fmean(null),first=null[0],lo=min(null),hi=max(null),
                              gain=1-active/fmean(null),wins=wins,p=(1+n-wins)/(n+1))
        a,b = sorted((run["ppl"],run["kl"]),key=lambda x:x["p"])
        a["holm"] = min(1.,2*a["p"])
        b["holm"] = max(a["holm"],b["p"])
    require(rows and abs(results["64/8"]["ppl"]["gain"])<1e-5,"full identity")
    return results


def real_times(d):
    require(len(d["real"])==15,"real timings")
    out = {}
    for row in d["real"]:
        require(len(row["dense"])==16 and min(row["dense"])>0,"dense timings")
        for k,times in row["runs"].items():
            require(len(times)==(8 if k in ("10/4","14/16","10/8","14/8","24/8","32/8","48/8","64/8")
                                 else 3) and min(times)>0,"timing coverage")
        if row["shape"] is None:
            require(row["layers"]==196 and len(row["runs"])==66,"real sweep")
            dense = fmean(row["dense"])/1e6
            out[str(row["b"])] = {k:dict(ms=fmean(v)/1e6,speed=dense*1e6/fmean(v),dense=dense)
                                  for k,v in row["runs"].items()}
    return out


def planted(d):
    # Mutate the in-memory data without consulting the hash, so a hash failure
    # cannot impersonate a successful semantic detector.
    detected = []
    def plant(name,obj,key,bad,check):
        old = obj[key]
        obj[key] = bad
        try:
            check()
        except RuntimeError:
            detected.append(name)
        else:
            raise RuntimeError("undetected "+name)
        finally:
            obj[key] = old
    c = d["corpus"]
    for key,bad in [("allocated_exit",1),("post_exit_mib",50),("peak_mib",4096),("warm",[0,1999999999])]:
        plant(key,d,key,bad,lambda:safe(d))
    plant("split leak",c["test"],"split","train",lambda:check_corpus(c))
    plant("token reuse",c["test"],"tokens",c["train"]["tokens"][:1025],lambda:check_corpus(c))
    plant("missing layer",c,"layers",c["layers"][:-1],lambda:check_corpus(c))
    plant("rotation",d["xor"][0],"drift",.1,lambda:check_xor(d))
    plant("XOR",d["xor"][0]["fp32_scores"],0,1,lambda:check_xor(d))
    plant("packing",d["decoded"][0],0,9,lambda:check_kernels(d))
    plant("kernel accuracy",d["checks"][1]["local_l2"],0,.001,lambda:check_kernels(d))
    plant("real kernel accuracy",d["real_checks"][0],3,.001,lambda:check_kernels(d))
    plant("null swap",d["nulls"],0,d["routes"],lambda:check_kernels(d))
    s = d["samples"]
    for bit in (8,64,128):
        plant("NVML "+hex(bit),s[1],"throttle",bit,lambda:sensor(d))
    plant("one-tick chatter",s[1],"action",[10,4] if s[1]["action"]==[14,8] else [14,8],lambda:sensor(d))
    plant("filter",s[0]["state"],"upper",99,lambda:sensor(d))
    g = d["windows"][0]["rows"][0]
    for name,key,bad in [("pair mismatch",6,1-g[1][6]),("null command",7,0),("epoch",2,g[0][1]+PERIOD)]:
        plant(name,g[1],key,bad,lambda:group_check(g,"pair",s,0))
    plant("duplicate draw",d["quality"][-1],"draw",0,lambda:quality(d))
    plant("KL sign",d["quality"][0]["kl"],0,-1,lambda:quality(d))
    plant("frontier gap",d,"real",d["real"][:-1],lambda:real_times(d))
    require(len(detected)>=12,"fault coverage")
    return detected


def reconstruct(d):
    sources(d)
    safe(d)
    deadband()
    changes = sensor(d)
    check_xor(d)
    check_kernels(d)
    check_corpus(d["corpus"])
    perf,q,real = timing(d),quality(d),real_times(d)
    normal,cool,full = (q[key] for key in ("14/8","10/4","64/8"))
    cycle = [i for i in changes if d["cycle_start"]<=i<d["cycle_end"]]
    chatter = [b for a,b in zip(changes,changes[1:]) if b-a==1]
    dense = math.exp(fmean(d["dense_nll"]))
    close = normal["ppl"]["active"]<=1.05*full["ppl"]["active"] or normal["kl"]["active"]<=.15
    quality_ok = (normal["ppl"]["gain"]>=.30 and normal["kl"]["gain"]>=.50 and close
                  and all(normal[m]["wins"]==100 and normal[m]["holm"]<.01 for m in ("ppl","kl")))
    speed_ok = all(p[a]["speed"]>=3 and p[a]["edp_gain"]>=4 and p[a]["tax"]<=.001
                   and p["MCP"]["ms"]<=1.05*p["Null"]["ms"] for p in perf.values() for a in ("Fixed","MCP"))
    switch_ok = (0<len(cycle)<=2 and not chatter and cool["ppl"]["gain"]>=.30
                 and cool["ppl"]["active"]<=1.1*normal["ppl"]["active"]
                 and all("live0" in p and "live1" in p and p["live1"]["ms"]<=.85*p["live0"]["ms"]
                         for p in perf.values()))
    chain = [v for c in d["checks"] if c["tiles"] for v in c["rel_l2"]]
    local = [v for c in d["checks"] if c["tiles"] for v in c["local_l2"]]
    cross = {}
    for name,baseline in [("full",full["ppl"]["active"]),("dense",dense)]:
        ok = [k for k in range(1,65) if q[f"{k}/8"]["ppl"]["active"]<1.05*baseline]
        cross[name] = dict(quality=ok,joint={b:[k for k in ok if p[f"{k}/8"]["speed"]>=3] for b,p in real.items()})
    return dict(perf=perf,q=q,real=real,changes=changes,cycle=cycle,chatter=chatter,cross=cross,
                dense=dense,local_max=max(local),chain_max=max(chain),chain_failed=sum(v>=.001 for v in chain),
                gates_1_to_3=["PASS" if a else "FAIL" for a in (quality_ok,speed_ok,switch_ok)],
                detected=planted(d))


def replay(path):
    h = sha(path)
    require(h==path.with_suffix(".sha256").read_text().split()[0],"receipt hash")
    out = reconstruct(json.loads(path.read_bytes()))
    out["sha256"] = h
    print(json.dumps(out,sort_keys=True,separators=(",",":"),allow_nan=False))
