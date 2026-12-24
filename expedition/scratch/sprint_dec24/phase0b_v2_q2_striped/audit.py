"""Decision functions shared by the CPU verifier and Markdown receipt."""
from bisect import bisect_left,bisect_right
from collections import defaultdict
import json
import math
from pathlib import Path
from statistics import median

from logic import BATCHES, ISLANDS, ROOT, require, sha, compare

BODY = 28*(1536*(2048+1536+17920)+8960*1536)
HEAD = 151936*1536*2
NAMES = ("rms0","rms1","rotate","proj0","proj1","proj2","proj3","swi","attention","attnH")


def read(file):
    return json.loads((ROOT/file).read_bytes())


def health(d):
    require(d["allocated_exit"]==0,"exit")
    require(d["xids"]==d["nvml_xids"]==[],"Xid")
    require("error" not in d and 0<d["seconds"]<600,"worker")
    require(d["sms"]==48 and "3080" in d["device"],"device")
    samples = d["samples"]
    require(d["peaks"]==[max(t[i] for t in samples) for i in (1,2,3)],"peaks")
    require(d["slowdowns"]==sum(bool(t[-1]&0xc8) for t in samples),"slowdown count")
    require(all(b[0]>a[0] for a,b in zip(samples,samples[1:])),"sample clock")
    for path,h in d["sources"].items():
        require(sha(Path(path))==h,"source")


def quality(q):
    data,pairs = {},[]
    for k in ISLANDS:
        for corpus in ("wiki","c4"):
            for arm in ("q2","t1"):
                name = arm+str(k)
                row = q["quality"][name][corpus]
                values = row["nll"]
                require(len(values)==600 and all(0<x<100 for x in values),"chunks")
                require(math.exp(math.fsum(values)/600)==row["ppl"],"PPL")
                data[name+corpus] = row
            pairs.append(("t1"+str(k)+corpus,"q2"+str(k)+corpus))
    tests = compare(data,pairs)
    rows = {}
    for a,b in pairs:
        x,y = data[b]["ppl"],data[a]["ppl"]
        rows[a[2:]] = dict(fixed=x,t1=y,delta=y-x,**tests[a+"/"+b])
    return rows


def numeric(s,probe):
    require(s["probe"]==probe and probe["lanes"]==4096 and probe["max_error"]==0,"lanes")
    expect = {(b,l,name) for b in BATCHES for l in range(28) for name in NAMES}
    require(len(s["parity"])==len(expect) and
            {(b,l,name) for b,l,name,_ in s["parity"]}==expect,"coverage")
    require(all(0<=r[-1]<1e-3 for r in s["parity"]),"rel-L2")
    return {name:max(x for b,l,n,x in s["parity"] if name==n) for name in NAMES}


def schedule():
    for b in BATCHES:
        for scope in ("projection","e2e"):
            names = ("w4","q2","g3")
            for i in range(3):
                for arm in names[i:]+names[:i]:
                    yield scope,b,i,arm
    for k in ISLANDS:
        for i in range(4):
            for arm in (("q2","t1") if i%2==0 else ("t1","q2")):
                yield "tax"+str(k),1,i,arm


def window(w,times,samples):
    a,z,n = w["start"],w["stop"],w["replays"]
    require(n>0 and n%4==0 and a<z,"replays")
    require(w["mj1"]>w["mj0"]>0,"counter")
    lo,hi = bisect_left(times,a),bisect_right(times,z)
    require(0<lo<hi<len(times),"NVML coverage")
    require(all(not t[-1]&0xc8 and t[1]<78 for t in samples[lo:hi]),"throttle")
    return (z-a)*1e-6/n,(w["mj1"]-w["mj0"])*.001/n


def timing(s):
    raw = defaultdict(list)
    samples = s["samples"]
    times = [r[0] for r in samples]
    rows = s["windows"]
    require([(w["scope"],w["b"],w["round"],w["arm"]) for w in rows]==list(schedule()),"rotation")
    end = 0
    for w in rows:
        warm = w["warm"]
        require(end<warm["start"]<warm["stop"]<=w["start"],"order")
        require(w["stop"]-w["start"]>=10**9 and warm["stop"]-warm["start"]>=4*10**8,"duration")
        window(warm,times,samples)
        ms,j = window(w,times,samples)
        require(5<j*1000/ms<150,"board W")
        end = w["stop"]
        raw[w["scope"],w["b"],w["arm"]].append((ms,j))
    out = {}
    for (scope,b,arm),values in raw.items():
        ms,j = map(median,zip(*values))
        row = dict(ms=ms,tok_s=1000*b/ms,j_tok=j/b,tok_j=b/j)
        if not scope.startswith("tax"):
            size = BODY*(33 if arm=="w4" else 17)//64
            if scope=="e2e":
                size += HEAD
            row["GB_s"] = size/(1e6*ms)
        out.setdefault(scope+str(b),{})[arm] = row
    return out


def speed_pass(speed,energy):
    return speed>=1.35 and energy>=1.25


def quality_pass(row):
    return row["delta"]<0 and row["wins"]>row["losses"] and row["holm"]<.01


def summarize(q,s,probe):
    for d in (q,s):
        health(d)
    require(q["model"]==s["model"]=="a961db72e75d52b18e6b0c9d379e51a26973b233385e0e127fdda7d648aec796","model")
    require(q["bank"]==s["bank"]==sha(ROOT/"banks.pt"),"checkpoint")
    require(q["reference"]==sha(ROOT/"reference.json"),"reference")
    ref = read("reference.json")
    require(len(q["matrices"])==196 and [x[:2] for x in q["matrices"]]==ref["matrices"],"control hashes")
    require(len(set(q["data"]["indices"]))==600 and q["data"]["c4_tokens"]==ref["c4"],"C4")
    errors = numeric(s,probe)
    quality_rows = quality(q)
    records = timing(s)
    speed = {}
    for scope in ("projection","e2e"):
        for b in BATCHES:
            row = records[scope+str(b)]
            for arm in ("q2","g3"):
                x = row["w4"]["ms"]/row[arm]["ms"]
                y = row["w4"]["j_tok"]/row[arm]["j_tok"]
                speed[scope+str(b)+arm] = dict(x=x,y=y,passed=speed_pass(x,y))
    tax = {}
    for k in ISLANDS:
        row = records["tax"+str(k)+"1"]
        tax[str(k)] = row["t1"]["ms"]/row["q2"]["ms"]
    gates = dict(numeric=True,speed=all(speed[x+"1g3"]["passed"] for x in ("projection","e2e")),
                 quality=all(map(quality_pass,quality_rows.values())))
    return dict(timing=records,quality=quality_rows,ratios=speed,errors=errors,tax=tax,
                gates=gates,verdict="PASS" if all(gates.values()) else "KILL",
                inputs={name:sha(ROOT/name) for name in ("quality.json","speed.json","banks.pt")})
