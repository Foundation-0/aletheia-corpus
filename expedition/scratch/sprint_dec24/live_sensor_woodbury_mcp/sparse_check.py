"""Independent deployment check. Default offline. --collect runs real paired jobs."""
from hashlib import sha256
import json
from pathlib import Path
import random
import runpy
from statistics import fmean, median
import sys

ROOT = Path(__file__).resolve().parent
api = runpy.run_path(str(ROOT/"sensor_woodbury_mcp.py"))
require = api["require"]
OUT = ROOT/"sparse_trace.json"


def verified(path):
    raw = path.read_bytes()
    digest = sha256(raw).hexdigest()
    require(path.with_suffix(".sha256").read_text().strip()==digest+"  "+path.name,"trace digest")
    return json.loads(raw),digest


def collect(model,digest):
    p = runpy.run_path(str(ROOT/"probe_host_sensors.py"))
    resource = p["resource"]
    resource.setrlimit(resource.RLIMIT_AS,(1024**3,1024**3))
    lib = p["jit"]()
    nv,_,gpu = p["nvml"]()
    try:
        polls,_ = p["inventory"](gpu)
        polls.update(gpu)
        sample,now = p["sample"],p["now"]
        controller = api["policy"](model,"woodbury_mcp")
        rng = random.Random(4731)
        trials = []
        trace = dict(reference=digest,utc_ns=p["time"].time_ns(),raw_ns=now(),trials=trials)
        for _ in range(8):
            for tier in rng.sample(range(4),4):
                trial = dict(tier=tier, runs={})
                trials.append(trial)
                for method in rng.sample(["woodbury_mcp","static_blind"],2):
                    p["time"].sleep(.055)
                    p["cool"]()
                    active = method=="woodbury_mcp"
                    if active:
                        first = sample(p["energy"])
                    p["time"].sleep(.005)
                    p["cool"]()

                    class Lazy(dict):
                        # A first access is the only operation that triggers a read.
                        def __missing__(self,k):
                            if k=="pkg_W":
                                end = sample(p["energy"])
                                x = [first[0],first[1]+end[1],[first,end]]
                            elif k in ("chase","touch"):
                                x = sample(lambda:getattr(lib,k)(tier))
                            elif k=="scan":
                                x = sample(lib.scan)
                            else:
                                x = sample(polls[k])
                            self[k] = x
                            return x

                    obs = Lazy()
                    begin = now()
                    decision = controller({"obs":obs}) if active else None
                    action = decision["action"] if active else 0
                    task = p["workload"](lib,tier,action)
                    last = now()
                    trial["runs"][method] = dict(begin=begin, end=last, obs=obs, live=decision, task=task)
        trace["exit_vram"] = sample(gpu["vram"])
        trace["peak_kib"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    finally:
        nv.nvmlShutdown()
    data = (json.dumps(trace,allow_nan=False,separators=(",",":"))+"\n").encode()
    OUT.write_bytes(data)
    OUT.with_suffix(".sha256").write_text(sha256(data).hexdigest()+"  "+OUT.name+"\n")


def replay(model,digest):
    trace,checksum = verified(OUT)
    require(trace["reference"]==digest and len(trace["trials"])==32,"wrong reference")
    require(trace["exit_vram"][2][0]<50*2**20 and trace["peak_kib"]<2**21,"resources")
    controller = api["policy"](model,"woodbury_mcp")
    totals = {"woodbury_mcp":[],"static_blind":[]}
    costs, tiers, ranks, checks = [],0,[],[]
    for trial in trace["trials"]:
        require(set(trial["runs"])==set(totals),"missing pair")
        for method,r in trial["runs"].items():
            obs = r["obs"]
            task = r["task"]
            require(r["begin"]<=task["t"]<task["t"]+task["ns"]<=r["end"],"wall interval")
            extra = 0
            if method=="woodbury_mcp":
                d = controller(r)
                require(d==r["live"] and list(obs)==d["polls"],"decision/polls")
                extra = obs["pkg_W"][2][0][1]
                costs.append(sum(v[1] for v in obs.values())/1e3)
                ranks.append(d["active_rank_r"])
                tiers += d["cache_tier"]==api["TIERS"][trial["tier"]]
            else:
                require(not obs and r["live"] is None,"blind read sensors")
            totals[method].append((r["end"]-r["begin"]+extra)/1e6)
        checks = [x for r in trial["runs"].values() for x in r["task"]["check"]]
        require(len(set(checks))==1,"different outputs")
    delta = [x-y for x,y in zip(totals["woodbury_mcp"],totals["static_blind"])]
    print(json.dumps(dict(sha256=checksum,mean_wall_ms={k:fmean(x) for k,x in totals.items()},
                          adaptive_wins=sum(x<0 for x in delta),median_delta_ms=median(delta),
                          mean_poll_us=fmean(costs),tier_hits=tiers,rank_sequence=ranks,
                          peak_kib=trace["peak_kib"],exit_mib=trace["exit_vram"][2][0]/2**20),
                     indent=2,sort_keys=True))


if __name__=="__main__":
    primary,digest = verified(ROOT/"host_sensor_trace.json")
    model = api["fit"](primary)
    if sys.argv[1:]==["--collect"]:
        collect(model,digest)
    replay(model,digest)
