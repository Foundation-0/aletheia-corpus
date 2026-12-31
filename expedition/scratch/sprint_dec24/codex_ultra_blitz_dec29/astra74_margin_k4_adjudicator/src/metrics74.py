"""Scoring and decisions are downstream of inference."""
import collections
from symcancel74 import DOC, OOD, SHORT, LENGTHS, ARMS, PRIMARY, NULL, need

GATES = {
    "KG-1": "Exact Q residual 0, >=60 mutants all killed by assigned checks, 3x R4, no prefix drift, no added weight bytes, zero trainable parameters, matching frozen fingerprints.",
    "KG-2": "Primary DOC >=60/72 full and >=70/72 isolated, <=2/72 decoys full and isolated, zero full and isolated order flips.",
    "KG-3": "Primary T1-T3 >=540/648, edit_stress >=175/216, OOD-58 >=324/360 and OOD-524288 >=68/72.",
    "KG-4": "Primary per-length maximum CUDA allocated bytes equal and <=3300 MiB across five OOD lengths, 524288 mean <150 ms, matched short scrambled <=2/648, real replayed NVML board telemetry, no OOM, zero allocated/reserved and post-worker GPU <50 MiB."
}


def row_for(case, result, orientation, log):
    base = case.row
    row = {k:base[k] for k in ("key","suite","length","seed","trial","hops","condition",
                               "query_ok","stream_sha","target","decoy")}
    row.update(arm=result["arm"],answer=result["answer"],hit=case.hit(result["answer"]),
               orientation=orientation,isolated=result["isolated"],
               ns=log.get("ns"), peak_bytes=log.get("peak_bytes"),
               pairs=len(result.get("contrasts",[])), selected=len(result.get("selected",[])),
               weak=len(result.get("fallback",[])))
    return row


def labels(r):
    group = [r["suite"]]
    if r["suite"] in SHORT:
        group.append("T1-T3")
        if r["condition"] == "edit_stress":
            group.append("edit_stress")
    if r["suite"] == OOD:
        group.append("OOD-" + r["length"])
    if r["orientation"] == "scrambled":
        return [NULL + "/" + g for g in group]
    if r["orientation"] == "reversed":
        return ["DOC-reversed"]
    return group


def summarize(rows):
    expected = {(a,o):n for a in ARMS for o,n in (("original",1080),("reversed",72),("scrambled",1080))}
    need(collections.Counter((r["arm"],r["orientation"]) for r in rows)==expected,"arm completeness")
    indexed = {(r["arm"],r["orientation"],r["key"]):r for r in rows}
    need(len(indexed)==len(rows),"unique output")
    groups = collections.defaultdict(collections.Counter)
    docs = {}
    for row in rows:
        for g in labels(row):
            groups[row["arm"]+"/"+g].update(correct=row["hit"], n=1, pairs=row["pairs"],
                                               selected=row["selected"],weak=row["weak"])
    for arm in ARMS:
        pairs = collections.defaultdict(list)
        stats = collections.Counter(dict(correct=0,isolated_correct=0,isolated_decoy=0,
                                         end_to_end_decoy=0,correct_flips=0,isolated_flips=0,
                                         order_flips=0,isolated_order_flips=0))
        for row in rows:
            if row["suite"] == DOC and row["arm"] == arm and row["orientation"] == "original":
                rev = indexed[arm,"reversed",row["key"]]
                pairs[row["seed"],int(row["trial"])//2].append(row)
                stats.update(correct=row["hit"],isolated_correct=int(row["isolated"]==row["target"]),
                             isolated_decoy=int(row["isolated"]==row["decoy"]),
                             end_to_end_decoy=int(row["answer"]==row["decoy"]),
                             order_flips=int(row["answer"]!=rev["answer"]),
                             isolated_order_flips=int(row["isolated"]!=rev["isolated"]))
        need(len(pairs)==36,"pair population")
        for a,b in pairs.values():
            need(a["target"]==b["decoy"] and b["target"]==a["decoy"] and
                 a["target"]!=b["target"],"frame swap")
            stats["correct_flips"] += int(a["hit"] and b["hit"])
            stats["isolated_flips"] += int(all(r["isolated"]==r["target"] for r in (a,b)))
        docs[arm] = stats
        for label,n in (("T1-T3",648),("edit_stress",216),(DOC,72),(OOD,360)):
            for prefix in ("",NULL+"/"):
                need(groups[arm+"/"+prefix+label]["n"]==n, "suite coverage")
    peaks,times = {},{}
    for n in LENGTHS:
        data = [r for r in rows if r["suite"]==OOD and int(r["length"])==n and
                r["arm"]==PRIMARY and r["orientation"]=="original"]
        need(len(data)==72,"OOD population")
        peaks[str(n)] = max(r["peak_bytes"] for r in data)
        times[str(n)] = sum(r["ns"] for r in data)
    return dict(groups=groups,doc=docs,peak_bytes=peaks,total_ns=times,mean_512k_ms=times["524288"]/72e6)


def energy(rows,board):
    grouped = collections.defaultdict(list)
    for r in rows:
        if r["arm"]!=PRIMARY:
            continue
        key = r["key"]+"/"+r["orientation"]
        span = board["meters"][key]
        for g in labels(r):
            grouped[g].append(span)
        grouped["all_primary"].append(span)
    grouped["control_completion"] = [s for k,s in board["meters"].items() if k.endswith("/controls")]
    result = {}
    for g, spans in grouped.items():
        ns = sum(s["ns"] for s in spans)
        j = sum(s["joules"] for s in spans)
        tokens = sum(s["tokens"] for s in spans)
        need(ns>0 and j>0 and tokens>0,"positive energy")
        result[g] = dict(queries=len(spans),logical_tokens=tokens,ns=ns,joules=j,
                         mean_ms=ns/(len(spans)*1e6),nvml_avg_power_w=j*1e9/ns,
                         energy_j_per_tok=j/tokens,energy_tok_per_j=tokens/j,energy_wh_run=j/3600)
    trace = board["trace"]
    j = sum((b[0]-a[0])*(a[1]+b[1]) for a,b in zip(trace,trace[1:])) / 2e12
    ns = trace[-1][0]-trace[0][0]
    return dict(groups=result,board_only=True,trace=dict(samples=len(trace),ns=ns,
                nvml_avg_power_w=j*1e9/ns,joules=j,energy_wh_run=j/3600))


def cleanup_ok(info):
    return (info["exit_code"]==0 and info["success"] and info["allocated_bytes"]==0 and
            info["reserved_bytes"]==0 and 0<=info["post_mib"]<50 and info["ooms"]==0)


def gates(summary, info, evidence_ok):
    def hits(name):
        return summary["groups"][PRIMARY+"/"+name]["correct"]
    d = summary["doc"][PRIMARY]
    peaks = list(summary["peak_bytes"].values())
    return {
        "KG-1": bool(evidence_ok and info["encoder_open"]==info["encoder_close"]==info["fingerprint"]
                     and info["extra_weight_bytes"]==info["trainable"]==info["prefix_drift"]==0
                     and not info["weight_files"]),
        "KG-2": d["correct"]>=60 and d["isolated_correct"]>=70 and d["isolated_decoy"]<=2
                and d["end_to_end_decoy"]<=2 and d["order_flips"]==d["isolated_order_flips"]==0,
        "KG-3": hits("T1-T3")>=540 and hits("edit_stress")>=175 and hits(OOD)>=324
                and hits("OOD-524288")>=68,
        "KG-4": hits(NULL+"/T1-T3")<=2 and cleanup_ok(info) and info["board_joules"]>0
                and info["nvml_replayed"] and 0<summary["total_ns"]["524288"]<72*150_000_000
                and len(peaks)==5 and 0<min(peaks)==max(peaks)<=3300*2**20,
    }


def boundary_tests():
    import copy
    good = dict(exit_code=0,success=True,allocated_bytes=0,reserved_bytes=0,post_mib=49,
                ooms=0,encoder_open="ok",encoder_close="ok",fingerprint="ok",trainable=0,
                extra_weight_bytes=0,prefix_drift=0,weight_files=[],board_joules=1,nvml_replayed=True)
    doc = dict(correct=60,isolated_correct=70,isolated_decoy=2,end_to_end_decoy=2,
               order_flips=0,isolated_order_flips=0)
    counts = {"T1-T3":540,"edit_stress":175,OOD:324,"OOD-524288":68,NULL+"/T1-T3":2}
    fixture = dict(doc={PRIMARY:doc},groups={PRIMARY+"/"+k:dict(correct=v) for k,v in counts.items()},
                   peak_bytes={str(n):3300*2**20 for n in LENGTHS},total_ns={"524288":72*150_000_000-1})
    need(all(gates(fixture,good,True).values()),"gate boundaries")
    checks = [("KG-2",("doc",PRIMARY,k),v+(-1 if "correct" in k else 1)) for k,v in doc.items()]
    checks += [("KG-4" if NULL in k else "KG-3",("groups",PRIMARY+"/"+k,"correct"),
                v+(1 if NULL in k else -1)) for k,v in counts.items()]
    checks += [("KG-4",("total_ns","524288"),72*150_000_000),("KG-4",("peak_bytes","65536"),3300*2**20-1)]
    for gate,path,value in checks:
        trial = copy.deepcopy(fixture)
        d = trial
        for k in path[:-1]:
            d = d[k]
        d[path[-1]]=value
        need(not gates(trial,good,True)[gate],"gate permissive "+str(path))
    for k in ("prefix_drift","extra_weight_bytes","encoder_close","trainable","weight_files"):
        need(not gates(fixture,good|{k:1},True)["KG-1"],"evidence gate")
    for k in ("exit_code","allocated_bytes","reserved_bytes","ooms","post_mib"):
        need(not gates(fixture,good|{k:50},True)["KG-4"],"cleanup gate")
    for k in ("board_joules","nvml_replayed"):
        need(not gates(fixture,good|{k:0},True)["KG-4"],"telemetry gate")
    need(not gates(fixture,good,False)["KG-1"],"missing receipt")
    return len(checks)+13
