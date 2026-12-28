p='deliverable/src/replay.py'
s=open(p).read().replace('import bisect','import bisect\nimport re')
s=s.replace('    scores = d["scores"]','''    check(len(set(d["input_sha"]))==128,"rendered prompt uniqueness")
    for k,t in d["evidence"].items():
        check(t["noncausal_layers"]==34 and t["first_hidden_change"]>0,k)
    for r,answer in zip(d["requests"],d["answers"]):
        u,v,w,z=map(int,re.findall(r"\\d+",r["state"]))
        tag=r["state"].split()[0]
        loss={"Parcel":(u+2*v,w+2*z),"Route":(u+5*v,w+5*z),
              "Contract":(u*v,w*z),"Project":(v-u,z-w)}[tag]
        check(loss[0]!=loss[1] and int(loss[0]>loss[1])==answer,"native answer")
    scores = d["scores"]''')
s=s.replace('    print("## Bidirectional choices")','''    print("## Bidirectional choices")
    table("Arm BidirectionalLayers FirstChange",[[k,t["noncausal_layers"],f"{t['first_hidden_change']:.6f}"] for k,t in d["evidence"].items()])''')
s=s.replace('    paired = []','    paired = []\n    common=[]').replace('        q = d["quality"]','''        common.append(d["splits"])
        check(d["splits"]==common[0],"identical language inputs")
        q = d["quality"]''')
s=s.replace('    screen = d["screen"]','''    if mode=="scalar":
        initial=load("ssclv-live")
        check(all(d[k]==initial[k] for k in ("prompts","splits","weights_sha","lambda_2","lambda_3")),"common setup")
        for x,y in zip(initial["runs"][:9],d["runs"][:9]):
            check(x["state"]==y["state"] and x["ids"]==y["ids"],"fixed baseline")
    screen = d["screen"]''')
s=s.replace('    near(peak, stage["nvml_peak_mib"])','''    near(peak, stage["nvml_peak_mib"])
    check(all(stage["start"]<=x["start"]<x["end"]<=stage["end"] for x in runs),"timing brackets")
    windows=sorted((x["start"],x["end"]) for x in runs)
    check(all(x[1]<=y[0] for x,y in zip(windows,windows[1:])),"independent intervals")''')
s=s.replace('        near(hz, r["measured_hz"])','''        near(hz, r["measured_hz"])
        near(max(times[k+1]-times[k] for k in range(i,j-1)),r["max_sample_gap_s"])
        check(r["unknown_bits"]==0 and "Uncontrolled laptop" in r["disclaimer"],"board status")''')
s=s.replace('    table(\n        "Stage Units Samples','''    intervals=sorted((load(x[0]+".nvml")["start"],load(x[0]+".nvml")["end"]) for x in boards)
    check(all(x[1]<y[0] for x,y in zip(intervals,intervals[1:])),"exclusive stages")
    table(
        "Stage Units Samples''')
open(p,'w').write(s)
