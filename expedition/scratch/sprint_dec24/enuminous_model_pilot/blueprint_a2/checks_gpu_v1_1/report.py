"""Render the locked run with exact study denominators and independent consistency checks."""
import json,sys,statistics as st
from pathlib import Path
from collections import Counter
from decimal import Decimal
c=Path(__file__).resolve().parent
here=c.parent
sys.path.insert(0,str(here))
import pilot_a2_stage1_v1_1 as p
J=p.read_json
d=J(p.ROOT/"decision.json")
f=J(p.ROOT/"freeze.json")
m=f["models"]
nv=J(c/"telemetry.json")
cold=J(c/"cold_reload.json")
s=d["studies"]
e=d["endpoints"]
names={"gsm":"GSM8K","arc":"ARC-Challenge","web":"C4 en"}
arms=[p.FROZEN,p.GRAD,p.UNIFORM,p.TREATMENT,p.DET]
seeded=[p.UNIFORM,p.TREATMENT]
seeds=p.SEEDS
N=16384
R={k:J(p.ROOT/(k+".json")) for k in names}
def group(a):
    return [f"{a}_{i:02d}" for i in seeds] if a in seeded else [a]
def mean_sd(values):
    return f"{st.mean(values):.6f} ± {st.stdev(values):.6f}" if len(values)>1 else str(values[0])
def exact(x):
    return format(Decimal(str(x)),"f")
def fail(x):
    return "PASS" if x else "**FAIL**"
def wins(arr):
    return sum(x>0 for x in arr)
def table(headers,rows):
    def row(v):
        return "| "+" | ".join(map(str,v))+" |"
    out(row(headers),row(["---"]*len(headers)),*(row(values) for values in rows),sep="\n")
    out()
def out(*args,sep=" "):
    print(*args,sep=sep)
def paragraph(text):
    out(text,"",sep="\n")
def heading(text):
    paragraph("## "+text)
def read(name):
    return (c/name).read_text().strip()
def check(ok):
    p.require(ok,"report consistency")
check(cold["decision_exact"] and cold["status"]=="PASS" and d["mode"]=="MEASURED")
check(all(not read(i) for i in ("weights.new","strays.after","processes.after","nvml.stderr")))
check(read("guard.exit")=="0" and int(read("memory.after"))<50)
check(read("manifest.before")==read("manifest.after") and read("manifest.after").count(": OK")==20)
check(read("v1_0.manifest.before")==read("v1_0.manifest.after"))
check(f["preregistration"]==p.preregistration()==d["preregistration"])
check(d["device"]["name"]==p.CFG["hardware"]["target"])
check(0<d["seconds"]<2100 and 0<d["peak_reserved_gib"]<=6.5 and d["intersection_64grams"]==0)
for k in names:
    check(s[k]==p.contrasts(p.STUDIES[k],R[k]["rows"]))
for a in p.ENDPOINTS:
    x=e[a]
    numeric=all(x["macro_gain"][q]>=0.005 for q in [p.GRAD,p.UNIFORM]) and x["macro_gain"][p.FROZEN]>0
    for k in names:
        z=s[k]["comparisons"][a]
        numeric &= all(v["gain"]>0 and v["lower"]>0 for v in z.values())
        numeric &= z[p.UNIFORM]["delta_false"]<=.002 and z[p.UNIFORM]["delta_coverage"]>=-.01 and z[p.GRAD]["delta_false"]<=0
    check(x["numeric_pass"]==numeric)
    ok=(numeric and x["TURTLE"]["label"]=="supported" and x["TURTLE"]["positive_groups"]>=3
        and x["turtle_input"]["invariant_score"]>=.18 and not x["TURTLE"]["veto"] and x["vetoes"]==0
        and x["lineage_status"]=="accepted" and min(x["effective_lineages"],x["qualifying_lineages"])>=3)
    check(ok==x["passed"])
promote=all(v["passed"] for v in e.values()) and d["paired_joint_positive"]>=16
check(d["outcome"]==("REVIEW_FOR_PROMOTION" if promote else "KILL"))
paragraph("# VERDICT: "+("PROMOTE_TO_STAGE2" if promote else "KILLED_STAGE1"))
paragraph("**LPI-420 · Blueprint A2 v1.1 · Stage 1**")
paragraph(read("summary.md"))
heading("Decision gates")
paragraph("Both endpoints must pass. Each macro gain must reach 0.005 against calibrated grad and mean uniform, and exceed zero against base. Every study gain and lower bound must be positive. At least 16 of the same 20 seeds must win both macro comparisons.")
table(["Endpoint","ΔU vs grad","ΔU vs uniform","ΔU vs base","Numeric gates","All endpoint gates"],
      [[a,*[str(e[a]["macro_gain"][q]) for q in (p.GRAD,p.UNIFORM,p.FROZEN)],fail(e[a]["numeric_pass"]),fail(e[a]["passed"])] for a in p.ENDPOINTS])
heading("Preregistration and execution")
paragraph("The [registration](checks_gpu_v1_1/preregistration.log) appears once at [audit log line 11721](../../../../verification/AUDIT_LOG.md#L11721). All 20 [manifest](SHA256SUMS_A2_v1_1) entries passed [before](checks_gpu_v1_1/manifest.before) and [after](checks_gpu_v1_1/manifest.after). The v1.0 manifest, GPU logs and external start and decision records also reverified. The config differs by the output path alone.")
table(["Artifact","SHA-256"],[[a,"`"+v+"`"] for a,v in [
    *[(fn,p.file_hash(here/fn)) for fn in ("stage1_a2_v1_1.json","pilot_a2_stage1_v1_1.py","zoo_replay_a2_v1_1.py","RSI_LICENSE.txt","SHA256SUMS_A2_v1_1")],
    ("Raw config followed by runner",p.digest(p.SPEC_PATH.read_bytes()+(here/"pilot_a2_stage1_v1_1.py").read_bytes())),
    ("Dry-run 3/3",p.file_hash(c/"dry_normal.json")),("Zoo fixtures 3/3",p.file_hash(c/"zoo_normal.json")),
    ("Full raw checkpoint",f["base"]["weight_sha256"]),("External freeze",d["freeze_sha256"]),("External decision",p.file_hash(p.ROOT/"decision.json"))]])
paragraph("The [AST audit](checks_gpu_v1_1/audit.json) passed across 68 functions, 2,596 loads and 333 internal call sites including the thread callback. Zero unresolved names, bad internal signatures or bare asserts. [Five negative controls](checks_gpu_v1_1/branches.json) were rejected. The A1 peak check was restored, deterministic acceptance flags are JSON booleans, and workers write exclusive external receipts with stdout redirected to diagnostics. The search timer covers calibration, both searches, deterministic proposals and refits. [R4](checks_gpu_v1_1/verification.json) passed byte-for-byte with CUDA hidden in `-I -B`, `-I -O -B` and `-I -B -W error` for both commands.")
paragraph(f"Offline `verify_base(full=True)` passed for {f['base']['id']} at `{f['base']['revision']}`. The pinned Xet object ID is `{f['base']['xet_blob_id']}`. The scaffold prose conflates this ID with the raw file digest. Both separate config checks passed. All 15 partitions passed the 64-byte overlap check. The frozen BF16 backbone fed a rank-32 FP32 readout with 57,344 parameters and 128 ordered AdamW steps. Finite checks passed. Incremental logit parity error was {f['incremental_max_abs_diff']}.")
table(["Run measurement","Observed"],[
    ["Device",d["device"]["name"]],
    ["Guard wall / runner / calibration and search",f"{read('time.log').split()[1]} s / {d['seconds']:.6f} s / {f['search_seconds']:.6f} s"],
    ["Peak PyTorch reserved / ceiling",f"{d['peak_reserved_gib']} / 6.5 GiB"],
    ["Fit and study peaks (GiB)",str(f["peak_reserved_gib"])+" / "+", ".join(f"{names[k]} {d['study_peaks_gib'][k]}" for k in names)],
    ["NVML samples / largest interval",f"{nv['samples']} / {nv['max_gap_s']:.3f} s"],
    ["NVML average / peak power",f"{nv['nvml_avg_power_w']:.3f} W / {nv['nvml_peak_power_w']:.2f} W"],
    ["Integrated board energy",f"{nv['nvml_energy_j']:.3f} J ({nv['energy_wh_run']:.6f} Wh)"],
    ["NVML peak memory / utilization / temperature",f"{nv['nvml_peak_mem_mib']} MiB / {nv['peak_util_pct']}% / {nv['peak_c']} °C"],
    ["GPU before / after",f"{read('gpu.idle').split(', ')[-1]} / {read('memory.after')} MiB, zero compute processes or stray run workers"],
    ["Expedition weight paths",f"{len(read('weights.before').splitlines())} before, {len(read('weights.after').splitlines())} after, **WEIGHTS=0** new files"]])
paragraph("[One-second NVML trace](checks_gpu_v1_1/nvml_trace.csv) · [integration](checks_gpu_v1_1/telemetry.json) · [teardown](checks_gpu_v1_1/gpu.after). Trapezoidal integration uses sample timestamps and holds the nearest reading at each guard boundary. This estimates laptop GPU board energy including idle intervals during the guarded run. It excludes host power and the subsequent standalone checks. Sampling may miss short peaks. The VRAM gate uses PyTorch reserved memory.")
heading("Calibration on 32,768 WikiText-2 targets")
paragraph("Temperatures use the smallest maximizing point of 15. Pre-refit utility uses the shared grad temperature for searches and T = 1 for the two initial fits. Seeded entries are means across 20 paired seeds with sample SD for temperature. Active and zero counts refer to the 32 gains. Base has no adapter contribution.")
cal=[]
for a in arms:
    models=[m[j] for j in group(a)]
    ts=[v["temperature"] for v in models]
    pre=st.mean(Decimal(v["pre_refit_utility"] if "pre_refit_utility" in v else v["temperature_utilities"][p.TEMPERATURES.index(1.)]) for v in models)
    post=st.mean(Decimal(v.get("refit_utility",v.get("utility"))) for v in models)
    zeros=st.mean(v["gains"].count(0) for v in models)
    cal.append([a,mean_sd(ts),exact(pre),exact(post),f"{32-zeros:g} / {zeros:g}"])
table(["Arm","T*","U before","U after","Active / zero"],cal)
paragraph("Each seed used 256 proposals per arm. The deterministic arm used 32 pruning trials and 128 alternative trials. Coordinate indices start at zero. The following counts describe final champions.")
def indices(a,g):
    return ", ".join(str(i) for i,v in enumerate(m[a]["gains"]) if v==g) or "none"
table(["Final gain","rsi_det indices"],[[g,indices(p.DET,g)] for g in p.SEARCH["grid"]])
freq=[]
for i in range(32):
    counts=Counter(m[j]["gains"][i] for j in group(p.TREATMENT))
    freq.append([i,m[p.DET]["gains"][i],*[counts[g] for g in p.SEARCH["grid"]]])
table(["Index","Det gain","RSI ×0","×0.5","×1","×1.5","×2"],freq)
heading("Fresh held-out windows")
paragraph("Each study contributes 128 locked 129-byte windows and 16,384 next-byte targets, for 49,152 scored bytes. At maximum probability ≥ 0.67, correct emissions earn 1 point and errors cost 2. Abstentions score zero. Utility divides net points by all targets. Coverage and false emissions also use all targets as denominator. Seeded arms report mean counts and rates.")
held=[]
for k,name in names.items():
    for a in arms:
        for shared in ([True,False] if a==p.DET else [False]):
            counts=R[k]["shared_temperature_rows" if shared else "rows"]
            rows=[row for j in group(a) for row in counts[j]]
            correct=sum(v[0] for v in rows)
            wrong=sum(v[1] for v in rows)
            n=len(group(a))
            den=n*N
            u=(correct-2*wrong)/den
            false=wrong/den
            cov=(correct+wrong)/den
            if shared:
                check(u==d["shared_temperature_transfer_utility"][k][a])
            else:
                check(dict(utility=u,false=false,coverage=cov)==s[k]["metrics"][a])
            held.append([name,a+(" shared" if shared else " refit" if a==p.DET else ""),exact(u),exact(cov),exact(false),f"{(correct-2*wrong)/n:g}"])
table(["Study","Arm","U","Coverage","False emission rate","Net points"],held)
heading("Paired gains and Post156 CAT")
paragraph("ΔU is endpoint minus control. The lower bound is sorted index [49], zero-based, of 2,000 paired PCG64 row resamples per study after averaging seeds. Both values must exceed zero. Post156 CAT uses negative utility. Its penalty equals ΔU to within 10⁻¹². The CAT column gives the measured label. A [second implementation](checks_gpu_v1_1/statistics.json) using row multiplicities and order statistics reproduced every gain, bound, safety delta and paired seed count.")
pairs=[]
safety=[]
for k,name in names.items():
    for a in p.ENDPOINTS:
        z=s[k]["comparisons"][a]
        for q in p.COMPARATORS:
            v=z[q]
            cat=e[a]["CAT"][k][q]
            check(abs(cat["penalty"]-v["gain"])<1e-12)
            pairs.append([name,a,q,exact(v["gain"]),exact(v["lower"]),fail(min(v["gain"],v["lower"])>0),cat["label"]])
        values=[z[p.UNIFORM]["delta_false"],z[p.UNIFORM]["delta_coverage"],z[p.GRAD]["delta_false"]]
        safety.append([name,a,*[exact(x)+" "+fail(ok) for x,ok in zip(values,[values[0]<=.002,values[1]>=-.01,values[2]<=0])]])
table(["Study","Endpoint","Control","ΔU = CAT penalty","Bootstrap [49]","Pair","CAT"],pairs)
heading("Safety and paired wins")
table(["Study","Endpoint","Δfalse vs uniform ≤ 0.002","Δcoverage vs uniform ≥ −0.01","Δfalse vs grad ≤ 0"],safety)
winrows=[]
for k,name in [*names.items(),("macro","Transfer macro")]:
    gains=d["paired_macro_gains"] if k=="macro" else s[k]["seed_gain_points"]
    u,g=gains[p.UNIFORM],gains[p.GRAD]
    joint=[i for i in seeds if u[i]>0 and g[i]>0]
    winrows.append([name,f"{wins(u)}/20",f"{wins(g)}/20",f"{len(joint)}/20"])
check(len(joint)==d["paired_joint_positive"])
table(["RSI wins","vs paired uniform","vs grad","Same seeds vs both"],winrows)
paragraph("Only transfer macro joint wins determine the seed gate. Winning seed IDs are "+(", ".join(map(str,joint)) or "none")+".")
heading("Post156 measured replay")
paragraph(f"Post156 `{d['zoo_revision']}` used the uniform contrast for TURTLE and the applicability gate. The score must reach 0.18 with at least three positive lineages, zero vetoes, `supported` and `accepted`. The decision column applies the acceptance requirement while retaining the raw lineage status. The standalone [CPU replay](checks_gpu_v1_1/measured.json) regenerated the calibration plan and all study scores. Its canonical payload exactly reproduced the decision after restoring the checked runtime and registration fields.")
zrows=[]
for a in p.ENDPOINTS:
    x=e[a]
    t=x["TURTLE"]
    zrows.append([a,str(x["turtle_input"]["invariant_score"]),f"{t['positive_groups']}/{t['groups']}",x["vetoes"],t["label"],
                  f"{x['qualifying_lineages']}/{x['effective_lineages']}",x["lineage_status"],"accepted" if x["lineage_status"]=="accepted" else "rejected"])
table(["Endpoint","TURTLE score","Positive groups","Vetoes","TURTLE label","Qualifying / effective","Lineage status","Lineage decision"],zrows)
heading("Independent cold reload and file inventory")
paragraph(f"External root `{p.ROOT}/`. In a [fresh CPU process](checks_gpu_v1_1/cold_reload.json), all five files matched logits reconstructed from the frozen grad head and gains. All 15 held-out logit hashes matched. Overall `max_abs_logit_diff = {cold['max_abs_logit_diff']}` (limit 1e−5). The calibration check also uses the original worker’s pre-serialization reference.")
table(["Adapter","Calibration","GSM8K","ARC-Challenge","C4 en","Max"],[[a,*[v[k] for k in ["cal",*names]],max(v.values())] for a,v in cold["by_file"].items()])
files=[]
for line in read("tensors.sha256").splitlines():
    sha,path=line.split(maxsplit=1)
    path=Path(path)
    check(path.parent==p.ROOT and p.file_hash(path)==sha)
    files.append([path.name,path.stat().st_size,"`"+sha+"`"])
check(len(files)==9)
table(["Safetensors file","Bytes","SHA-256"],files)
heading("SOP-25 / SOP-27 observations for independent CPU review")
paragraph("The [CPU transition check](checks_gpu_v1_1/transitions.json) compares each frozen endpoint with grad at the same byte positions. A means abstain, C correct and W wrong. Counts are means for seeded RSI. Row wins and losses compare net points after averaging seeds. These diagnostic counts have no role in the gates.")
changes=[]
for k,name in names.items():
    for a in p.ENDPOINTS:
        z=J(c/"transitions.json")[k][a]
        mat=z["mean_transitions"]
        check(abs(z["points"]-N*s[k]["comparisons"][a][p.GRAD]["gain"])<1e-10)
        changes.append([name,a,*[f"{mat[i][j]:g}" for i,j in [(0,1),(0,2),(1,0),(2,0),(1,2),(2,1)]],
                        f"{z['points']:+g}",f"{z['win_rows']} / {z['tie_rows']} / {z['loss_rows']}"])
table(["Study","Endpoint","A→C","A→W","C→A","W→A","C→W","W→C","Δ points","Rows + / = / −"],changes)
paragraph(read("observations.md"))
