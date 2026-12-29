from pathlib import Path
import json,math,hashlib
D=Path("deliverable")
R=D/"results"
HF=Path.home()/"hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v3"
def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
def get(k):
    return json.loads((R/f"{k}.json").read_text())
def result(k):return get(k)["result"]
S=result("selection")
T=get("audit")
A=T["arms"]
K=("wiki","long","math","arc")
names=["A","v1","S1","M2","M2+R","GS_S1_1.0","GS_S1","M2_damp","M3_damp_1.0","M3_damp","LUT_fixed","LUT_global","LUT_per_proj"]
labels={"GS_S1_1.0":"GS γ1","GS_S1":"GS_S1 γ.9","M3_damp_1.0":"M3 γ1"}
def label(n):
    return ("N_" if n.startswith("N_") else "")+labels.get(n.removeprefix("N_"),n.removeprefix("N_"))
def series(items, fmt=".6f"):
    return " / ".join(format(x,fmt) for x in items)
def vals(n,field,fmt=".6f"):
    return series([A[n][k][field] for k in K],fmt)
def table(head,rows):
    return "\n".join("| "+" | ".join(str(i) for i in row)+" |" for row in [head,["---"]+["---:"]*(len(head)-1),*rows])
def metrics(null=False,compact=False):
    rows=[]
    for n in names+ (["N_"+a for a in names[1:]] if null else []):
        a=A[n]
        wins="/".join(str(a["wins_"+c]) for c in ("A","v1","M2"))
        greedy="/".join(str(a[k]["exact16"]) for k in K[2:])
        rows.append([label(n),*[f'{a[k]["kl"]:.10f}' for k in K], vals(n,"ppl"),wins,greedy])
    return table(["Arm","Wiki 2K KL","Wiki 16K KL","GSM8K KL","ARC-C KL","Reference PPL in split order","Wins A/v1/M2","GSM/ARC"],rows)
def validation():
    rows=[]
    d=get("drift")
    for n in names:
        r=S["metrics"][n]
        rms=math.sqrt(sum(v["l2_delta"]**2 for v in d[n]))
        ratios=series([T["reflection"][n][k] for k in K],".5f") if n!="A" else "undefined"
        rows.append([label(n),f'{S["hyper"][n]["kl"]:.12f}',f'{r["kl"]:.12f}',f'{r["loss"]:.12f}',f'{rms:.7f}',ratios])
    return table(["Arm","Hyper KL","Selection KL","KL + 0.05 NLL","Scale L2","R in split order"],rows)
def diff(n,m="M2"):
    return series([S["hyper"][n]["kl"]-S["hyper"][m]["kl"],S["metrics"][n]["kl"]-S["metrics"][m]["kl"]]+[A[n][k]["kl"]-A[m][k]["kl"] for k in K],"+.12f")
def trials(k):
    return series([v["kl"] for v in result(k)["trials"].values()],".12f")
def bench(all_trials=False):
    p=get("parity")
    rows=[]
    def row(label,v):
        return [label]+[f'{v[k]:.6f}' for k in ("tok_s","nvml_avg_power_w","energy_j_per_tok","energy_tok_per_j","energy_wh_run","peak_vram_mib")]
    if all_trials:
        for key in ("1_A","1_BEST","2_BEST","2_A","3_A","3_BEST"):
            rows.append(row(key.replace("_BEST"," "+p["measured_candidate"]).replace("_A"," A"),result("decode_"+key)))
    for k,v in p["speed"].items():
        rows.append(row("Median "+("A" if k=="A" else p["measured_candidate"]),v))
    return table(["Run","tok/s","NVML W","J/token","tokens/J","Wh/run","Peak MiB"],rows)
def key_table(n):
    return table(["Split","A KL","M2 KL",label(n)+" KL","v1 PPL","M2 PPL",label(n)+" PPL","KL gain kept"],[
        [split,*[f'{A[x][k]["kl"]:.9f}' for x in ("A","M2",n)],*[f'{A[x][k]["ppl"]:.5f}' for x in ("v1","M2",n)],f'{100*(A["A"][k]["kl"]-A[n][k]["kl"])/(A["A"][k]["kl"]-A["M2"][k]["kl"]):.4f}%']
        for k,split in zip(K,("Wiki 2K","Wiki 16K","GSM8K","ARC-C"))])
