"""Render finite-panel report tables directly from a completed run."""
import json
from pathlib import Path
from statistics import mean
d=json.loads(Path("w14a_results.json").read_text())
models=d["models"]
ix=d["panels"]
focus=d["focus"]
def line(*cols):
    print("| "+" | ".join(map(str,cols))+" |")
def head(s):
    columns=s.split(";")
    print()
    line(*columns)
    line("---",*(["---:"]*(len(columns)-1)))
def table(name):
    global path
    import sys
    path=Path(__file__).resolve().parent/(name+".md")
    sys.stdout=path.open("w")
def f(x):
    return f"{x:.5f}"
def diff(t):
    return f"{t:+.5f}"
def e1(m):
    return models[m]["E1"]
def q(m):
    return models[m]["q"]
def panels(m,key):
    return q(m)["panels"][key]
def swap(t):
    return t.replace("_to_"," → ").replace("_"," ")
def seq(t):
    return " / ".join(map(str,t))
def pair(x,y):
    return f"{x} → {y}"
table("native")
head("Model;Boundary;Tokens;Final ID;ADD /36;SUB /32")
for m in "BI":
    for k in ["D","W","AD","AW","BD","BW"]:
        r=e1(m)["native"][k]
        line(m,k,r["length"],r["last"],r["correct"]["ADD"],r["correct"]["SUB"])
table("energy")
head("Model;Donor → recipient;Digit;Word;Both;Perp;Strict")
for m in "BI":
    for t,r in e1(m)["tests"].items():
        a=r["energy"]["pooled"]
        line(m,swap(t),*[f'{a[k]:.9f}' for k in ("digit","word","both","perp","strict")])
table("standard")
modes=["full","both","perp","digit","word","strict","control"]
for tag in ["h23","y27","h27"]:
    print("\n#### "+tag)
    keys=modes if tag!="h27" else ["full","both","perp","strict"]
    head("Model;Path;N;"+";".join(keys))
    for m in "BI":
        for t,r in e1(m)["tests"].items():
            if "y27" not in r: continue
            b=r[tag]["1.0"]
            line(m,swap(t),b["full"]["n"],*[str(b[k]["hits"])+" ("+f'{b[k]["margin"]:+.3f}'+")" for k in keys])
table("fixed")
keys=["full","both","perp","control"]
for m in "BI":
    print("\n#### Model "+m)
    head("Path;Eligible / N;α;Full;Both;Perp;Control;Other format;Wrong target")
    for t,r in e1(m)["tests"].items():
        if "y27" in r: continue
        for gain,b in r["h23"].items():
            a=b["full"]
            line(swap(t),seq([a["eligible"],a["n"]]),gain,
                 *[f'{b[k]["from_correct"]} ({b[k]["margin"]:+.3f})' for k in keys],
                 seq(b[k]["opposite"] for k in keys),seq(b[k]["wrong"] for k in keys))
table("metric")
head("Model;Panel;Accuracy;Mean log P;Δ log P;Mean margin;Δ margin;Min margin;U;Δ U")
for m in "BIQ":
    for key in ("ADD","SUB"):
        a,b=[panels(m,key)[k] for k in ("native","delete")]
        def change(t):
            return pair(f(a[t]),f(b[t]))
        line(m,key,pair(a["correct"],b["correct"]),change("logp"),diff(b["delta_logp"]),
             change("margin"),diff(b["delta_margin"]),change("min_margin"),change("h"),diff(b["h"]-a["h"]))
table("restore")
head("Model;Branch;Correct;Lost rescued;Δ log P;Δ margin;Wrong label wins")
for m in "BI":
    a=q(m)["E2"]
    truth=[models[m]["spaces"]["digit"][k] for k in d["targets"]]
    for key in ["replay","R1","R1_wrong","R1_orth","R2","R2_wrong"]:
        t=a["trials"][key]
        r=t["stats"]
        line(m,key,r["correct"],r["rescued"],diff(r["delta_logp"]),diff(r["delta_margin"]),
             sum(v==truth[j] for v,j in zip(t["top"],a["mismatch"])))
table("bands")
for ms,key,bands in [("BI","ADD",["0_11","12_22","23_27"]),("Q","SUB",["0_7","8_15","16_19","20_23"])]:
    if ms=="Q": table("qbands")
    head("Model;Scope;Correct;Gain / loss;Δ log P;Δ margin;Pre-MLP U;Post-MLP U"+(";Seven correct;Seven Δ vs 1" if ms=="Q" else ""))
    for m in ms:
        for k in ["native","delete"]+[mode+"_"+band for mode in ["omit","restore"] for band in bands]+["operands","value","gate"]:
            r=panels(m,key)[k]
            s=panels(m,"focus")[k]
            line(m,k,r["correct"],seq([r["gained"],r["lost"]]),diff(r["delta_logp"]),diff(r["delta_margin"]),
                 f(r["y"]),f(r["h"]),*([s["correct"],diff(s["delta_vs_one"])] if ms=="Q" else []))
table("flips")
head("Index;Prompt;Token (ID);Correct (ID);Coincidences;Margin;Δ log P;Delete alone 0 / 8 / 16 / 20")
r=q("Q")["raw"]
for t in q("Q")["flips"]:
    i=t["index"]
    line(i,t["prompt"].strip(),f'{t["before"]} ({t["before_id"]})',f'{t["after"]} ({t["after_id"]})',
         ", ".join(t["matches"]) or "—",pair(*[f(r[k]["margin"][i]) for k in ("native","delete")]),
         diff(r["delete"]["logp"][i]-r["native"]["logp"][i]),
         seq(str(r["omit_"+k]["top"][i]-15) if 15<=r["omit_"+k]["top"][i]<=24 else "other" for k in ("0_7","8_15","16_19","20_23")))
table("lens")
head("h;SUB mean;Focus mean;"+";".join(str(i) for i in focus))
for j,b in enumerate(q("Q")["lens"]["margin"]):
    at=[ix["SUB"].index(i) for i in focus]
    line(j,seq(f"{mean(t):.3f}" for t in b),seq(f"{mean(t[i] for i in at):.3f}" for t in b),
         *[seq(f"{t[i]:.2f}" for t in b) for i in at])
table("sign")
head("Model;Units;g < 0;Value < 0;Mean g;Mean value;Mean gate;Mean q · contrast;Δ margin;Δ vs 1")
for m in "BIQ":
    raw=q(m)["raw"]
    for j in [None]+list(range(len(focus))):
        js=range(len(focus)) if j is None else [j]
        def values(key):
            return [v for t in q(m)["native_focus_trace"] for a in js for v in t[key][a]]
        def delta(key):
            return mean(raw["delete"][key][focus[a]]-raw["native"][key][focus[a]] for a in js)
        line(m,str(len(values("g")))+" pooled" if j is None else str(focus[j]),
             *[sum(x<0 for x in values(k)) for k in ("g","value")],
             *[diff(mean(values(k))) for k in ("g","value","gate","q_true_minus_one")],
             diff(delta("margin")),diff(delta("vs_one")))
table("value")
head("Model;Scope;Focus correct;Focus Δ log P;Focus Δ margin;Focus Δ vs 1;All SUB Δ margin")
for m in "BIQ":
    for key in ["delete","value","gate","operands"]:
        r=panels(m,"focus")[key]
        line(m,key,r["correct"],*[diff(r[k]) for k in ("delta_logp","delta_margin","delta_vs_one")],diff(panels(m,"SUB")[key]["delta_margin"]))
table("checks")
head("Model;Δ log P replay;Suffix replay;Value + gate closure;Max raw dot;Max effective dot;FP32 raw;FP32 effective;Control norm;Control cosine")
for m in "BIQ":
    def sci(a): return f"{a:.3e}"
    def bound(k): return sci(max(t["energy"]["errors"][k] for t in e1(m)["tests"].values()))
    line(m,sci(q(m)["replay_error"]),sci(e1(m)["replay_error"]) if m!="Q" else "—",
         sci(max(q(m)["closure"])),*[bound(k) if m!="Q" else "—" for k in ("raw","weighted","raw_fp32","weighted_fp32","norm","cos")])
table("pool")
head("Model;Direction;α;Eligible;Full;Both;Perp;Control;Full other;Full wrong;Both native;Full if both native")
for m in "BI":
    e=e1(m)
    for a,b in ("DW","WD"):
        for gain in d["gains"]:
            rows=[]
            n=hits=0
            for name,r in e["tests"].items():
                if "y27" in r or name[1]!=a: continue
                src,dst=name.split("_to_")
                code1,op=src.split("_")
                code2=dst.split("_")[0]
                owners,old,new,_=d["fixed_swaps"][op]
                z=r["h23"][str(gain)]
                rows.append(z)
                def wanted(code,index):
                    return models[m]["spaces"]["digit" if code[1]=="D" else "word"][index+(10 if code[1]=="W" else 0)]
                for j,i in enumerate(owners):
                    if all(e["native"][code]["top"][i]==wanted(code,old[j]) for code in [code1,code2]):
                        n+=1
                        hits+=z["full"]["top"][j]==wanted(code2,new[j])
            line(m,a+" → "+b,gain,sum(t["full"]["eligible"] for t in rows),
                 *[sum(r[k]["from_correct"] for r in rows) for k in keys],
                 *[sum(r["full"][k] for r in rows) for k in ["opposite","wrong"]],n,hits)
table("control")
ref=json.loads(Path("w13a_results.json").read_text())
head("Q position;Correct;Δ log P;Control correct range;Control Δ log P range;Gained IDs;Lost IDs")
for k in ["a","operator","gap","b","operands_ab","prefix_only"]:
    prior=ref["models"]["Q"]["E4"]["scopes"][k]
    t=prior["panels"]["SUB_DISJOINT_MULTI"]
    old=q("Q")["raw"]["native"]["top"]
    pred=prior["top"][0]
    change=[[str(j) for j in ix["SUB"] if (old[j]==15+d["targets"][j])==b and (pred[j]==15+d["targets"][j])!=b] for b in [False,True]]
    line(k,t["correct"]["cancel"],diff(t["delta_logp"]["cancel"]),
        seq(t["correct"][a] for a in ["min","max"]),seq(diff(t["delta_logp"][a]) for a in ["min","max"]),
        *[", ".join(t) or "—" for t in change])
table("interaction")
head("Model;Path;N;Mean interaction;Positive;Full only;Both without full;Perp without full;Full wrong")
for m in "BI":
    for name,t in e1(m)["tests"].items():
        if "y27" not in t: continue
        target=d["swaps"][name.split("_")[-1]][2]
        code=models[m]["spaces"]["digit" if name.split("_to_")[1][0]=="D" else "word"]
        a=t["h23"]["1.0"]
        g=[x-y-z for x,y,z in zip(*[a[k]["margins"] for k in ("full","both","perp")])]
        wins={k:{j for j,v in enumerate(r["top"]) if v==code[target[j]]} for k,r in a.items()}
        line(m,swap(name),len(g),diff(mean(g)),sum(x>0 for x in g),len(wins["full"]-wins["both"]-wins["perp"]),
             len(wins["both"]-wins["full"]),len(wins["perp"]-wins["full"]),a["full"]["wrong"])
